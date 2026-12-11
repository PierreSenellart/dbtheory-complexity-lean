import Proof.TM

/-!
# Runs of the local rules are runs of the machine
-/

namespace Red

open Turing

variable {k : ℕ} {St : Type} [Fintype St] [DecidableEq St]

section Init

variable (tm : MultiTapeTM k Bool St) (x : List Bool)

/-- The control of the initial configuration. -/
def ctrl0 : Ctrl k St := ⟨some tm.q₀, none, x.head?, fun _ => none⟩

/-- An initial cell. -/
def mkC (inS : InS) (inH wH : Bool) : Cell k St := ⟨inS, inH, fun _ => none, fun _ => wH, ctrl0 tm x⟩

/-- The explicit initial cells. -/
def exL : List (Cell k St) :=
  (List.range (x.length + 3)).map fun c => mkC tm x (inSAt x c) (decide (c = 2)) false

/-- The blank initial cell. -/
def gB : Cell k St := mkC tm x .out false false

/-- The initial cell of the work heads. -/
def gH : Cell k St := mkC tm x .out false true

theorem length_exL : (exL tm x).length = x.length + 3 := by simp [exL]

theorem exL_ne_nil : exL tm x ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, length_exL]; omega

theorem init_cells {N : ℕ} (hN : 1 ≤ N) (hx : x.length + 3 ≤ 2 ^ (N - 1)) {c : ℕ} :
    initCell N (exL tm x) (gB tm x) (gH tm x) c =
      cellOf (2 ^ (N - 1)) (tm.initCfg x) c := by
  have hrd : (tm.initCfg x).inputSymbol = x.head? := by
    rw [inputSymbol_eq_readIn]
    simp only [MultiTapeNTM.initCfg, Cfg.init, Fin.val_one]
    rcases x with _ | ⟨b, x⟩
    · simp [inSAt, readIn]
    · simp [inSAt, readIn]
  have hst : (tm.initCfg x).state = some tm.q₀ := rfl
  have hip : (tm.initCfg x).inputPos.val = 1 := by simp [MultiTapeNTM.initCfg, Cfg.init]
  have hwt : (tm.initCfg x).workTapes = fun _ _ => none := rfl
  have hwp : (tm.initCfg x).workTapePos = fun _ => 0 := rfl
  have hout : (tm.initCfg x).output = [] := rfl
  have hws : (tm.initCfg x).workTapeSymbols = fun _ => none := rfl
  unfold initCell
  generalize hs : 2 ^ (N - 1) = s0 at hx ⊢
  split_ifs with h1 h2
  · simp only [length_exL] at h1
    simp only [exL, List.getElem_map, List.getElem_range, mkC, ctrl0]
    ext <;> simp [-MultiTapeNTM.initCfg, cellOf, hrd, hst, hip, hwt, hwp, hout, hws,
      decide_eq_false_iff_not] <;> omega
  · subst h2
    simp only [length_exL] at h1
    simp only [gH, mkC, ctrl0]
    ext <;> simp [-MultiTapeNTM.initCfg, cellOf, hrd, hst, hip, hwt, hwp, hout, hws, inSAt_eq_out, out_eq_inSAt,
      decide_eq_false_iff_not] <;> omega
  · simp only [length_exL] at h1
    simp only [gB, mkC, ctrl0]
    ext <;> simp [-MultiTapeNTM.initCfg, cellOf, hrd, hst, hip, hwt, hwp, hout, hws, inSAt_eq_out, out_eq_inSAt,
      decide_eq_false_iff_not] <;> omega

end Init

section Run

variable {tm : MultiTapeTM k Bool St} {x : List Bool}

/-- The configuration after `t` steps. -/
noncomputable abbrev cfgAt (tm : MultiTapeTM k Bool St) (x : List Bool) (t : ℕ) :
    Cfg k Bool St x :=
  tm.runFrom (tm.initCfg x) t

theorem cfgAt_succ (t : ℕ) : cfgAt tm x (t + 1) = tm.step (cfgAt tm x t) := by
  simp only [cfgAt, MultiTapeTM.runFrom, Function.iterate_succ_apply']

/-- Cells that were never visited are blank. -/
theorem blank_of_far {S : ℕ}
    (hS : ∀ t (i : Fin k), ((cfgAt tm x t).workTapePos i).natAbs ≤ S) :
    ∀ t (i : Fin k) (z : ℤ), S < z.natAbs → (cfgAt tm x t).workTapes i z = none := by
  intro t
  induction t with
  | zero => intro i z _; rfl
  | succ t ih =>
    intro i z hz
    rw [cfgAt_succ]
    by_cases hq : (cfgAt tm x t).state = none
    · rw [MultiTapeTM.step_of_halt hq]; exact ih i z hz
    · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hq
      rw [MultiTapeTM.step_workTapes_of_state hq]
      have hne : z ≠ (cfgAt tm x t).workTapePos i := by
        intro h; have := hS t i; rw [← h] at this; omega
      split
      · exact ih i z hz
      · rw [Function.update_of_ne hne]; exact ih i z hz

/-- Outputs grow along a run. -/
theorem output_prefix (t d : ℕ) : (cfgAt tm x t).output <+: (cfgAt tm x (t + d)).output := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih =>
    refine ih.trans ?_
    rw [← Nat.add_assoc, cfgAt_succ]
    by_cases hq : (cfgAt tm x (t + d)).state = none
    · rw [MultiTapeTM.step_of_halt hq]
    · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hq
      rw [MultiTapeTM.step_of_state hq]
      exact List.prefix_append _ _

end Run

section Params

variable {tm : MultiTapeTM k Bool St} {x : List Bool} {N S : ℕ}

/-- Hypotheses on the parameters: the work heads stay in the window `[-S, S]`, and the rows are
wide enough. -/
structure Good (tm : MultiTapeTM k Bool St) (x : List Bool) (N S : ℕ) : Prop where
  hN : 2 ≤ N
  hx : x.length + 3 ≤ 2 ^ (N - 1)
  hS2 : S + 2 ≤ 2 ^ (N - 1)
  hS : ∀ t (i : Fin k), ((cfgAt tm x t).workTapePos i).natAbs ≤ S

theorem Good.pow (h : Good tm x N S) : 2 ^ N = 2 ^ (N - 1) + 2 ^ (N - 1) := by
  have := h.hN
  rw [← two_mul, ← pow_succ']; congr 1; omega

theorem cell_dead (h : Good tm x N S) (t : ℕ) {c : ℕ} (hc : c = 0 ∨ c = 2 ^ N - 1) :
    (tmRules tm).D (cellOf (2 ^ (N - 1)) (cfgAt tm x t) c) := by
  have hp := h.pow
  have hx := h.hx
  have hS2 := h.hS2
  have hip := (cfgAt tm x t).inputPos.isLt
  rw [hp] at hc
  generalize 2 ^ (N - 1) = s0 at hx hS2 hc ⊢
  refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · simp only [cellOf, inSAt_eq_out]; omega
  · simp only [cellOf, decide_eq_false_iff_not]; omega
  · simp only [cellOf]
    apply blank_of_far h.hS
    omega
  · simp only [cellOf, decide_eq_false_iff_not]
    have := h.hS t i
    omega

theorem cell_U (t c : ℕ) : (tmRules tm).U (cellOf (2 ^ (N - 1)) (cfgAt tm x t) c) := by
  refine ⟨fun h => ?_, fun i h => ?_⟩
  · simp only [cellOf, decide_eq_true_eq] at h
    have hip := (cfgAt tm x t).inputPos.isLt
    refine ⟨?_, ?_⟩
    · simp only [cellOf, ne_eq, inSAt_eq_out]; omega
    · simp only [cellOf]
      rw [inputSymbol_eq_readIn, h]
  · simp only [cellOf, decide_eq_true_eq] at h
    simp only [cellOf, Cfg.workTapeSymbols, h]

end Params

end Red
