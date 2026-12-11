import Proof.Sim

/-!
# The simulation theorems
-/

namespace Red

open Turing

variable {k : ℕ} {St : Type} [Fintype St] [DecidableEq St]
variable {tm : MultiTapeTM k Bool St} {x : List Bool} {N S : ℕ}

theorem ctrl_const {T : ℕ} {R : ℕ → ℕ → Cell k St}
    (hrun : IsRun (tmRules tm) N (exL tm x) (gB tm x) (gH tm x) T R) {t : ℕ} (ht : t ≤ T) :
    ∀ c < 2 ^ N, (R t c).ctrl = (R t 0).ctrl := by
  intro c hc
  induction c with
  | zero => rfl
  | succ c ih => rw [← ih (by omega)]; exact (hrun.H t ht c hc).symm

theorem cellOf_ctrl (s0 : ℕ) (cfg : Cfg k Bool St x) (c c' : ℕ) :
    (cellOf s0 cfg c).ctrl = (cellOf s0 cfg c').ctrl := rfl

/-- **Soundness of the simulation**: the rows of a run are the configurations of the machine. -/
theorem run_sim (h : Good tm x N S) {T : ℕ} {R : ℕ → ℕ → Cell k St}
    (hrun : IsRun (tmRules tm) N (exL tm x) (gB tm x) (gH tm x) T R) :
    ∀ t ≤ T, ∀ c < 2 ^ N, R t c = cellOf (2 ^ (N - 1)) (cfgAt tm x t) c := by
  have hp := h.pow
  have hx := h.hx
  have hS2 := h.hS2
  have hN := h.hN
  intro t
  induction t with
  | zero =>
    intro _ c hc
    rw [hrun.init c hc, init_cells tm x (by omega) hx]
    rfl
  | succ t ih =>
    intro ht
    have IH := ih (by omega)
    -- the state is running
    obtain ⟨q, hq1, -⟩ := hrun.V t (by omega) 1 le_rfl (by omega)
    rw [IH 1 (by omega)] at hq1
    have hq : (cfgAt tm x t).state = some q := hq1
    -- agreement on all cells
    have hagree_mid : ∀ c, 1 ≤ c → c + 1 < 2 ^ N →
        Agree (R (t + 1) c) (cellOf (2 ^ (N - 1)) (cfgAt tm x (t + 1)) c) := by
      intro c hc1 hc2
      obtain ⟨q', hq', hva⟩ := hrun.V t (by omega) c hc1 hc2
      rw [IH c (by omega)] at hq'
      have : q' = q := by
        have : (cfgAt tm x t).state = some q' := hq'
        rw [hq] at this; exact (Option.some.inj this).symm
      subst this
      rw [IH (c - 1) (by omega), IH c (by omega), IH (c + 1) (by omega)] at hva
      rw [cfgAt_succ]
      exact agree_of_VAct tm _ hq hc1 hva
    have hagree : ∀ c < 2 ^ N, Agree (R (t + 1) c) (cellOf (2 ^ (N - 1)) (cfgAt tm x (t + 1)) c) := by
      intro c hc
      by_cases hmid : 1 ≤ c ∧ c + 1 < 2 ^ N
      · exact hagree_mid c hmid.1 hmid.2
      · have hcc : c = 0 ∨ c = 2 ^ N - 1 := by omega
        have hD1 : (tmRules tm).D (R (t + 1) c) := by
          rcases hcc with rfl | rfl
          · exact hrun.D0 (t + 1) ht
          · exact hrun.D1 (t + 1) ht
        have hD2 := cell_dead h (t + 1) hcc
        obtain ⟨a1, a2, a3⟩ := hD1
        obtain ⟨b1, b2, b3⟩ := hD2
        have hctr : (R (t + 1) c).ctrl = (R (t + 1) 1).ctrl := by
          rw [ctrl_const hrun ht c hc, ctrl_const hrun ht 1 (by omega)]
        obtain ⟨-, -, -, -, e5, e6⟩ := hagree_mid 1 le_rfl (by omega)
        refine ⟨a1.trans b1.symm, a2.trans b2.symm, funext fun i => (a3 i).1.trans (b3 i).1.symm,
          funext fun i => (a3 i).2.trans (b3 i).2.symm, ?_, ?_⟩
        · rw [hctr, e5]; rfl
        · rw [hctr, e6]; rfl
    -- the symbols read
    have hrdIn : ∀ c < 2 ^ N, (R (t + 1) c).ctrl.rdIn = (cfgAt tm x (t + 1)).inputSymbol := by
      intro c hc
      have hip := (cfgAt tm x (t + 1)).inputPos.isLt
      set cin := (cfgAt tm x (t + 1)).inputPos.val + 1 with hcin
      obtain ⟨e1, e2, -⟩ := hagree cin (by omega)
      have hH : (R (t + 1) cin).inH = true := by rw [e2]; simp [cellOf, hcin]
      obtain ⟨hU, -⟩ := hrun.U (t + 1) ht cin (by omega)
      rw [ctrl_const hrun ht c hc, ← ctrl_const hrun ht cin (by omega), (hU hH).2, e1,
        inputSymbol_eq_readIn]
      rfl
    have hrdW : ∀ c < 2 ^ N, ∀ i, (R (t + 1) c).ctrl.rdW i =
        (cfgAt tm x (t + 1)).workTapeSymbols i := by
      intro c hc i
      have hb := h.hS (t + 1) i
      generalize hz : (cfgAt tm x (t + 1)).workTapePos i = z at hb
      have hz1 : |z| ≤ S := by rw [Int.abs_eq_natAbs]; exact_mod_cast hb
      rw [abs_le] at hz1
      obtain ⟨cw, hcw⟩ : ∃ cw : ℕ, (cw : ℤ) = ((2 ^ (N - 1) : ℕ) : ℤ) + z :=
        ⟨(((2 ^ (N - 1) : ℕ) : ℤ) + z).toNat, Int.toNat_of_nonneg (by omega)⟩
      have hcwN : cw < 2 ^ N := by omega
      obtain ⟨-, -, e3, e4, -⟩ := hagree cw hcwN
      have hH : (R (t + 1) cw).wH i = true := by
        rw [e4]; simp only [cellOf, decide_eq_true_eq, hz]; omega
      obtain ⟨-, hU⟩ := hrun.U (t + 1) ht cw hcwN
      rw [ctrl_const hrun ht c hc, ← ctrl_const hrun ht cw hcwN, hU i hH, e3]
      simp only [cellOf, Cfg.workTapeSymbols, hz]
      congr 1
      omega
    intro c hc
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hagree c hc
    refine Cell.ext e1 e2 e3 e4 (Ctrl.ext e5 e6 (hrdIn c hc) (funext fun i => hrdW c hc i))

/-- At the end of a run the machine has halted with output starting with `false`. -/
theorem run_sound (h : Good tm x N S) {T : ℕ} {R : ℕ → ℕ → Cell k St}
    (hrun : IsRun (tmRules tm) N (exL tm x) (gB tm x) (gH tm x) T R) :
    (cfgAt tm x T).state = none ∧ (cfgAt tm x T).output.head? = some false := by
  have hFn := hrun.Fn
  rw [run_sim h hrun T le_rfl _ (by have := Nat.one_le_two_pow (n := N); omega)] at hFn
  exact hFn

/-- **Completeness of the simulation**: a run of the machine halting with output `[false]` is a
run of the local rules. -/
theorem run_complete (h : Good tm x N S) {T0 : ℕ} (hT0 : (cfgAt tm x T0).state = none)
    (hmin : ∀ t < T0, (cfgAt tm x t).state ≠ none) (hout : (cfgAt tm x T0).output = [false]) :
    IsRun (tmRules tm) N (exL tm x) (gB tm x) (gH tm x) T0
      (fun t c => cellOf (2 ^ (N - 1)) (cfgAt tm x t) c) := by
  have hN := h.hN
  have hx := h.hx
  refine ⟨?_, ?_, fun t _ c _ => cell_U t c, fun t _ c _ => rfl,
    fun t _ => cell_dead h t (Or.inl rfl), fun t _ => cell_dead h t (Or.inr rfl), ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos T0 with h0 | h0
    · subst h0; simp [cfgAt, MultiTapeTM.runFrom] at hT0
    · exact h0
  · intro c _
    rw [init_cells tm x (by omega) hx]
    rfl
  · intro t ht c hc1 hc2
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (hmin t ht)
    refine ⟨q, hq, ?_⟩
    show VAct (tm.tr q (cfgAt tm x t).inputSymbol (cfgAt tm x t).workTapeSymbols) _ _ _ _
    rw [cfgAt_succ]
    refine VAct_cellOf tm _ hq hc1 fun b hb => ?_
    have h1 : (cfgAt tm x (t + 1)).output = (cfgAt tm x t).output ++ [b] := by
      rw [cfgAt_succ, MultiTapeTM.step_of_state hq]
      simp [Action.apply, hb]
    have h2 := output_prefix (tm := tm) (x := x) (t + 1) (T0 - (t + 1))
    rw [show t + 1 + (T0 - (t + 1)) = T0 by omega, hout, h1] at h2
    have := h2.length_le
    simp only [List.length_append, List.length_singleton, List.length_cons,
      List.length_nil] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  · refine ⟨hT0, ?_⟩
    show (cfgAt tm x T0).output.head? = some false
    rw [hout]; rfl

end Red
