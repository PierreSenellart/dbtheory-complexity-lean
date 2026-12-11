import Proof.SimDefs
import Proof.SimBits

/-!
# The intended model of the simulation program
-/

namespace ProofSim

open Problem Turing Turing.MultiTapeTM

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]

/-- All predicate symbols: the finite ones and those of the input head positions. -/
abbrev PSym (k : ℕ) (State : Type) : Type := FSym k State ⊕ ℕ

noncomputable def symP (m : ℕ) : PSym k State → IdbSym
  | .inl s => symF m s
  | .inr j => symInp k State m j

theorem symP_eq_symF {m : ℕ} {ps : PSym k State} {s : FSym k State} :
    symP m ps = symF m s ↔ ps = .inl s := by
  constructor
  · intro h
    rcases ps with s' | j
    · simp only [symP, symF, IdbSym.mk.injEq] at h
      rw [fcode_injective h.1]
    · simp only [symP, symF, symInp, IdbSym.mk.injEq] at h
      have := fcode_lt (k := k) (State := State) s
      omega
  · rintro rfl; rfl

theorem symP_eq_symInp {m j : ℕ} {ps : PSym k State} :
    symP m ps = symInp k State m j ↔ ps = .inr j := by
  constructor
  · intro h
    rcases ps with s' | j'
    · simp only [symP, symF, symInp, IdbSym.mk.injEq] at h
      have := fcode_lt (k := k) (State := State) s'
      omega
    · simp only [symP, symInp, IdbSym.mk.injEq] at h
      rw [show j' = j by omega]
  · rintro rfl; rfl

/-- The configuration after `t` steps. -/
noncomputable def run (tm : MultiTapeTM k Bool State) (x : List Bool) (t : ℕ) :
    Cfg k Bool State x := tm.runFrom (tm.initCfg x) t

theorem run_succ (tm : MultiTapeTM k Bool State) (x : List Bool) (t : ℕ) :
    run tm x (t + 1) = tm.step (run tm x t) := by
  simp only [run, runFrom_succ]

/-- The intended meaning of the predicates. -/
def Intd (tm : MultiTapeTM k Bool State) (m : ℕ) (x : List Bool) : PSym k State → List ℕ → Prop
  | .inl .bit, l => ∃ v ≤ 1, l = [v]
  | .inl .tzero, l => l = bitsR m 0
  | .inl .tsucc, l => ∃ v, v + 1 < 2 ^ m ∧ l = bitsR m v ++ bitsR m (v + 1)
  | .inl .csucc, l => ∃ v, v + 1 < 2 ^ (m + 1) ∧ l = bitsR (m + 1) v ++ bitsR (m + 1) (v + 1)
  | .inl .cdiff, l => ∃ u v, u < 2 ^ (m + 1) ∧ v < 2 ^ (m + 1) ∧ u ≠ v ∧
      l = bitsR (m + 1) u ++ bitsR (m + 1) v
  | .inl .coff, l => l = bitsR (m + 1) (2 ^ m)
  | .inl .call, l => ∃ c < 2 ^ (m + 1), l = bitsR (m + 1) c
  | .inl .acc, l => l = [] ∧ ∃ t < 2 ^ m, (run tm x t).state = none ∧
      OutView.ofList (run tm x t).output = .one true
  | .inl (.st q), l => ∃ t < 2 ^ m, l = bitsR m t ∧ (Feature.state q).Holds (run tm x t)
  | .inl (.out o), l => ∃ t < 2 ^ m, l = bitsR m t ∧ (Feature.out o).Holds (run tm x t)
  | .inl (.sit σ), l => ∃ t < 2 ^ m, l = bitsR m t ∧ (Feature.sit σ).Holds (run tm x t)
  | .inl (.hd i), l => ∃ t < 2 ^ m, ∃ c < 2 ^ (m + 1), l = bitsR m t ++ bitsR (m + 1) c ∧
      (Feature.head i ((c : ℤ) - 2 ^ m)).Holds (run tm x t)
  | .inl (.nhd i), l => ∃ t < 2 ^ m, ∃ c < 2 ^ (m + 1), l = bitsR m t ++ bitsR (m + 1) c ∧
      ¬ (Feature.head i ((c : ℤ) - 2 ^ m)).Holds (run tm x t)
  | .inl (.wr i s), l => ∃ t < 2 ^ m, l = bitsR m t ∧ (Feature.read i s).Holds (run tm x t)
  | .inl (.cl i s), l => ∃ t < 2 ^ m, ∃ c < 2 ^ (m + 1), l = bitsR m t ++ bitsR (m + 1) c ∧
      (Feature.cell i ((c : ℤ) - 2 ^ m) s).Holds (run tm x t)
  | .inl (.inr a), l => ∃ t < 2 ^ m, l = bitsR m t ∧ (Feature.inRead a).Holds (run tm x t)
  | .inr j, l => ∃ t < 2 ^ m, l = bitsR m t ∧ (Feature.inPos j).Holds (run tm x t)

/-! ### Evaluation of the variable blocks -/

theorem map_tms (vs : List ℕ) (ν : ℕ → ℕ) : (tms vs).map (Term.eval ν) = vs.map ν := by
  simp [tms, List.map_map, Function.comp_def, Problem.Term.eval]

theorem map_vblk (b l : ℕ) (ν : ℕ → ℕ) :
    (vblk b l).map ν = (List.range l).map (fun i => ν (b + i)) := by
  simp [vblk, List.map_map, Function.comp_def]

@[simp] theorem length_vT (m : ℕ) : (vT m).length = m := by simp [vT, vblk]
@[simp] theorem length_vT' (m : ℕ) : (vT' m).length = m := by simp [vT', vblk]
@[simp] theorem length_vC (m : ℕ) : (vC m).length = m + 1 := by simp [vC, vblk]
@[simp] theorem length_vC' (m : ℕ) : (vC' m).length = m + 1 := by simp [vC', vblk]

/-- An assignment of four blocks of values to the four blocks of variables. -/
def asg4 (a b c d : List ℕ) : ℕ → ℕ := fun v => (a ++ b ++ c ++ d).getD v 0

theorem range_map_getD (pre blk post : List ℕ) :
    (List.range blk.length).map (fun i => (pre ++ blk ++ post).getD (pre.length + i) 0) = blk := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
    rw [List.append_assoc, List.getElem?_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa using h2)]
    simp [List.getElem?_eq_getElem (by simpa using h2)]

variable {m : ℕ} {a b c d : List ℕ}

theorem asg4_vT (ha : a.length = m) : (vT m).map (asg4 a b c d) = a := by
  rw [vT, map_vblk]
  have := range_map_getD [] a (b ++ c ++ d)
  simp only [List.nil_append, List.length_nil, zero_add] at this
  rw [← ha]
  simpa [asg4, List.append_assoc] using this

theorem asg4_vT' (ha : a.length = m) (hb : b.length = m) : (vT' m).map (asg4 a b c d) = b := by
  rw [vT', map_vblk]
  have := range_map_getD a b (c ++ d)
  subst ha
  rw [← hb] at this ⊢
  simpa [asg4, List.append_assoc] using this

theorem asg4_vC (ha : a.length = m) (hb : b.length = m) (hc : c.length = m + 1) :
    (vC m).map (asg4 a b c d) = c := by
  rw [vC, map_vblk]
  have := range_map_getD (a ++ b) c d
  simp only [List.length_append, ha, hb, hc] at this
  rw [two_mul]
  simpa [asg4, List.append_assoc] using this

theorem asg4_vC' (ha : a.length = m) (hb : b.length = m) (hc : c.length = m + 1)
    (hd : d.length = m + 1) : (vC' m).map (asg4 a b c d) = d := by
  rw [vC', map_vblk]
  have := range_map_getD (a ++ b ++ c) d []
  simp only [List.length_append, ha, hb, hc, hd, List.append_nil] at this
  have e : m + m + (m + 1) = 3 * m + 1 := by ring
  rw [e] at this
  simpa [asg4, List.append_assoc] using this

theorem append_eq_bits {l₁ l₂ u v : List ℕ} (h : l₁ ++ l₂ = u ++ v) (hl : l₁.length = u.length) :
    l₁ = u ∧ l₂ = v := List.append_inj h hl

end ProofSim
