import Spec

/-!
# The Boolean cases of `MainStatement`

For a CQ with an empty head, `Problem.count q` is the constant function `0`, so
`MainStatement` implies that every function in #P is computable in polynomial time.
This file is checked with `lake env lean REPORT.lean`; it is not part of the build targets.
-/

open Problem Turing.MultiTapeTM Cslib.Complexity

namespace Report

lemma dup_eq_zero_of_card_le {B : Multiset ℚ} (h : Multiset.card B ≤ 1) : dup B = 0 := by
  unfold dup
  rw [ite_eq_right_iff]
  intro hex
  exfalso
  revert hex
  rintro ⟨a, _, ha⟩
  have := Multiset.count_le_card a B
  omega

/-- For a Boolean CQ (empty head), `count q` is `0` on every instance. -/
lemma count_eq_zero_of_boolean (q : Param) (hq : q.case.query.head = []) (I : Instance) :
    count q I = 0 := by
  have hagg : ∀ D, aggValue q D = 0 := by
    intro D
    apply dup_eq_zero_of_card_le
    rw [Multiset.card_map]
    have harity : q.case.query.arity = 0 := by simp [CQ.arity, hq]
    have : Subsingleton (Fin q.case.query.arity → ℤ) := by
      rw [harity]; infer_instance
    exact Finset.card_le_one.2 fun a _ b _ => Subsingleton.elim a b
  unfold count
  split_ifs
  · simp [shapley, utility, hagg]
  · rfl

/-- `Q₀() ← R₀(x₀), R₁(x₀, x₁), R₂(x₁)`: Boolean, without self-joins, not hierarchical. -/
def q0 : CQ := ⟨[], [⟨0, [.var 0]⟩, ⟨1, [.var 0, .var 1]⟩, ⟨2, [.var 1]⟩]⟩

lemma q0_noSelfJoins : q0.NoSelfJoins := by unfold CQ.NoSelfJoins q0; decide

lemma q0_safe : q0.Safe := by simp [CQ.Safe, q0]

lemma q0_not_sq : ¬ q0.IsSqHierarchical := by
  rintro ⟨hall, -⟩
  have h0 : 0 ∈ q0.vars := by decide
  have h1 : 1 ∈ q0.vars := by decide
  rcases hall 0 h0 1 h1 with h | h | h <;> revert h <;> decide

/-- The case of `Q₀`. -/
def c0 : Case := ⟨q0, q0_noSelfJoins, q0_safe, q0_not_sq⟩

/-- `MainStatement` implies that every function in #P (for any encoding of its instances) is
computable in polynomial time. -/
theorem sharpP_polytime_of_mainStatement (h : MainStatement) {α : Type}
    (encA : α ↪ List Bool) (f : α → ℕ) (hf : f ∈ SharpP encA) :
    ComputableInPolyTime f encA encNat := by
  obtain ⟨q, hq, hhard⟩ := h c0
  have hc : q.case.query.head = [] := by
    have : q.case = c0 := hq
    rw [this]; rfl
  have hzero : count q = fun _ => 0 := funext (count_eq_zero_of_boolean q hc)
  rw [hzero] at hhard
  exact hhard.computableInPolyTime (ComputableInPolyTime.const 0) hf

end Report

#print axioms Report.sharpP_polytime_of_mainStatement
