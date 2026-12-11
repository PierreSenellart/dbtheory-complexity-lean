import Spec

/-!
# The Boolean cases of `MainStatement`

Checked part of `REPORT.md`. For a case whose query has an empty head, `Problem.count` is `0`
on every instance, so the problem of `Spec` (restricted or not) is `0` on every structure,
and `MainStatement` forces every `#P` problem to be the value of a post-processing term at
the oracle answer `0`.
-/

open FirstOrder Language DescriptiveComplexity Problem

namespace BooleanCase

/-- A Boolean query has at most one answer tuple, so `Dup` is always `0`. -/
theorem aggValue_eq_zero (p : Param) (hb : p.case.query.head = []) (D : Finset Fact) :
    aggValue p D = 0 := by
  have h0 : p.case.query.arity = 0 := by simp [CQ.arity, hb]
  have hsub : Subsingleton (Fin p.case.query.arity → ℤ) :=
    ⟨fun f g => funext fun i => absurd i.2 (by omega)⟩
  unfold aggValue dup
  refine ite_eq_right_iff.2 fun ⟨a, _, ha⟩ => absurd ha ?_
  have h1 : (p.case.query.answersFin D).card ≤ 1 := Finset.card_le_one_of_subsingleton _
  have h2 : ((p.case.query.answersFin D).val.map p.τ).count a ≤ 1 :=
    le_trans (Multiset.count_le_card _ _) (by simpa using h1)
  omega

theorem count_eq_zero (p : Param) (hb : p.case.query.head = []) (I : Instance) :
    count p I = 0 := by
  unfold count
  split_ifs
  · simp [shapley, utility, aggValue_eq_zero p hb]
  · rfl

theorem problem_eq_zero (p : Param) (hb : p.case.query.head = []) (A : Type)
    [(Spec.L p).Structure A] : Spec.problem p A = 0 := by
  simp only [Spec.problem, count_eq_zero p hb, dite_eq_ite, ite_self]

theorem restrict_eq_zero (p : Param) (hb : p.case.query.head = []) (A : Type)
    [(Spec.L p).Structure A] : (Spec.problem p).restrict (Spec.wfSentence p) A = 0 := by
  by_cases h : A ⊨ Spec.wfSentence p
  · rw [CountingProblem.restrict_of_realize _ _ _ h, problem_eq_zero p hb]
  · rw [CountingProblem.restrict_of_not_realize _ _ _ h]

/-- **`MainStatement` makes `#P` trivial**: if there is a case with a Boolean query, then
under `MainStatement` every `#P` problem is computed, on finite nonempty ordered structures,
by a post-processing term (polynomials in first-order definable cardinalities, powers of two,
`+ * - / %`) whose oracle answer is `0`. -/
theorem sharpP_of_mainStatement (hm : MainStatement) (c : Case) (hb : c.query.head = [])
    {L' : FirstOrder.Language.{0, 0}} [L'.IsRelational] (D : CountingProblem L') (hD : D ∈ SharpP) :
    ∃ t : PostTerm L', ∀ (A : Type) [L'.Structure A] [LinearOrder A] [Finite A] [Nonempty A],
      D A = t.eval A 0 := by
  obtain ⟨p, hp, hard⟩ := hm c
  have hb' : p.case.query.head = [] := by rw [← hb, ← hp]; rfl
  obtain ⟨f⟩ := hard D hD
  refine ⟨f.post, fun A _ _ _ _ => ?_⟩
  rw [f.correct A]
  congr 1
  exact restrict_eq_zero p hb' _

/-- The query `Q() ← R₀(x), R₁(x, y), R₂(y)`. -/
def q0 : CQ where
  head := []
  body := [⟨0, [.var 0]⟩, ⟨1, [.var 0, .var 1]⟩, ⟨2, [.var 1]⟩]

/-- `Q()` is a case of the result: no self-joins, safe, and not sq-hierarchical (it is not
even all-hierarchical, since `atoms(x) = {R₀, R₁}` and `atoms(y) = {R₁, R₂}`). -/
def case0 : Case where
  query := q0
  noSelfJoins := by simp [CQ.NoSelfJoins, q0]
  safe := by intro v hv; simp [q0] at hv
  notSqHierarchical := by
    rintro ⟨hall, -⟩
    have hx : 0 ∈ q0.vars := by decide
    have hy : 1 ∈ q0.vars := by decide
    rcases hall 0 hx 1 hy with h | h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)

theorem case0_boolean : case0.query.head = [] := rfl

#print axioms sharpP_of_mainStatement
#print axioms case0

end BooleanCase
