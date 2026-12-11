import Spec
import Proof.Words
import DescriptiveComplexity.Problems.Sat.Hardness

/-!
# Corollary 3: MCS Assessment is NP-hard, even with `z ≤ n`

Following Section 3 of the paper, SAT reduces to MCS Assessment: a CNF `φ` with `v` variables
is mapped to the strings `S₀ = x₁ x̄₁ … x_v x̄_v` and, for each clause `C`, the string
`R^{α-1} ℓ₁ R^{β-α} ℓ₂ … R^{v-γ}` with `R = x_v x̄_v … x₁ x̄₁`, and to the threshold
`z = v` (`k = z + 1 = v + 1` threshold elements). The strings `Zᵢ` are `v` maximal common
subsequences (Lemma 1), and there is another one iff `φ` is satisfiable (Lemmas 2–3), so the
number of MCSs exceeds `z = v ≤ 2v = n` iff `φ` is satisfiable.

The reduction is first-order (`MCSProof.interp`, over the ordered expansion of the CNF
vocabulary). Two adaptations make it first-order and remove the paper's WLOG assumptions
(no tautological clause, no variable in every clause):

* the clause strings accept clauses of any width (the gadget is the same); and
* the variables are three copies of the universe, the two fresh copies being constrained only
  by unit clauses `(1, x)` and `(2, x)`, which every assignment of the fresh variables to
  `true` satisfies. So every variable is avoided by some non-tautological clause, which is all
  that Lemma 1 needs, and satisfiability is unchanged.

The combinatorial argument is `MCSProof.countGe_iff_sat` (file `Proof/Comb.lean`), the
first-order side is in `Proof/Interp.lean` and `Proof/Words.lean`.
-/

open DescriptiveComplexity FirstOrder Language MCSProof

/-- SAT reduces to MCS Assessment with `z ≤ n`, on well-formed structures, by an ordered
first-order reduction. -/
noncomputable def sat_ordered_fo_reduction_mcs :
    SAT ≤ᶠᵒ[≤] (Spec.wellFormed ⊓ Spec.problem) where
  Tag := Tg
  dim := 3
  toInterpretation := interp
  correct A _ _ _ _ := by
    have := Fintype.ofFinite A
    change Satisfiable A ↔ (interp.Map A ⊨ Spec.wfSentence) ∧ Spec.Holds (interp.Map A)
    rw [Spec.realize_wfSentence]
    exact ⟨fun h => ⟨wf_MA, holds_MA.mpr h⟩, fun h => holds_MA.mp h.2⟩

theorem main : MainStatement :=
  NP.hard_of_orderedReduction sat_ordered_fo_reduction_mcs sat_NP_hard
