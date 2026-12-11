import Spec
import Proof.Reduction

/-!
# Theorem 1.4: computing the normal bound is NP-hard

The paper (Section 6 / Appendix B) proves hardness of the optimization problem by a Turing
reduction (ellipsoid method on the dual LP, from the NP-hardness of membership in `Δ(DC)`, itself
reduced from Hitting Set). `MainStatement` asks for NP-hardness of the decision version under
first-order reductions, i.e. a many-one reduction, so we give a direct one, from NAE-SAT. It keeps
the paper's idea of hard combinatorics in the choice of the step function `s_W` (the set `W`
being a set of literals), with all constants in `{0, 1}` and threshold `2`:

* every literal `ℓ` gives `(∅, {ℓ}, 1)`; every variable `x` gives `({x, ¬x}, [n], 0)`; every
  clause `C` gives `(lits C, [n], 0)` and `(¬lits C, [n], 0)`;
* a NAE-assignment `σ` gives the feasible normal function `s_{W_σ} + s_{W_¬σ}` of value `2`
  (`W_σ` the false literals of `σ`);
* conversely, a step function `s_W` with positive weight in a feasible normal function avoids
  the forbidden sets, so `W` misses at least one literal per variable; summing the literal
  constraints gives `(N + 1) · h([n]) ≤ 2N` unless some `W` encodes a NAE-assignment.

See `Proof/Core.lean` (the equivalence), `Proof/Interp.lean` (the interpretation) and
`Proof/Reduction.lean` (its correctness).
-/

open FirstOrder Language Structure DescriptiveComplexity Spec NDProof

namespace NDProof

variable (A : Type) [Language.sat.Structure A] [LinearOrder A]

theorem inX_sub_inY (c : ConT (M A)) (v : VarT (M A)) (h : NDInX c.1 v.1) : NDInY c.1 v.1 := by
  rw [ndInX_iff] at h
  rw [ndInY_iff]
  rcases ht : c.1.1.1 <;> rcases ht' : v.1.1.1 <;> simp_all [inXS, inYS]

theorem correct_iff [Finite A] [Nonempty A] :
    NAESAT A ↔ (Spec.wellFormed ⊓ Spec.problem) (M A) := by
  let _ := Fintype.ofFinite A
  classical
  rw [DecisionProblem.min_holds]
  have hwf : Spec.wellFormed (M A) := realize_wfSentence.mpr wf_M
  change NAESatisfiable A ↔ Spec.wellFormed (M A) ∧ Holds (M A)
  rw [and_iff_right hwf]
  have hyes : Holds (M A) ↔ YesOf (M A) := ⟨fun ⟨_, h⟩ => h, fun h => ⟨inferInstance, h⟩⟩
  rw [hyes]
  unfold YesOf
  have hpre : ∀ c : ConT (M A),
      (∀ v : VarT (M A), NDInX c.1 v.1 → NDInY c.1 v.1) ∧ numOf (NDCDen c.1) ≠ 0 := by
    intro c
    refine ⟨inX_sub_inY A c, ?_⟩
    rw [numOf_cDen c.1 ((ndCon_iff _).mp c.2)]
    exact one_ne_zero
  rw [and_iff_right hpre, numOf_bDen, and_iff_right one_ne_zero, threshold_eq, boundOf_eq]
  exact nae_iff

/-- **NAE-SAT reduces to the normal-bound problem**, by a relativized ordered first-order
reduction. -/
noncomputable def naeSat_reduction : NAESAT ≤ʳᶠᵒ[≤] (Spec.wellFormed ⊓ Spec.problem) where
  Tag := Tg
  dim := 1
  toRelInterpretation := interp
  dom_nonempty A _ _ _ _ :=
    ⟨.lit true, fun _ => Classical.arbitrary A, by simp [interp]⟩
  correct A _ _ _ _ := correct_iff A

end NDProof

/-- **Theorem 1.4**: the (decision version of the) normal bound is NP-hard. -/
theorem main : MainStatement :=
  NP.hard_of_relOrderedReduction naeSat_reduction naeSat_NP_hard
