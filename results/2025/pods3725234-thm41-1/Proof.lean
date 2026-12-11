import Spec
import Proof.Main

/-!
# Theorem 4.1 (1): k-Minimum Sufficient Reason(ℝ, D_p) is NP-hard

Following the paper's proof, Vertex Cover reduces to k-Minimum Sufficient Reason(ℝ, D_p):
the dimensions are the vertices, the input vector is `0`, each edge `{u, v}` gives `(k+1)/2`
negative examples (value `1 + ε_h` on `u` and `v`) and their positive "guards" (one of the two
coordinates lowered to `ε_h`). A set of dimensions is a sufficient reason iff it is a vertex
cover (`Proof.gSuff_zero_iff`). To keep the bound positive, the reduction adds one disjoint edge
`{X, Y}` and the bound becomes `ℓ + 1`.

The reduction is a relativized ordered first-order interpretation (`Proof.interp`), whose
correctness is `Proof.holds_iff` together with the well-formedness of its images
(`Proof.wf`).
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

/-- The number `(k + 1) / 2` of perturbation levels. -/
def Hq (q : Problem.Param) : ℕ := (q.k + 1) / 2

/-- The number of bit positions. -/
def Bq (q : Problem.Param) : ℕ := Hq q + 4

/-- **The reduction**: Vertex Cover relativized-ordered-FO-reduces to k-Minimum Sufficient
Reason(ℝ, D_p) on well-formed structures. -/
noncomputable def reduction (q : Problem.Param) :
    VertexCover ≤ʳᶠᵒ[≤] (Spec.wellFormed q ⊓ Spec.problem q) where
  Tag := MTag (Hq q) (Bq q)
  dim := 2
  toRelInterpretation := interp (Hq q) (Bq q)
  dom_nonempty := fun A _ _ _ _ => by
    obtain ⟨m, hm⟩ : ∃ m : A, ∀ a, m ≤ a := Finite.exists_min id
    exact ⟨.inp, ![m, m], (realize_dom _ _).mpr ⟨rfl, hm⟩⟩
  correct := fun A _ _ _ _ => by
    obtain ⟨m, hm⟩ : ∃ m : A, ∀ a, m ≤ a := Finite.exists_min id
    have hB : Hq q + 4 < 2 ^ Bq q := Nat.lt_two_pow_self
    have hkH : q.k + 1 = 2 * Hq q := by
      obtain ⟨j, hj⟩ := q.k_odd
      unfold Hq
      omega
    show HasSmallVertexCover A ↔ (_ ⊨ Spec.wfAll) ∧ Spec.Holds _ q.k q.p
    rw [holds_iff m hm hB q.k q.p q.k_odd hkH q.p_pos, HasSmallVertexCover]
    exact ⟨fun h => ⟨wf m hm hB, h.2⟩, fun h => ⟨‹_›, h.2⟩⟩

end Proof

theorem main : MainStatement := fun q =>
  NP.hard_of_relOrderedReduction (Proof.reduction q) vertexCover_NP_hard
