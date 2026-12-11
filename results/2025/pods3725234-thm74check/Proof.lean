import Spec
import Proof.Correct
import DescriptiveComplexity.Problems.CliqueFamily
import DescriptiveComplexity.Problems.Sat.Hardness
import DescriptiveComplexity.OrderedComposition
import DescriptiveComplexity.Hierarchy

/-!
# Theorem 7.4: `k-Check Sufficient Reason({0,1}, D_H)` is coNP-hard

Following the paper, the complement of the problem is shown NP-hard by a
reduction from Vertex Cover: here, an ordered first-order reduction from the
complement of Vertex Cover (`VCRed.interp`, correct by `VCRed.main_sem`).
coNP-hardness of the complement of Vertex Cover comes from the NP-hardness
of Vertex Cover (through SAT, Clique and Independent Set), by complementing the
reductions.
-/

open FirstOrder Language Structure DescriptiveComplexity Spec VCRed

namespace VCRed

theorem main_sem' {A : Type} [Language.markedGraph.Structure A] [LinearOrder A] [Finite A]
    [Nonempty A] {p k : ℕ} (hp : 1 ≤ p) (hk : k = 2 * p + 1) :
    ¬HasSmallVertexCover A ↔
      WFOn (Pos' (p := p) (A := A)) Neg' Comp' InX' One' (fun _ c => Comp' c) ∧
        CheckOn k (Pos' (p := p) (A := A)) Neg' Comp' XOne' InX' One' := by
  subst hk
  exact main_sem hp

/-- The ordered first-order reduction from the complement of Vertex Cover to
`k-Check Sufficient Reason({0,1}, D_H)` on well-formed structures. -/
noncomputable def reduction (q : Problem.Param) :
    VertexCoverᶜ ≤ᶠᵒ[≤] (Spec.wellFormed q ⊓ Spec.problem q) where
  Tag := Tg (q.1 / 2)
  dim := 2
  toInterpretation := interp (q.1 / 2)
  correct A _ _ _ _ := by
    have hp : 1 ≤ q.1 / 2 := by
      obtain ⟨k, -, h3⟩ := q
      simp only
      omega
    have hk : q.1 = 2 * (q.1 / 2) + 1 := by
      obtain ⟨k, ⟨r, hr⟩, -⟩ := q
      simp only
      omega
    have hpos : SRIsPos (A := (interp (q.1 / 2)).Map A) = fun x => PosC x.1 x.2 :=
      funext fun x => propext (map_pos x)
    have hneg : SRIsNeg (A := (interp (q.1 / 2)).Map A) = fun x => NegC x.1 x.2 :=
      funext fun x => propext (map_neg x)
    have hcomp : SRComp (A := (interp (q.1 / 2)).Map A) = fun x => CompC x.1 x.2 :=
      funext fun x => propext (map_comp x)
    have hxone : SRXOne (A := (interp (q.1 / 2)).Map A) = fun x => XOneC x.1 x.2 :=
      funext fun x => propext (map_xOne x)
    have hinx : SRInX (A := (interp (q.1 / 2)).Map A) = fun x => InXC x.1 x.2 :=
      funext fun x => propext (map_inX x)
    have hone : SROne (A := (interp (q.1 / 2)).Map A) = fun x y => OneC x.1 x.2 y.1 y.2 :=
      funext fun x => funext fun y => propext (map_one x y)
    have hdefd : SRDefd (A := (interp (q.1 / 2)).Map A) = fun _ y => CompC y.1 y.2 :=
      funext fun x => funext fun y => propext (map_defd x y)
    change ¬HasSmallVertexCover A ↔
      ((interp (q.1 / 2)).Map A ⊨ wfSentence q) ∧
        CheckOn q.1 (SRIsPos (A := (interp (q.1 / 2)).Map A)) SRIsNeg SRComp SRXOne SRInX SROne
    rw [realize_wfSentence, hpos, hneg, hcomp, hxone, hinx, hone, hdefd]
    exact main_sem' hp hk

end VCRed

/-- The complement of Vertex Cover is coNP-hard. -/
theorem vertexCover_compl_coNP_hard : coNP.Hard VertexCoverᶜ :=
  (hard_piP_succ_iff 0 _).mpr fun Q hQ => by
    obtain ⟨g⟩ := sat_hard_of_sigmaSODefinable Qᶜ ((piSODefinable_iff_compl 1 Q).mp hQ)
    exact ⟨((((g.trans sat_ordered_fo_reduction_clique).trans_fo
      clique_fo_reduction_indSet).trans_fo indSet_fo_reduction_vertexCover).compl.congrSource
        fun A _ _ => not_not).toRel⟩

theorem main : MainStatement := fun q =>
  coNP.hard_of_orderedReduction (VCRed.reduction q) vertexCover_compl_coNP_hard
