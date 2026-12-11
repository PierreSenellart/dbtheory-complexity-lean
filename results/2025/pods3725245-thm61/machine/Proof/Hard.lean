import Proof.Poly
import CslibFrontier.Computability.Complexity.Reduction.Guard

/-!
# NP-hardness from a gadget
-/

namespace Res

open Problem Cslib.Complexity Turing.MultiTapeTM

namespace SG

variable (G : SG)

/-- The facts of the reduction, possibly reversed. -/
def redL (rv : Bool) (x : VertexCoverInstance) : List Fact :=
  if rv then (G.xi x.graph).map revF else G.xi x.graph

/-- The reduction. -/
def red (rv : Bool) (x : VertexCoverInstance) : Instance :=
  ⟨(G.redL rv x).toFinset, G.kk x.graph x.k⟩

/-- The reduction, as the pair encoded by `Spec.enc`. -/
def redPair (rv : Bool) (x : VertexCoverInstance) : List Fact × ℕ :=
  (sortF (G.redL rv x), G.kk x.graph x.k)

set_option maxHeartbeats 2000000 in
theorem redL_poly (rv : Bool) : ComputableInPolyTime (G.redL rv) encVertexCoverInstance
    (encList Spec.encFact) := by
  have hx := G.xi_poly
  cases rv
  · have e : G.redL false = fun x => G.xi x.graph := by funext x; simp [redL]
    rw [e]; exact hx
  · have hr : ComputableInPolyTime revF Spec.encFact Spec.encFact := by
      unfold revF Spec.encFact; fun_prop
    have e : G.redL true = fun x => (G.xi x.graph).map revF := by funext x; simp [redL]
    rw [e]
    exact ComputableInPolyTime.mapWith (f := fun p : VertexCoverInstance × Fact => revF p.2)
      (hr.comp (ComputableInPolyTime.snd _ _)) ComputableInPolyTime.id' hx

set_option maxHeartbeats 2000000 in
theorem kk_poly : ComputableInPolyTime (fun x : VertexCoverInstance => G.kk x.graph x.k)
    encVertexCoverInstance encNat := by
  have hc := copies_poly
  unfold kk
  fun_prop

theorem red_poly (rv : Bool) :
    ComputableInPolyTime (G.red rv) encVertexCoverInstance Spec.enc := by
  have e : (fun x => Spec.toPair (G.red rv x)) = G.redPair rv := by
    funext x
    simp [Spec.toPair_apply, red, redPair, sortF_eq]
  have h : ComputableInPolyTime (G.redPair rv) encVertexCoverInstance
      (encPair (encList Spec.encFact) encNat) :=
    (sortF_poly.comp (G.redL_poly rv)).prod G.kk_poly
  rw [← e] at h
  exact h

end SG

/-- An instance that is never a yes-instance: its only fact has a label outside the alphabet. -/
def badInst (P : Param) : Instance := ⟨{(0, P.alphabet.sup id + 1, 0)}, 0⟩

theorem badInst_not (P : Param) : ¬ IsYes P (badInst P) := by
  rintro ⟨h, -⟩
  have := h _ (Finset.mem_singleton_self _)
  have hle := Finset.le_sup (f := id) this
  simp only [id] at hle
  omega

theorem guard_poly : ComputableInPolyTime
    (fun x : VertexCoverInstance => decide (x.k ≤ x.graph.vertices.toFinset.card))
    encVertexCoverInstance encBool := by
  simp_rw [← Graph.length_distinctVertices]
  fun_prop

/-- **Gadgets imply hardness** (Proposition 4.11, with the reversal of Proposition 6.3). -/
theorem npHard_of_gadget (P : Param) (G : SG) (rv : Bool)
    (hV : G.Valid P.alphabet (if rv then revL P.lang else P.lang)) :
    NPHard Spec.enc {i | IsYes P i} := by
  refine VertexCover_npHard.trans ?_
  refine PolyTimeReducible.of_guard (badInst P) guard_poly (SG.red_poly G rv) (badInst_not P) ?_
  intro x
  simp only [Set.mem_setOf_eq, decide_eq_true_eq]
  by_cases hk : x.k ≤ x.graph.vertices.toFinset.card
  · rw [G.correct hV x hk]
    simp only [hk, true_and, isYes_iff, SG.red, SG.redL]
    cases rv
    · simp
    · simp only [if_true] at hV ⊢
      have e : ((G.xi x.graph).map revF).toFinset = (G.xi x.graph).toFinset.image revF := by
        ext f; simp
      rw [e, yes_image_revF]
  · simp only [hk, false_and, iff_false]
    intro hx
    exact hk (mem_VertexCover_iff_exists_card_le.1 hx).1

end Res
