import Proof.HardInterp

/-!
# The reduction from Vertex Cover: well-formedness of the image
-/

namespace MFProof

open Spec DescriptiveComplexity FirstOrder Language Structure

set_option linter.unusedSectionVars false

theorem isLinOrd_of_iff {X : Type} [LinearOrder X] (R : X → X → Prop)
    (h : ∀ x y, R x y ↔ x ≤ y) : IsLinOrd R :=
  ⟨fun a => (h a a).mpr le_rfl, fun a b c h1 h2 => (h a c).mpr
      (le_trans ((h a b).mp h1) ((h b c).mp h2)),
    fun a b h1 h2 => le_antisymm ((h a b).mp h1) ((h b a).mp h2),
    fun a b => (le_total a b).imp (h a b).mpr (h b a).mpr⟩

section WFImage

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A]

theorem fin2_eq_iff {v w : Fin 2 → A} : v = w ↔ v 0 = w 0 ∧ v 1 = w 1 := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ => funext fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1

theorem fin2_eq_const {v : Fin 2 → A} {a : A} : v = (fun _ => a) ↔ v 0 = a ∧ v 1 = a :=
  fin2_eq_iff

variable (m : A)

/-- The tail of an edge of the interpreted network. -/
def tl : VT → (Fin 2 → A) → VT × (Fin 2 → A)
  | .eS, _ => (.sigma, fun _ => m)
  | .eL, w => (.enode, w)
  | .eR, w => (.enode, w)
  | .eT, w => (.vtx, fun _ => w 0)
  | _, _ => (.sigma, fun _ => m)

/-- The head of an edge of the interpreted network. -/
def hd : VT → (Fin 2 → A) → VT × (Fin 2 → A)
  | .eS, w => (.enode, w)
  | .eL, w => (.vtx, fun _ => w 0)
  | .eR, w => (.vtx, fun _ => w 1)
  | .eT, _ => (.tau, fun _ => m)
  | _, _ => (.tau, fun _ => m)

variable {m} (hm : ∀ y : A, m ≤ y)
include hm

theorem bot_iff (x : A) : (∀ y, x ≤ y) ↔ x = m :=
  ⟨fun h => le_antisymm (h m) (hm x), fun h y => h ▸ hm y⟩

theorem isMinW_iff (w : Fin 2 → A) : isMinW w ↔ w = fun _ => m := by
  rw [isMinW, bot_iff hm, bot_iff hm, fin2_eq_const]

theorem tail_iff (t : VT) (w : Fin 2 → A) (t' : VT) (w' : Fin 2 → A) :
    MFTail (A := U A) (t, w) (t', w') ↔ edgeP t w ∧ ((t', w') : VT × (Fin 2 → A)) = tl m t w := by
  rw [i_tail]
  cases t <;> cases t' <;>
    simp only [tailP, edgeP, tl, isMinW_iff hm, fin2_eq_iff, fin2_eq_const, Prod.mk.injEq,
      reduceCtorEq, false_and, and_false, true_and, and_true]
  all_goals first
    | tauto
    | (constructor <;> intro h <;> simp_all)

theorem head_iff (t : VT) (w : Fin 2 → A) (t' : VT) (w' : Fin 2 → A) :
    MFHead (A := U A) (t, w) (t', w') ↔ edgeP t w ∧ ((t', w') : VT × (Fin 2 → A)) = hd m t w := by
  rw [i_head]
  cases t <;> cases t' <;>
    simp only [headP, edgeP, hd, isMinW_iff hm, fin2_eq_iff, fin2_eq_const, Prod.mk.injEq,
      reduceCtorEq, false_and, and_false, true_and, and_true]
  all_goals first
    | tauto
    | (constructor <;> intro h <;> simp_all)

theorem src_iff' (t : VT) (w : Fin 2 → A) :
    MFSrc (A := U A) (t, w) ↔ t = .sigma ∧ w = fun _ => m := by
  rw [i_src]
  cases t <;> simp [srcP, isMinW_iff hm]

theorem snk_iff' (t : VT) (w : Fin 2 → A) :
    MFSnk (A := U A) (t, w) ↔ t = .tau ∧ w = fun _ => m := by
  rw [i_snk]
  cases t <;> simp [snkP, isMinW_iff hm]

theorem bit_iff (t : VT) (w : Fin 2 → A) (t' : VT) (w' : Fin 2 → A) :
    MFBit (A := U A) (t, w) (t', w') ↔ t = .eS ∧ realP w ∧ t' = .pos ∧ w' = fun _ => m := by
  rw [i_bit]
  cases t <;> cases t' <;> simp [bitP, isMinW_iff hm]

/-- **The image of the reduction is well formed.** -/
theorem image_WF : WF (U A) := by
  refine ⟨@isLinOrd_of_iff (VT × (Fin 2 → A)) tagTupleOrder (MFLe (A := U A))
      fun x y => (i_le x y).trans (tagTupleLe_iff_le x y), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, w⟩
    simp only [i_node, i_edge, i_pos, src_iff' hm, snk_iff' hm, i_inf, i_kappa]
    cases t <;> simp [nodeP, edgeP, infP, kapP] <;> tauto
  · rintro ⟨t, w⟩ ⟨t', w'⟩
    simp only [tail_iff hm, head_iff hm, bit_iff hm, src_iff' hm, snk_iff' hm, i_edge, i_node,
      i_pos]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨he, h⟩
      refine ⟨he, ?_⟩
      cases t <;> simp only [tl, edgeP, Prod.mk.injEq] at h he ⊢ <;> rw [h.1] <;> simp [nodeP]
    · rintro ⟨he, h⟩
      refine ⟨he, ?_⟩
      cases t <;> simp only [hd, edgeP, Prod.mk.injEq] at h he ⊢ <;> rw [h.1] <;> simp [nodeP]
    · rintro ⟨rfl, hr, rfl, -⟩
      exact ⟨hr, rfl⟩
    · rintro ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      rfl
    · rintro ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      rfl
  · rintro ⟨t, w⟩ ⟨t1, w1⟩ ⟨t2, w2⟩
    simp only [tail_iff hm, head_iff hm]
    exact ⟨fun h1 h2 => h1.2.trans h2.2.symm, fun h1 h2 => h1.2.trans h2.2.symm⟩
  · rintro ⟨t, w⟩ he
    exact ⟨tl m t w, (tail_iff hm t w _ _).mpr ⟨(i_edge t w).mp he, rfl⟩⟩
  · rintro ⟨t, w⟩ he
    exact ⟨hd m t w, (head_iff hm t w _ _).mpr ⟨(i_edge t w).mp he, rfl⟩⟩
  · exact ⟨(.sigma, fun _ => m), (src_iff' hm _ _).mpr ⟨rfl, rfl⟩⟩
  · exact ⟨(.tau, fun _ => m), (snk_iff' hm _ _).mpr ⟨rfl, rfl⟩⟩

end WFImage

end MFProof
