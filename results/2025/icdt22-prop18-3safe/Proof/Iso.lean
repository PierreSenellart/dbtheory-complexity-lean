import Proof.WordW2

/-!
# The interpreted structure is isomorphic to the encoding of an instance
-/

namespace Proof

open FirstOrder FirstOrder.Language DescriptiveComplexity
open Spec (Tok)

variable {L : FirstOrder.Language.{0, 0}} (sp : List (Seg L))
variable {A : Type} [L.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem fin2_eq {M : Type} (xs : Fin 2 → M) : xs = ![xs 0, xs 1] := by
  funext i; fin_cases i <;> rfl

theorem fin1_eq {M : Type} (xs : Fin 1 → M) : xs = ![xs 0] := by
  funext i; fin_cases i; rfl

theorem keyLt_getElem_iff (W : List (El sp A)) (hW : W.Pairwise (KeyLt sp)) (i j : ℕ)
    (hi : i < W.length) (hj : j < W.length) : KeyLt sp W[i] W[j] ↔ i < j := by
  constructor
  · intro h
    by_contra hc
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hc) with h' | rfl
    · exact keyLt_asymm sp h (List.pairwise_iff_getElem.mp hW j i hj hi h')
    · exact keyLt_irrefl sp _ h
  · intro h
    exact List.pairwise_iff_getElem.mp hW i j hi hj h

/-- **The isomorphism.** -/
theorem iso_encoding (x : Problem.Instance) (hword : specWord A sp = Spec.toks x)
    (hclose : ∀ (i j : ℕ) (u v : El sp A) (t : Tok), (specW sp (A := A) 0 sp)[i]? = some u →
      (specW sp (A := A) 0 sp)[j]? = some v → (Spec.toks x)[i]? = some t →
      (tgtE sp u = some v ↔ (Spec.isNode t = true ∧ j + 1 = i + Spec.span ((Spec.toks x).drop i)))) :
    Nonempty ((interp sp).MapRel A ≃[Spec.L] Fin (Spec.toks x).length) := by
  set W := specW sp (A := A) 0 sp with hWdef
  have hmap : W.map (fun u => tokOf sp u.1) = Spec.toks x := by
    rw [hWdef, map_tok_specW 0 sp rfl, hword]
  have hlen : W.length = (Spec.toks x).length := by
    rw [← hmap, List.length_map]
  have hpw : W.Pairwise (KeyLt sp) := pairwise_specW 0 sp rfl
  have hnd : W.Nodup := by
    unfold List.Nodup
    exact hpw.imp fun {u v} h huv => by subst huv; exact keyLt_irrefl sp u h
  have hdom : ∀ u ∈ W, ((interp sp).domFormula u.1).Realize u.2 :=
    fun u hu => (realize_DomF u).mpr (domP_specW 0 sp rfl u hu)
  let g : Fin (Spec.toks x).length → (interp sp).MapRel A := fun i =>
    ⟨W[i.val]'(by rw [hlen]; exact i.2), hdom _ (List.getElem_mem _)⟩
  have hg : Function.Bijective g := by
    constructor
    · intro i j hij
      have := congrArg Subtype.val hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp this)
    · intro v
      have hv : v.1 ∈ W := mem_specW_of_domP v.1 ((realize_DomF v.1).mp v.2)
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hv
      exact ⟨⟨i, by rw [← hlen]; exact hi⟩, Subtype.ext he⟩
  let e := Equiv.ofBijective g hg
  have he : ∀ i, (e i).1 = W[i.val]'(by rw [hlen]; exact i.2) := fun i => rfl
  have hrel : ∀ {n : ℕ} (r : Spec.L.Relations n) (xs : Fin n → Fin (Spec.toks x).length),
      Structure.RelMap r (e ∘ xs) ↔ Structure.RelMap r xs := by
    intro n r xs
    rw [RelFOInterpretation.relMap_mapRel]
    cases r with
    | lt =>
      have h1 : Structure.RelMap (L := Spec.L) (Spec.Rel.lt : Spec.L.Relations 2) xs ↔ xs 0 < xs 1 := by
        rw [fin2_eq xs]; exact Spec.enc_lt x _ _
      rw [h1]
      show (LtF sp (e (xs 0)).1.1 (e (xs 1)).1.1).Realize (fun p => (e (xs p.1)).1.2 p.2) ↔ _
      rw [realize_LtF]
      simp only [Prod.mk.eta]
      rw [he, he, keyLt_getElem_iff sp W hpw]
      exact Fin.lt_def.symm
    | lab t =>
      have h1 : Structure.RelMap (L := Spec.L) (Spec.Rel.lab t : Spec.L.Relations 1) xs ↔
          (Spec.toks x)[(xs 0 : ℕ)] = t := by
        rw [fin1_eq xs]; exact Spec.enc_lab x t _
      rw [h1]
      show (LabF sp (e (xs 0)).1.1 t).Realize (fun p => (e (xs p.1)).1.2 p.2) ↔ _
      rw [realize_LabF, he]
      have := congrArg (fun l => l[(xs 0 : ℕ)]?) hmap
      simp only [List.getElem?_map] at this
      rw [List.getElem?_eq_getElem (by rw [hlen]; exact (xs 0).2),
        List.getElem?_eq_getElem (xs 0).2] at this
      simp only [Option.map_some, Option.some.injEq] at this
      rw [this]
    | close =>
      have h1 : Structure.RelMap (L := Spec.L) (Spec.Rel.close : Spec.L.Relations 2) xs ↔
          Spec.isNode (Spec.toks x)[(xs 0 : ℕ)] = true ∧
            (xs 1 : ℕ) + 1 = xs 0 + Spec.span ((Spec.toks x).drop (xs 0)) := by
        rw [fin2_eq xs]; exact Spec.enc_close x _ _
      rw [h1]
      show (CloseF sp (e (xs 0)).1.1 (e (xs 1)).1.1).Realize (fun p => (e (xs p.1)).1.2 p.2) ↔ _
      rw [realize_CloseF]
      simp only [Prod.mk.eta]
      rw [he, he]
      exact hclose _ _ _ _ _ (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
        (List.getElem?_eq_getElem _)
  let ψ : Fin (Spec.toks x).length ≃[Spec.L] (interp sp).MapRel A :=
    { toEquiv := e
      map_fun' := fun f => isEmptyElim f
      map_rel' := fun r xs => hrel r xs }
  exact ⟨ψ.symm⟩

end Proof
