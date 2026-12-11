import Spec

/-!
# Reading a structure along a sorted list

If a list enumerates a structure of the token vocabulary in increasing `lt` order,
the problem `Spec.problem` reads the token string off that list.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec
open scoped Classical

variable {B : Type} [Spec.ucrpqTok.Structure B]

/-- The value of a number token, read along a list. -/
noncomputable def valSem (lst : List B) (b : B) : ℕ :=
  bitsVal ((lst.filter fun p => decide (UTPos p)).map fun p => decide (UTBit b p))

/-- The token of an element, read along a list. -/
noncomputable def tokSem (lst : List B) (b : B) : Option Tok :=
  if UTPos b then none else some <|
    if UTNum b then Tok.num (valSem lst b)
    else if UTItem b then Tok.item
    else if UTClose b then Tok.close
    else if UTStop b then Tok.stop
    else Tok.junk

theorem comp_vec1 {C : Type} (f : C → B) (a : C) : f ∘ ![a] = ![f a] := by
  funext j; fin_cases j; rfl

theorem comp_vec2' {C : Type} (f : C → B) (a b : C) : f ∘ ![a, b] = ![f a, f b] := by
  funext j; fin_cases j <;> rfl

/-- **Reading along a sorted list.** -/
theorem holds_iff_list (q : Problem.Param) (lst : List B)
    (hpw : lst.Pairwise fun a b => UTLt a b) (hall : ∀ b, b ∈ lst)
    (hirr : ∀ b : B, ¬ UTLt b b) (htrans : ∀ a b c : B, UTLt a b → UTLt b c → UTLt a c) :
    Holds q B ↔ ∃ i, parse (lst.filterMap (tokSem lst)) = some i ∧ Problem.IsYes q i := by
  have hnd : lst.Nodup := hpw.imp fun {a b} h he => by subst he; exact hirr a h
  let n := lst.length
  let f : Fin n → B := fun k => lst[k]
  have hinj : Function.Injective f := fun a b h => Fin.ext (hnd.getElem_inj_iff.1 h)
  have hsurj : Function.Surjective f := fun b => by
    obtain ⟨k, hk, he⟩ := List.getElem_of_mem (hall b)
    exact ⟨⟨k, hk⟩, he⟩
  let e : Fin n ≃ B := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have he : ∀ k, e k = lst[k] := fun _ => rfl
  have hord : OrderEnum e := by
    intro a b
    rw [he, he]
    change a < b ↔ UTLt lst[a] lst[b]
    constructor
    · intro hab
      exact List.pairwise_iff_getElem.1 hpw a b a.2 b.2 hab
    · intro hlt
      rcases lt_trichotomy a b with h | rfl | h
      · exact h
      · exact absurd hlt (hirr _)
      · exact absurd (htrans _ _ _ hlt (List.pairwise_iff_getElem.1 hpw b a b.2 a.2 h)) (hirr _)
  rw [holds_iff e hord]
  suffices htok : tokens (tableAlong e) = lst.filterMap (tokSem lst) by rw [readTable, htok]
  have hT : ∀ (k : ℕ) (R : Spec.ucrpqTok.Relations k) (x : Fin k → Fin n),
      tableAlong e k R x = decide (RelMap R (e ∘ x)) := fun _ _ _ => rfl
  have hlst : (List.finRange n).map e = lst :=
    List.ext_getElem (by simp [n]) (fun k h1 h2 => by simp [he])
  have hval : ∀ k, valOf (tableAlong e) k = valSem lst (e k) := by
    intro k
    unfold valOf valSem posList
    congr 1
    rw [← hlst, List.filter_map, List.map_map]
    congr 1
    · funext p
      simp only [Function.comp_apply, hT, UTBit]
      rw [comp_vec2']
      exact decide_eq_decide.mpr Iff.rfl
    · congr 1
      funext p
      simp only [Function.comp_apply, hT, UTPos]
      rw [comp_vec1]
      exact decide_eq_decide.mpr Iff.rfl
  unfold tokens
  rw [← hlst, List.filterMap_map]
  congr 1
  funext k
  simp only [Function.comp_apply, tokOf, tokSem, hT, hval, comp_vec1]
  simp only [UTPos, UTNum, UTItem, UTClose, UTStop, decide_eq_true_eq, hlst]
  by_cases h1 : RelMap utPos ![e k] <;> by_cases h2 : RelMap utNum ![e k] <;>
    by_cases h3 : RelMap utItem ![e k] <;> by_cases h4 : RelMap utClose ![e k] <;>
    by_cases h5 : RelMap utStop ![e k] <;> simp [h1, h2, h3, h4, h5]

end Proof
