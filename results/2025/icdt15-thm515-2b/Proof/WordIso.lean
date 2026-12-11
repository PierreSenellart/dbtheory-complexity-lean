import Spec

/-!
# Word structures given by a sorted enumeration

A structure over `Spec.Lang` whose order is read off a map into a linear order, and whose
letters are given by a function, is the word structure of the letters of any strictly
increasing enumeration of its elements.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

theorem relMap_lt_iff {M : Type} [Lang.Structure M] (x : Fin 2 → M) :
    RelMap ltRel x ↔ RelMap ltRel ![x 0, x 1] := by
  have : x = ![x 0, x 1] := by
    ext k
    fin_cases k <;> rfl
  rw [← this]

theorem relMap_letter_iff {M : Type} [Lang.Structure M] (c : Sym) (x : Fin 1 → M) :
    RelMap (letterRel c) x ↔ RelMap (letterRel c) ![x 0] := by
  have : x = ![x 0] := by
    ext k
    fin_cases k
    rfl
  rw [← this]

/-- The isomorphism between a structure and the word structure of a sorted enumeration. -/
noncomputable def wordEquivOfList {M : Type} [Lang.Structure M] [DecidableEq M] {β : Type}
    [LinearOrder β] (f : M → β) (hlt : ∀ a b : M, RelMap ltRel ![a, b] ↔ f a < f b)
    (letter : M → Sym) (hlet : ∀ (a : M) (c : Sym), RelMap (letterRel c) ![a] ↔ letter a = c)
    (l : List M) (hs : l.Pairwise fun a b => f a < f b) (hc : ∀ a, a ∈ l) :
    M ≃[Lang] Fin (wordPres (l.map letter)).card := by
  have hirr : Std.Irrefl fun a b : M => f a < f b := ⟨fun a => lt_irrefl (f a)⟩
  have hnd : l.Nodup := hs.nodup
  let e0 : Fin l.length ≃ M := List.Nodup.getEquivOfForallMemList l hnd hc
  have hcard : (wordPres (l.map letter)).card = l.length := by
    simp [wordPres]
  let e1 : Fin (wordPres (l.map letter)).card ≃ M := (finCongr hcard).trans e0
  have he1 : ∀ i, e1.toFun i = l.get (Fin.cast hcard i) := fun i => rfl
  have hord : ∀ i j : Fin l.length, f (l.get i) < f (l.get j) ↔ i < j := by
    intro i j
    constructor
    · intro h
      by_contra hji
      rcases (not_lt.mp hji).lt_or_eq with h' | h'
      · exact lt_asymm h (List.pairwise_iff_get.mp hs _ _ h')
      · subst h'
        exact lt_irrefl _ h
    · intro h
      exact List.pairwise_iff_get.mp hs _ _ h
  refine Language.Equiv.symm
    { toEquiv := e1
      map_fun' := fun {_} f => isEmptyElim f
      map_rel' := ?_ }
  intro n R x
  cases R with
  | lt =>
    rw [relMap_lt_iff, relMap_lt_iff (M := Fin _)]
    simp only [Function.comp_apply]
    rw [hlt, he1, he1, hord, wordPres_lt]
    exact Fin.cast_lt_cast hcard
  | letter c =>
    rw [relMap_letter_iff, relMap_letter_iff (M := Fin _)]
    simp only [Function.comp_apply]
    rw [hlet, wordPres_letter, he1]
    change _ ↔ (List.map letter l)[(x 0 : ℕ)]'(by simpa [wordPres] using (x 0).isLt) = c
    simp [List.get_eq_getElem]

end Spec
