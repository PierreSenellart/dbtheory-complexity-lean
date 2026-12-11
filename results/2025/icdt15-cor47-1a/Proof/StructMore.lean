import Proof.Struct

/-!
# More on reading a well-formed structure: first-order handles on values and lists
-/

set_option linter.unusedSectionVars false

namespace Proof

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

variable {M : Type} [L.Structure M] [Fintype M]

open Classical

theorem valOf_eq_iff (hw : WF M) (o o' : M) :
    valOf o = valOf o' ↔ ∀ p, Pt p → (Bit o p ↔ Bit o' p) := by
  constructor
  · intro h p hp
    have key : ∀ (x y : M), valOf x = valOf y → Bit x p → Bit y p := by
      intro x y hxy hb
      have h1 : (valOf x).testBit (rank p) = true := (hasVal_valOf x (rank p)).mpr ⟨p, hp, rfl, hb⟩
      rw [hxy] at h1
      obtain ⟨p', hp', hr, hb'⟩ := (hasVal_valOf y (rank p)).mp h1
      rwa [rank_inj hw hp' hp hr] at hb'
    exact ⟨key o o' h, key o' o h.symm⟩
  · intro h
    unfold valOf
    congr 2
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hp, hb⟩ => ⟨hp, (h p hp).mp hb⟩, fun ⟨hp, hb⟩ => ⟨hp, (h p hp).mpr hb⟩⟩

theorem getElem?_listOf (hw : WF M) {r : L.Relations 2} (hr : ListWF M r) (a : M) (i v : ℕ) :
    (listOf r a)[i]? = some v ↔ ∃ o, RelMap r ![o, a] ∧ AtPos o i ∧ valOf o = v := by
  rw [listIs_listOf hw hr a i v]
  simp only [hasVal_iff, eq_comm]

theorem mem_listOf (hw : WF M) {r : L.Relations 2} (hr : ListWF M r) (a : M) (v : ℕ) :
    v ∈ listOf r a ↔ ∃ o, RelMap r ![o, a] ∧ valOf o = v := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨o, ho, -, hv⟩ := (getElem?_listOf hw hr a i v).mp hi
    exact ⟨o, ho, hv⟩
  · rintro ⟨o, ho, hv⟩
    obtain ⟨p, hp, hidx, -⟩ := hr.1 o a ho
    exact ⟨rank p, (getElem?_listOf hw hr a _ v).mpr ⟨o, ho, ⟨p, hp, hidx, rfl⟩, hv⟩⟩

theorem length_listOf (r : L.Relations 2) (a : M) : (listOf r a).length = lenOf r a := by
  simp [listOf]

/-- A position is occupied in the `r`-list of `a`. -/
def Occ (r : L.Relations 2) (a p : M) : Prop := ∃ o, RelMap r ![o, a] ∧ Idx o p

theorem occ_of_le (hw : WF M) {r : L.Relations 2} (hr : ListWF M r) {a a' : M}
    (h : lenOf r a ≤ lenOf r a') {p : M} (hp : Pt p) (ho : Occ r a p) : Occ r a' p := by
  obtain ⟨o, ho, hi⟩ := ho
  have hlt := lt_lenOf ho ⟨p, hp, hi, rfl⟩
  obtain ⟨o', ho', p', hp', hi', hr'⟩ := exists_atPos hw hr (lt_of_lt_of_le hlt h)
  rw [rank_inj hw hp' hp hr'] at hi'
  exact ⟨o', ho', hi'⟩

theorem length_listOf_eq_iff (hw : WF M) {r : L.Relations 2} (hr : ListWF M r) (a a' : M) :
    (listOf r a).length = (listOf r a').length ↔ ∀ p, Pt p → (Occ r a p ↔ Occ r a' p) := by
  rw [length_listOf, length_listOf]
  constructor
  · intro h p hp
    exact ⟨occ_of_le hw hr h.le hp, occ_of_le hw hr h.ge hp⟩
  · intro h
    have key : ∀ (x y : M), (∀ p, Pt p → Occ r y p → Occ r x p) → lenOf r y ≤ lenOf r x := by
      intro x y hxy
      by_contra hc
      push_neg at hc
      obtain ⟨o, ho, p, hp, hi, hrk⟩ := exists_atPos hw hr hc
      obtain ⟨o', ho', hi'⟩ := hxy p hp ⟨o, ho, hi⟩
      have := lt_lenOf ho' ⟨p, hp, hi', rfl⟩
      omega
    exact le_antisymm (key a' a fun p hp => (h p hp).mp) (key a a' fun p hp => (h p hp).mpr)

end Proof
