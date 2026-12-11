import Spec

/-!
# Ranks along sorted lists

On an arbitrary `Spec.L`-structure, if the positions of a string element are the
elements of a list sorted by `PosLt` (an asymmetric relation), the rank of the
`i`-th element of the list is `i`; hence the string element spells the word read
along the list. The same for the digits of a position.
-/

namespace AMProof

open FirstOrder Language Structure Spec Problem

variable {M : Type} [Spec.L.Structure M]

/-- The elements of a set that come before the `i`-th element of a list sorted by
an asymmetric relation, when the set is that of the list. -/
theorem ncard_before {α : Type*} (R : α → α → Prop) (hasym : ∀ a b, R a b → ¬ R b a)
    (P : α → Prop) {ps : List α} (hpw : ps.Pairwise R) (hmem : ∀ q, P q ↔ q ∈ ps)
    (i : ℕ) (hi : i < ps.length) : {q | P q ∧ R q ps[i]}.ncard = i := by
  classical
  have hirr : ∀ a, ¬ R a a := fun a h => hasym a a h h
  have hnd : ps.Nodup := by
    haveI : Std.Irrefl R := ⟨hirr⟩
    exact hpw.nodup
  have hset : {q | P q ∧ R q ps[i]} = ((ps.take i).toFinset : Set α) := by
    ext q
    simp only [Set.mem_setOf_eq, Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨hq, hR⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hmem q).mp hq)
      rcases lt_trichotomy j i with hji | rfl | hji
      · exact List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩
      · exact absurd hR (hirr _)
      · exact absurd hR (hasym _ _ (List.pairwise_iff_getElem.mp hpw i j hi hj hji))
    · intro hq
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hq
      refine ⟨(hmem _).mpr (List.getElem_mem _), ?_⟩
      exact List.pairwise_iff_getElem.mp hpw j i _ hi (by omega)
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _)),
    List.length_take]
  omega

/-- A position encodes the number whose binary digits are read along a sorted list
of its digits. -/
theorem encodes_of_list {p : M} {ds : List M} {v : ℕ} (hpw : ds.Pairwise DigitLt)
    (hasym : ∀ b c : M, DigitLt b c → ¬ DigitLt c b) (hmem : ∀ b, DigitOf p b ↔ b ∈ ds)
    (hlen : ds.length = v.size) (hone : ∀ j (hj : j < ds.length), IsOne ds[j] ↔ v.testBit j = true) :
    Encodes p v := by
  have hrank : ∀ j (hj : j < ds.length), digitRank p ds[j] = j := fun j hj =>
    ncard_before DigitLt hasym (DigitOf p) hpw hmem j hj
  refine ⟨fun j hj => ⟨ds[j]'(by omega), (hmem _).mpr (List.getElem_mem _), hrank j (by omega)⟩,
    fun b hb => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hmem b).mp hb)
  rw [hrank j hj]
  exact ⟨by omega, hone j hj⟩

/-- A string element spells the word read along a sorted list of its positions. -/
theorem spells_of_list {s : M} {ps : List M} {w : Str} (hpw : ps.Pairwise PosLt)
    (hasym : ∀ p q : M, PosLt p q → ¬ PosLt q p) (hmem : ∀ q, PosOf s q ↔ q ∈ ps)
    (hlen : ps.length = w.length) (henc : ∀ i (hi : i < ps.length), Encodes ps[i] (w[i]'(by omega))) :
    Spells s w := by
  have hrank : ∀ i (hi : i < ps.length), posRank s ps[i] = i := fun i hi =>
    ncard_before PosLt hasym (PosOf s) hpw hmem i hi
  refine ⟨fun i hi => ⟨ps[i]'(by omega), (hmem _).mpr (List.getElem_mem _), hrank i (by omega)⟩,
    fun q hq => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hmem q).mp hq)
  rw [hrank i hi, List.getD_eq_getElem _ _ (by omega)]
  exact ⟨by omega, henc i hi⟩

/-- The all-ones number `2 ^ n - 1` has `n` binary digits. -/
theorem size_two_pow_sub_one (n : ℕ) : (2 ^ n - 1).size = n := by
  apply le_antisymm
  · exact Nat.size_le.mpr (by have := Nat.one_le_two_pow (n := n); omega)
  · rcases n with _ | n
    · exact Nat.zero_le _
    · exact Nat.lt_size.mpr (by
        have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
        have := Nat.one_le_two_pow (n := n)
        omega)

end AMProof
