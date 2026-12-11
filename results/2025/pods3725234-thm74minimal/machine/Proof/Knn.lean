import Problem

/-!
# General facts about the `k`-NN classifier

With `k = 2c + 1`, disjoint `S⁺` and `S⁻`, and `|S⁻| = c + 1`:

* if every negative example is strictly closer to `z` than every positive one, then
  `f(z) = 0` (`not_classifiesPositive_of_lt`);
* if some negative example `a` is at least as far from `z` as `c + 1` positive examples, then
  `f(z) = 1` (`classifiesPositive_of_le`).
-/

namespace Proof

open Problem

/-- A set of `m` smallest elements. -/
theorem exists_smallest {α : Type} [DecidableEq α] (S : Finset α) (d : α → ℕ) :
    ∀ m ≤ S.card, ∃ T ⊆ S, T.card = m ∧ ∀ y ∈ T, ∀ w ∈ S \ T, d y ≤ d w := by
  intro m
  induction m with
  | zero => intro _; exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨T, hTS, hTc, hT⟩ := ih (by omega)
    have hne : (S \ T).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hTS]; omega
    obtain ⟨w0, hw0, hmin⟩ := Finset.exists_min_image (S \ T) d hne
    have hw0T : w0 ∉ T := (Finset.mem_sdiff.1 hw0).2
    refine ⟨insert w0 T, Finset.insert_subset (Finset.mem_sdiff.1 hw0).1 hTS, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hw0T, hTc]
    · intro y hy w hw
      have hw' : w ∈ S \ T := by
        simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hw ⊢
        exact ⟨hw.1, hw.2.2⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hmin w hw'
      · exact hT y hy w hw'

theorem card_split {pos neg T : Finset (List Bool)} (hdisj : Disjoint pos neg)
    (hT : T ⊆ pos ∪ neg) : T.card = (T ∩ pos).card + (T ∩ neg).card := by
  rw [← Finset.card_union_of_disjoint
    (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj),
    ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hT]

/-- `f(z) = 0` when every negative example is strictly closer than every positive one. -/
theorem not_classifiesPositive_of_lt {c : ℕ} {pos neg : Finset (List Bool)} (z : List Bool)
    (hdisj : Disjoint pos neg) (hneg : c + 1 ≤ neg.card)
    (h : ∀ a ∈ neg, ∀ p ∈ pos, hamming z a < hamming z p) :
    ¬ classifiesPositive (2 * c + 1) pos neg z := by
  rintro ⟨T, hT, hcard, hmaj, hval⟩
  have hsplit := card_split hdisj hT
  have hnotsub : ¬ neg ⊆ T := by
    intro hsub
    have : T ∩ neg = neg := Finset.inter_eq_right.mpr hsub
    rw [this] at hsplit
    omega
  obtain ⟨a, ha, haT⟩ := Finset.not_subset.1 hnotsub
  obtain ⟨p, hp⟩ : (T ∩ pos).Nonempty := by
    rw [← Finset.card_pos]; omega
  have hpT := (Finset.mem_inter.1 hp).1
  have hpp := (Finset.mem_inter.1 hp).2
  have := hval p hpT a (Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ ha, haT⟩)
  have := h a ha p hpp
  omega

/-- `f(z) = 1` when some negative example is at least as far as `c + 1` positive ones. -/
theorem classifiesPositive_of_le {c : ℕ} {pos neg : Finset (List Bool)} (z : List Bool)
    (hdisj : Disjoint pos neg) (hneg : neg.card ≤ c + 1) (hS : 2 * c + 1 ≤ (pos ∪ neg).card)
    {a : List Bool} (ha : a ∈ neg) {Q : Finset (List Bool)} (hQ : Q ⊆ pos)
    (hQc : c + 1 ≤ Q.card) (hQa : ∀ q ∈ Q, hamming z q ≤ hamming z a) :
    classifiesPositive (2 * c + 1) pos neg z := by
  classical
  set S := pos ∪ neg with hSdef
  set d : List Bool → ℕ := fun y => hamming z y with hd
  let valid : Finset (Finset (List Bool)) := S.powerset.filter
    (fun T => T.card = 2 * c + 1 ∧ ∀ y ∈ T, ∀ w ∈ S \ T, d y ≤ d w)
  have hvalid : valid.Nonempty := by
    obtain ⟨T, hTS, hTc, hT⟩ := exists_smallest S d (2 * c + 1) hS
    exact ⟨T, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hTS, hTc, hT⟩⟩
  obtain ⟨T, hTv, hTmax⟩ := Finset.exists_max_image valid (fun T => (T ∩ pos).card) hvalid
  obtain ⟨hTS', hTc, hT⟩ := Finset.mem_filter.1 hTv
  have hTS := Finset.mem_powerset.1 hTS'
  have hsplit := card_split hdisj hTS
  have hmaj : c + 1 ≤ (T ∩ pos).card := by
    by_contra hlt
    rw [not_le] at hlt
    have hnegT : neg ⊆ T := by
      have h1 : T ∩ neg ⊆ neg := Finset.inter_subset_right
      have h2 := Finset.eq_of_subset_of_card_le h1 (by omega)
      rw [← h2]; exact Finset.inter_subset_left
    have haT := hnegT ha
    have hQT : ¬ Q ⊆ T := by
      intro hsub
      have : Q ⊆ T ∩ pos := Finset.subset_inter hsub hQ
      have := Finset.card_le_card this
      omega
    obtain ⟨q, hq, hqT⟩ := Finset.not_subset.1 hQT
    have hqpos := hQ hq
    have hapos : a ∉ pos := Finset.disjoint_right.1 hdisj ha
    have hqa : d q ≤ d a := hQa q hq
    let T' := insert q (T.erase a)
    have hqT' : q ∉ T.erase a := fun h => hqT (Finset.mem_of_mem_erase h)
    have hT'S : T' ⊆ S :=
      Finset.insert_subset (Finset.mem_union_left _ hqpos)
        ((Finset.erase_subset _ _).trans hTS)
    have hT'c : T'.card = 2 * c + 1 := by
      rw [Finset.card_insert_of_notMem hqT', Finset.card_erase_of_mem haT, hTc]; omega
    have hT'v : T' ∈ valid := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hT'S, hT'c, ?_⟩
      intro y hy w hw
      obtain ⟨hwS, hwT'⟩ := Finset.mem_sdiff.1 hw
      have hwq : w ≠ q := fun h => hwT' (h ▸ Finset.mem_insert_self _ _)
      have hwT : w = a ∨ w ∉ T := by
        by_cases hwa : w = a
        · exact Or.inl hwa
        · right; intro hwT; exact hwT' (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hwa, hwT⟩))
      have hqS : q ∈ S \ T := Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hqpos, hqT⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · rcases hwT with rfl | hwT
        · exact hqa
        · exact hqa.trans (hT a haT w (Finset.mem_sdiff.2 ⟨hwS, hwT⟩))
      · have hyT := Finset.mem_of_mem_erase hy
        rcases hwT with rfl | hwT
        · exact (hT y hyT q hqS).trans hqa
        · exact hT y hyT w (Finset.mem_sdiff.2 ⟨hwS, hwT⟩)
    have hbig : (T ∩ pos).card + 1 ≤ (T' ∩ pos).card := by
      have hsub : insert q (T ∩ pos) ⊆ T' ∩ pos := by
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact Finset.mem_inter.2 ⟨Finset.mem_insert_self _ _, hqpos⟩
        · obtain ⟨hyT, hyp⟩ := Finset.mem_inter.1 hy
          have hya : y ≠ a := fun h => hapos (h ▸ hyp)
          exact Finset.mem_inter.2 ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hya, hyT⟩), hyp⟩
      have := Finset.card_le_card hsub
      rwa [Finset.card_insert_of_notMem (fun h => hqT (Finset.mem_inter.1 h).1)] at this
    have := hTmax T' hT'v
    omega
  exact ⟨T, hTS, hTc, by omega, hT⟩

end Proof
