import Proof.Effect

/-! The value of the effect when some `Y` row is zeroed. -/

namespace Thm16

open Problem

section

variable (A : List (List Bool))

/-- The number of zeroed test rows before row `i`. -/
def fb (w : Fin (WW A.length) → Bool) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin (query A).length =>
    isTest A.length j ∧ IsZ (Gw A w j) ∧ (j : ℕ) < i).card

theorem fb_le (w : Fin (WW A.length) → Bool) (i : ℕ) : fb A w i ≤ MM A.length := by
  rw [← card_test_fin A]
  apply Finset.card_le_card
  intro j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact fun h => h.1

theorem rankw_Z (r : Param) (hr : Asc r) (w : Fin (WW A.length) → Bool)
    (i : Fin (query A).length) (h : IsZ (Gw A w i)) :
    rank r (Rw A w) i = ntf A.length i + fb A w i + 1 := by
  rw [rank_of_Z (tier A r hr w) h]
  congr 1
  have hsplit : (Finset.univ.filter fun j : Fin (query A).length => IsZ (Gw A w j) ∧ j < i) =
      (Finset.univ.filter fun j : Fin (query A).length => ¬isTest A.length j ∧ (j : ℕ) < i) ∪
      (Finset.univ.filter fun j : Fin (query A).length =>
        isTest A.length j ∧ IsZ (Gw A w j) ∧ (j : ℕ) < i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fin.lt_def]
    by_cases hj : isTest A.length j
    · simp [hj]
    · simp [hj, isZ_Gw_of_nontest A w hj]
  rw [hsplit, Finset.card_union_of_disjoint]
  · rw [card_fin_filter_lt (fun j => ¬isTest A.length j) (i : ℕ) i.2.le, card_nontest]; rfl
  · rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h1.1 h2.1

theorem rankw_nZ (r : Param) (hr : Asc r) (w : Fin (WW A.length) → Bool)
    (i : Fin (query A).length) (h : ¬IsZ (Gw A w i)) :
    2 * MM A.length + 2 ≤ rank r (Rw A w) i ∧ rank r (Rw A w) i ≤ (query A).length := by
  have hb := rank_bounds_of_not_Z (tier A r hr w) h
  have : 2 * MM A.length + 1 ≤ (Finset.univ.filter fun j : Fin (query A).length =>
      IsZ (Gw A w j)).card := by
    rw [← card_nontest_fin A]
    apply Finset.card_le_card
    intro j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact isZ_Gw_of_nontest A w
  omega

theorem key_C (r : Param) {a : ℕ} (ha : a < 2 * A.length) :
    key A r (2 * a) = (if r = .maxAsc then 0 else pp A.length) + a := by
  unfold key
  split_ifs
  · rw [ntf_C _ _ ha.le]; omega
  · rw [keySL_C A ha]

theorem key_Y (r : Param) {t : ℕ} (ht : t < pp A.length) :
    key A r (4 * A.length + 1 + 2 * t) = (if r = .maxAsc then 2 * A.length else 0) + t := by
  unfold key
  split_ifs
  · rw [ntf_Y _ _ ht.le]; omega
  · rw [keySL_Y A]; omega

/-- The value of the effect when some `Y` row is zeroed. -/
theorem effect_value (r : Param) (hr : r = .maxAsc ∨ r = .sum ∨ r = .lex)
    (w : Fin (WW A.length) → Bool)
    (hY : ∃ t < pp A.length, IsZ (Gw A w (4 * A.length + 1 + 2 * t))) :
    effect r (query A) w =
      if ∃ a < 2 * A.length, IsZ (Gw A w (2 * a)) then K1 r A.length else K2 r A.length := by
  classical
  have hAsc : Asc r := by rcases hr with rfl | rfl | rfl <;> simp [Asc]
  have hN := len_eq A
  have hM : MM A.length = 2 * A.length + pp A.length := rfl
  have hK1 : K1 r A.length = 2 * MM A.length + 1 + (if r = .maxAsc then 0 else pp A.length) := by
    unfold K1; rcases hr with rfl | rfl | rfl <;> simp [isMax]
  have hK2 : K2 r A.length = 2 * MM A.length - (if r = .maxAsc then 0 else 2 * A.length) := by
    unfold K2; rcases hr with rfl | rfl | rfl <;> simp [isMax]
  rw [effect_query]
  -- the displacement of each row
  have hd : ∀ i : Fin (query A).length,
      (¬isTest A.length i → Int.natAbs ((rank r (Rw A w) i : ℤ) - rank r (Rw A fun _ => true) i)
          = fb A w i) ∧
      (isTest A.length i → ¬IsZ (Gw A w i) →
        Int.natAbs ((rank r (Rw A w) i : ℤ) - rank r (Rw A fun _ => true) i) + 1 ≤
          MM A.length) ∧
      (∀ a < 2 * A.length, (i : ℕ) = 2 * a → IsZ (Gw A w i) →
        Int.natAbs ((rank r (Rw A w) i : ℤ) - rank r (Rw A fun _ => true) i) + fb A w i =
          K1 r A.length) ∧
      (∀ t < pp A.length, (i : ℕ) = 4 * A.length + 1 + 2 * t → IsZ (Gw A w i) →
        Int.natAbs ((rank r (Rw A w) i : ℤ) - rank r (Rw A fun _ => true) i) + fb A w i =
          K2 r A.length) := by
    intro i
    have hfb := fb_le A w i
    refine ⟨fun h => ?_, fun h hz => ?_, fun a ha hi hz => ?_, fun t ht hi hz => ?_⟩
    · rw [rank0_nontest A r hAsc i h, rankw_Z A r hAsc w i (isZ_Gw_of_nontest A w h)]
      omega
    · rw [rank0_test A r hr i h]
      have h1 := rankw_nZ A r hAsc w i hz
      have h2 := rank_le r (Rw A fun _ => true) i
      rw [rank0_test A r hr i h] at h2
      omega
    · have ht : isTest A.length i := hi ▸ isTest_C A ha
      rw [rank0_test A r hr i ht, rankw_Z A r hAsc w i hz, hi, key_C A r ha, ntf_C _ _ ha.le,
        hK1]
      rw [hi] at hfb
      split_ifs <;> omega
    · have ht' : isTest A.length i := hi ▸ isTest_Y A ht
      rw [rank0_test A r hr i ht', rankw_Z A r hAsc w i hz, hi, key_Y A r ht, ntf_Y _ _ ht.le,
        hK2]
      rw [hi] at hfb
      split_ifs <;> omega
  have hK2M : MM A.length ≤ K2 r A.length := by rw [hK2, hM]; split_ifs <;> omega
  have hK21 : K2 r A.length ≤ K1 r A.length := by rw [hK1, hK2]; split_ifs <;> omega
  split_ifs with hC
  · -- some clause row is zeroed
    let P : ℕ → Prop := fun a => a < 2 * A.length ∧ IsZ (Gw A w (2 * a))
    have hP : ∃ a, P a := hC
    obtain ⟨ha, hz⟩ := Nat.find_spec hP
    set a := Nat.find hP
    apply maxDisplacement_eq
    · intro i
      obtain ⟨d1, d2, d3, d4⟩ := hd i
      by_cases hi : isTest A.length i
      · by_cases hz' : IsZ (Gw A w i)
        · rcases test_cases A hi with ⟨b, hb, hbi⟩ | ⟨t, ht, hti⟩
          · have := d3 b hb hbi hz'; omega
          · have := d4 t ht hti hz'; omega
        · have := d2 hi hz'; omega
      · have := d1 hi; have := fb_le A w i; omega
    · refine ⟨⟨2 * a, by rw [hN]; omega⟩, ?_⟩
      have hfb0 : fb A w (2 * a) = 0 := by
        unfold fb
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro j - ⟨hj, hzj, hlt⟩
        rcases test_cases A hj with ⟨b, hb, hbj⟩ | ⟨t, ht, htj⟩
        · exact Nat.find_min hP (show b < a by omega) ⟨hb, hbj ▸ hzj⟩
        · omega
      have := (hd ⟨2 * a, by rw [hN]; omega⟩).2.2.1 a ha rfl hz
      simp only at this
      rw [hfb0] at this; omega
  · -- no clause row is zeroed, some `Y` row is
    push Not at hC
    have hP := hY
    obtain ⟨ht, hz⟩ := Nat.find_spec hP
    set t := Nat.find hP
    apply maxDisplacement_eq
    · intro i
      obtain ⟨d1, d2, d3, d4⟩ := hd i
      by_cases hi : isTest A.length i
      · by_cases hz' : IsZ (Gw A w i)
        · rcases test_cases A hi with ⟨b, hb, hbi⟩ | ⟨s, hs, hsi⟩
          · exact absurd (hbi ▸ hz') (hC b hb)
          · have := d4 s hs hsi hz'; omega
        · have := d2 hi hz'; omega
      · have := d1 hi; have := fb_le A w i; omega
    · refine ⟨⟨4 * A.length + 1 + 2 * t, by rw [hN]; omega⟩, ?_⟩
      have hfb0 : fb A w (4 * A.length + 1 + 2 * t) = 0 := by
        unfold fb
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro j - ⟨hj, hzj, hlt⟩
        rcases test_cases A hj with ⟨b, hb, hbj⟩ | ⟨s, hs, hsj⟩
        · exact hC b hb (hbj ▸ hzj)
        · exact Nat.find_min hP (show s < t by omega) ⟨hs, hsj ▸ hzj⟩
      have := (hd ⟨4 * A.length + 1 + 2 * t, by rw [hN]; omega⟩).2.2.2 t ht rfl hz
      simp only at this
      rw [hfb0] at this; omega

end

end Thm16
