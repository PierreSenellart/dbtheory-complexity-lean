import Proof.CaseIIQ
import Proof.Inversion

/-!
# Case II with `Avg`
-/

open Finset

namespace Problem

/-- The element values of the average construction: vertex `w < 2n` is `w`, the star element is
`-1`. -/
def elA (n : ℕ) (w _l : ℕ) : ℤ := if w < 2 * n then (w : ℤ) else -1

/-- The instance of the average construction, with `d` blocking sets and `p` padding elements. -/
def instIIA {Q : CQ} (D : IIData Q) (A : List (List Bool)) (d p : ℕ) : Instance :=
  instII D (memb A.length (edges A) 1 d p (elA A.length) (fun j => ((2 * A.length + j : ℕ) : ℤ)))
    (setsP A.length (edges A) d) {0} 1

theorem valid_instIIA (pa : Param) (D : IIData pa.case.val.1) (A : List (List Bool))
    (d p : ℕ) : Valid pa (instIIA D A d p) := by
  apply valid_instII
  · rw [disjoint_singleton_right]
    unfold setsP
    rw [mem_insert, mem_union, mem_image, mem_image]
    rintro (h | ⟨e, -, he⟩ | ⟨t, -, ht⟩)
    · omega
    · have := ev_ge A.length e; omega
    · have := bv_lt t; omega
  · exact mem_insert_self _ _

theorem bagII_A (n : ℕ) (E : Finset (ℕ × ℕ)) (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (d p : ℕ)
    (W : Finset ℤ) :
    bagII (memb n E 1 d p (elA n) (fun j => ((2 * n + j : ℕ) : ℤ))) (W ∪ {0}) =
      bag01 (((blocks n E d W).filter (· < 2 * n)).card + p)
        (if 2 * n ∈ blocks n E d W then 1 else 0) := by
  have hB := blocks_subset (d := d) hE W
  unfold bagII
  rw [covered_memb]
  have himg : (blocks n E d W ×ˢ range 1).image (fun wl => elA n wl.1 wl.2) =
      (blocks n E d W).image (fun w => elA n w 0) := by
    ext u; simp
  rw [himg]
  congr 1
  · rw [filter_union, filter_true_of_mem (s := (range p).image _) (by
      intro u hu
      simp only [mem_image] at hu
      obtain ⟨j, _, rfl⟩ := hu
      omega)]
    rw [card_union_of_disjoint, card_image_of_injective _ (fun a b h => by simpa using h),
      card_range]
    · congr 1
      rw [show ((blocks n E d W).image fun w => elA n w 0).filter (fun u => 0 ≤ u) =
          ((blocks n E d W).filter (· < 2 * n)).image (fun w : ℕ => (w : ℤ)) by
        ext u
        simp only [mem_filter, mem_image, elA]
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, hu⟩
          split_ifs at hu with h
          · exact ⟨w, ⟨hw, h⟩, by rw [if_pos h]⟩
          · omega
        · rintro ⟨w, ⟨hw, h⟩, rfl⟩
          exact ⟨⟨w, hw, by rw [if_pos h]⟩, by omega⟩]
      rw [card_image_of_injective _ (fun a b h => by simpa using h)]
    · rw [disjoint_left]
      intro u hu hu'
      simp only [mem_filter, mem_image, elA] at hu hu'
      obtain ⟨⟨w, _, rfl⟩, _⟩ := hu
      obtain ⟨j, _, hj⟩ := hu'
      split_ifs at hj with h <;> omega
  · have hpad : ((range p).image fun j => ((2 * n + j : ℕ) : ℤ)).filter (fun u => u < 0) = ∅ := by
      rw [filter_eq_empty_iff]
      intro u hu
      simp only [mem_image] at hu
      obtain ⟨j, _, rfl⟩ := hu
      omega
    rw [filter_union, hpad, union_empty]
    split_ifs with h
    · rw [card_eq_one]
      refine ⟨-1, ?_⟩
      ext u
      simp only [mem_filter, mem_image, mem_singleton, elA]
      constructor
      · rintro ⟨⟨w, _, rfl⟩, hu⟩
        split_ifs at hu ⊢ <;> omega
      · rintro rfl
        exact ⟨⟨2 * n, h, by rw [if_neg (by omega)]⟩, by omega⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro u hu
      simp only [mem_image, elA] at hu
      obtain ⟨w, hw, rfl⟩ := hu
      have := mem_range.1 (hB hw)
      split_ifs with h'
      · omega
      · exact absurd (show w = 2 * n by omega ▸ hw) h


/-- The coefficient of `1 / (c + 1 + p)` in the Shapley value of the average construction. -/
noncomputable def gA (A : List (List Bool)) (d c : ℕ) : ℚ :=
  ∑ k ∈ range ((edges A).card + 1), shapCoeff k ((edges A).card + d + 1) *
    (((edges A).powersetCard k).filter fun S => (vset A.length S).card = c).card

theorem avg_marg (n p : ℕ) {V : Finset ℕ} (hV : V ⊆ range (2 * n)) :
    Agg.avg.eval (bag01 (((insert (2 * n) V).filter (· < 2 * n)).card + p)
        (if 2 * n ∈ insert (2 * n) V then 1 else 0)) -
      Agg.avg.eval (bag01 ((V.filter (· < 2 * n)).card + p) (if 2 * n ∈ V then 1 else 0)) =
    1 / ((V.card : ℚ) + 1 + p) := by
  have hnot : 2 * n ∉ V := fun h => by have := hV h; simp at this
  have hf : V.filter (· < 2 * n) = V := filter_true_of_mem (fun w hw => by
    have := hV hw; simpa using this)
  have hf' : (insert (2 * n) V).filter (· < 2 * n) = V := by
    rw [filter_insert, if_neg (by omega), hf]
  rw [hf, hf', if_pos (mem_insert_self _ _), if_neg hnot, avg_bag01, avg_bag01]
  rw [if_neg (by omega)]
  split_ifs <;> push_cast <;> field_simp <;> ring

theorem shapley_instIIA (pa : Param) (D : IIData pa.case.val.1) (hτ : pa.tau = tauII D)
    (hα : pa.case.val.2 = Agg.avg) (A : List (List Bool)) (d p : ℕ) :
    shapley pa (instIIA D A d p) =
      ∑ c ∈ range (2 * A.length + 1), gA A d c / ((c : ℚ) + 1 + p) := by
  unfold instIIA
  rw [shapley_instII pa D hτ _ (setsP A.length (edges A) d) {0} 1
    (by unfold setsP; exact mem_insert_self _ _)]
  simp_rw [bagII_A A.length (edges A) edges_lt, hα]
  rw [shap_cover A.length (edges A) (fun e he => (edges_lt e he).2) d (fun Bk => Agg.avg.eval
    (bag01 ((Bk.filter (· < 2 * A.length)).card + p) (if 2 * A.length ∈ Bk then 1 else 0)))]
  have hm : ∀ k, ∑ S ∈ (edges A).powersetCard k,
      (Agg.avg.eval (bag01 (((insert (2 * A.length) (vset A.length S)).filter
          (· < 2 * A.length)).card + p)
        (if 2 * A.length ∈ insert (2 * A.length) (vset A.length S) then 1 else 0)) -
      Agg.avg.eval (bag01 (((vset A.length S).filter (· < 2 * A.length)).card + p)
        (if 2 * A.length ∈ vset A.length S then 1 else 0))) =
      ∑ c ∈ range (2 * A.length + 1),
        ((((edges A).powersetCard k).filter fun S => (vset A.length S).card = c).card : ℚ) /
          ((c : ℚ) + 1 + p) := by
    intro k
    rw [sum_congr rfl (fun S hS => avg_marg A.length p (vset_subset (mem_powersetCard.1 hS).1))]
    rw [← sum_fiberwise_of_maps_to (g := fun S => (vset A.length S).card)
      (t := range (2 * A.length + 1)) (fun S hS => by
        rw [mem_range]; exact Nat.lt_succ_of_le (vset_card_le (mem_powersetCard.1 hS).1))]
    apply sum_congr rfl
    intro c _
    rw [sum_congr rfl (fun S hS => by rw [(mem_filter.1 hS).2]), sum_const, nsmul_eq_mul]
    ring
  simp_rw [hm, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  unfold gA
  rw [sum_div]
  apply sum_congr rfl
  intro k _
  ring

theorem gA_top (A : List (List Bool)) (d : ℕ) :
    gA A d (2 * A.length) = ∑ k ∈ range ((edges A).card + 1),
      shapCoeff k ((edges A).card + d + 1) * (coverCount A k : ℚ) := by
  unfold gA coverCount
  apply sum_congr rfl
  intro k _
  congr 3
  apply filter_congr
  intro S hS
  exact (vset_eq_iff_card (mem_powersetCard.1 hS).1).symm

/-- **Recovering the cover term of the average construction.** -/
theorem recoverP_instIIA (pa : Param) (D : IIData pa.case.val.1) (hτ : pa.tau = tauII D)
    (hα : pa.case.val.2 = Agg.avg) (A : List (List Bool)) (d : ℕ) :
    recoverP (2 * A.length) (fun p => shapley pa (instIIA D A d p) *
        ∏ c ∈ range (2 * A.length + 1), ((c : ℚ) + 1 + p)) =
      ∑ k ∈ range ((edges A).card + 1),
        shapCoeff k ((edges A).card + d + 1) * (coverCount A k : ℚ) := by
  simp_rw [shapley_instIIA pa D hτ hα A d]
  rw [recoverP_spec, gA_top]

end Problem
