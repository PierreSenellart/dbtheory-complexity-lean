import Proof.Cover

/-!
# Case II with `Qnt_q`: the Shapley value counts the covers by size
-/

open Finset

namespace Problem

/-- The number of copies of each block. -/
def rhoQ (q : ℚ) : ℕ := ⌈(1 - q) / q⌉.toNat + 1

/-- The number of padding zeros. -/
def P0Q (q : ℚ) (n : ℕ) : ℕ := ⌊(rhoQ q : ℚ) * (q / (1 - q)) * (2 * n : ℕ)⌋.toNat + 1

theorem one_lt_rhoQ {q : ℚ} (hq : 0 < q ∧ q < 1) : 1 < (rhoQ q : ℚ) * (q / (1 - q)) := by
  have h1 : (1 - q) / q < rhoQ q := by
    unfold rhoQ
    have := Int.le_ceil ((1 - q) / q)
    have h2 : (⌈(1 - q) / q⌉ : ℚ) ≤ (⌈(1 - q) / q⌉.toNat : ℚ) := by
      exact_mod_cast Int.self_le_toNat _
    push_cast
    linarith
  have hq1 : 0 < 1 - q := by linarith
  rw [mul_div_assoc', lt_div_iff₀ hq1]
  rw [div_lt_iff₀ hq.1] at h1
  linarith

/-- `Qnt_q` of `P0Q q n` zeros and `m ρ` ones is `1` when `m = 2n+1`, `0` when `m ≤ 2n`. -/
theorem qnt_val {q : ℚ} (hq : 0 < q ∧ q < 1) (n m : ℕ) (hm : m ≤ 2 * n + 1) :
    (Agg.qnt q).eval (bag01 (P0Q q n) (m * rhoQ q)) = if m = 2 * n + 1 then 1 else 0 := by
  set c := (rhoQ q : ℚ) * (q / (1 - q)) with hc
  have hc1 := one_lt_rhoQ hq
  have hq1 : 0 < 1 - q := by linarith
  have hP : (P0Q q n : ℚ) = ⌊c * (2 * n : ℕ)⌋.toNat + 1 := by unfold P0Q; push_cast; rfl
  have hfl1 : c * (2 * n : ℕ) < (P0Q q n : ℚ) := by
    rw [hP]
    have := Int.lt_floor_add_one (c * (2 * n : ℕ))
    have h2 : (⌊c * (2 * n : ℕ)⌋ : ℚ) ≤ (⌊c * (2 * n : ℕ)⌋.toNat : ℚ) := by
      exact_mod_cast Int.self_le_toNat _
    linarith
  have hfl2 : (P0Q q n : ℚ) ≤ c * (2 * n : ℕ) + 1 := by
    rw [hP]
    have hnn : 0 ≤ c * (2 * n : ℕ) := by positivity
    have h3 : ((⌊c * (2 * n : ℕ)⌋.toNat : ℤ) : ℚ) = (⌊c * (2 * n : ℕ)⌋ : ℚ) := by
      rw [Int.toNat_of_nonneg (Int.floor_nonneg.2 hnn)]
    have h4 := Int.floor_le (c * (2 * n : ℕ))
    push_cast at h3 h4 ⊢
    linarith
  have hPpos : 0 < P0Q q n := by unfold P0Q; omega
  have hn : P0Q q n + m * rhoQ q ≠ 0 := by omega
  split_ifs with hmf
  · apply qnt_bag01_one hq hn
    subst hmf
    -- P0 < q (P0 + ρ (2n+1))
    have key : (P0Q q n : ℚ) * (1 - q) < q * ((2 * n + 1 : ℕ) * rhoQ q : ℕ) := by
      have : (P0Q q n : ℚ) < c * (2 * n + 1 : ℕ) := by
        push_cast at hfl2 ⊢; linarith
      rw [hc] at this
      have e : (rhoQ q : ℚ) * (q / (1 - q)) * ((2 * n + 1 : ℕ) : ℚ) * (1 - q) =
          q * (((2 * n + 1 : ℕ) * rhoQ q : ℕ) : ℚ) := by
        field_simp; push_cast; ring
      rw [← e]
      exact mul_lt_mul_of_pos_right this hq1
    push_cast at key ⊢
    nlinarith
  · apply qnt_bag01_zero hq hn
    have hm' : m ≤ 2 * n := by omega
    have key : q * ((m * rhoQ q : ℕ) : ℚ) < (P0Q q n : ℚ) * (1 - q) := by
      have h1 : c * (m : ℚ) ≤ c * (2 * n : ℕ) := by
        apply mul_le_mul_of_nonneg_left (by exact_mod_cast hm') (by positivity)
      have : c * (m : ℚ) < P0Q q n := by linarith
      rw [hc] at this
      have e : (rhoQ q : ℚ) * (q / (1 - q)) * (m : ℚ) * (1 - q) = q * ((m * rhoQ q : ℕ) : ℚ) := by
        field_simp; push_cast; ring
      rw [← e]
      exact mul_lt_mul_of_pos_right this hq1
    push_cast at key ⊢
    nlinarith

/-- The element values of the quantile construction: all negative. -/
def elQ (ρ : ℕ) (w l : ℕ) : ℤ := -1 - ((w * ρ + l : ℕ) : ℤ)

theorem elQ_neg (ρ w l : ℕ) : elQ ρ w l < 0 := by unfold elQ; omega

theorem elQ_injOn (ρ : ℕ) : Set.InjOn (fun wl : ℕ × ℕ => elQ ρ wl.1 wl.2)
    {wl : ℕ × ℕ | wl.2 < ρ} := by
  intro a ha b hb h
  simp only [elQ] at h
  have h' : a.1 * ρ + a.2 = b.1 * ρ + b.2 := by omega
  have ha' : a.2 < ρ := ha
  have hb' : b.2 < ρ := hb
  have h2 : a.2 = b.2 := by
    have := congrArg (· % ρ) h'
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at this
    exact this
  have h1 : a.1 = b.1 := by
    have hpos : 0 < ρ := by omega
    have h3 : a.1 * ρ = b.1 * ρ := by rw [h2] at h'; omega
    exact Nat.eq_of_mul_eq_mul_right hpos h3
  exact Prod.ext h1 h2

theorem bagII_Q (n : ℕ) (E : Finset (ℕ × ℕ)) (ρ d P : ℕ) (W : Finset ℤ) :
    bagII (memb n E ρ d P (elQ ρ) (fun j => (j : ℤ))) (W ∪ {0}) =
      bag01 P ((blocks n E d W).card * ρ) := by
  unfold bagII
  rw [covered_memb]
  congr 1
  · rw [filter_union, filter_eq_empty_iff.2 (by
      intro u hu
      simp only [mem_image] at hu
      obtain ⟨wl, _, rfl⟩ := hu
      exact not_le.2 (elQ_neg _ _ _)), empty_union, filter_true_of_mem (by
      intro u hu
      simp only [mem_image] at hu
      obtain ⟨j, _, rfl⟩ := hu
      omega), card_image_of_injective _ (fun a b h => by simpa using h), card_range]
  · rw [filter_union, filter_true_of_mem (by
      intro u hu
      simp only [mem_image] at hu
      obtain ⟨wl, _, rfl⟩ := hu
      exact elQ_neg _ _ _), filter_eq_empty_iff.2 (by
      intro u hu
      simp only [mem_image] at hu
      obtain ⟨j, _, rfl⟩ := hu
      omega), union_empty, card_image_of_injOn, card_product, card_range]
    intro a ha b hb h
    exact elQ_injOn ρ (show a.2 < ρ from mem_range.1 (mem_product.1 ha).2)
      (show b.2 < ρ from mem_range.1 (mem_product.1 hb).2) h

end Problem

namespace Problem

open Finset

theorem edges_lt {A : List (List Bool)} : ∀ e ∈ edges A, e.1 < A.length ∧ e.2 < A.length :=
  fun e he => ⟨(mem_edges.1 he).1, (mem_edges.1 he).2.1⟩

theorem vset_card_le {A : List (List Bool)} {S : Finset (ℕ × ℕ)} (hS : S ⊆ edges A) :
    (vset A.length S).card ≤ 2 * A.length := by
  have := card_le_card (vset_subset hS); simpa using this

theorem notMem_vset {A : List (List Bool)} {S : Finset (ℕ × ℕ)} (hS : S ⊆ edges A) :
    2 * A.length ∉ vset A.length S := by
  intro h; have := vset_subset hS h; simp at this

theorem vset_eq_iff_card {A : List (List Bool)} {S : Finset (ℕ × ℕ)} (hS : S ⊆ edges A) :
    vset A.length S = range (2 * A.length) ↔ (vset A.length S).card = 2 * A.length := by
  constructor
  · intro h; rw [h, card_range]
  · intro h; exact eq_of_subset_of_card_le (vset_subset hS) (by rw [card_range, h])

/-- The instance of the quantile construction, with `d` blocking sets. -/
def instIIQ {Q : CQ} (D : IIData Q) (q : ℚ) (A : List (List Bool)) (d : ℕ) : Instance :=
  instII D (memb A.length (edges A) (rhoQ q) d (P0Q q A.length) (elQ (rhoQ q)) (fun j => (j : ℤ)))
    (setsP A.length (edges A) d) {0} 1

theorem valid_instIIQ (p : Param) (D : IIData p.case.val.1) (q : ℚ) (A : List (List Bool))
    (d : ℕ) : Valid p (instIIQ D q A d) := by
  apply valid_instII
  · rw [disjoint_singleton_right]
    unfold setsP
    rw [mem_insert, mem_union, mem_image, mem_image]
    rintro (h | ⟨e, -, he⟩ | ⟨t, -, ht⟩)
    · omega
    · have := ev_ge A.length e; omega
    · have := bv_lt t; omega
  · exact mem_insert_self _ _

/-- **Shapley value of the quantile construction.** -/
theorem shapley_instIIQ (p : Param) (D : IIData p.case.val.1) (hτ : p.tau = tauII D) {q : ℚ}
    (hα : p.case.val.2 = Agg.qnt q) (hq : 0 < q ∧ q < 1) (A : List (List Bool)) (d : ℕ) :
    shapley p (instIIQ D q A d) = ∑ k ∈ range ((edges A).card + 1),
      shapCoeff k ((edges A).card + d + 1) * (coverCount A k : ℚ) := by
  unfold instIIQ
  rw [shapley_instII p D hτ _ (setsP A.length (edges A) d) {0} 1
    (by unfold setsP; exact mem_insert_self _ _)]
  simp_rw [bagII_Q, hα]
  rw [shap_cover A.length (edges A) (fun e he => (edges_lt e he).2) d
    (fun Bk => (Agg.qnt q).eval (bag01 (P0Q q A.length) (Bk.card * rhoQ q)))]
  apply sum_congr rfl
  intro k _
  congr 1
  unfold coverCount
  rw [Finset.natCast_card_filter]
  apply sum_congr rfl
  intro S hS
  rw [mem_powersetCard] at hS
  have hle := vset_card_le hS.1
  have hnm := notMem_vset hS.1
  rw [qnt_val hq _ _ (by rw [card_insert_of_notMem hnm]; omega),
    qnt_val hq _ _ (by omega), card_insert_of_notMem hnm]
  have h2 : (vset A.length S).card ≠ 2 * A.length + 1 := by omega
  rw [if_neg h2, sub_zero]
  have h3 := vset_eq_iff_card hS.1
  by_cases h : (vset A.length S).card = 2 * A.length
  · rw [if_pos (by omega), if_pos (h3.2 h)]
  · rw [if_neg (by omega), if_neg (fun h' => h (h3.1 h'))]

end Problem
