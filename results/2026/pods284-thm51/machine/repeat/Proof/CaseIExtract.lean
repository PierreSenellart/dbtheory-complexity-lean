import Proof.CaseIGen

/-!
# Case I: the generating polynomial and the extraction of the cover count
-/

open Finset Polynomial

namespace Problem

theorem sum_powerset_image {α β : Type*} [DecidableEq α] [DecidableEq β] {M : Type*}
    [AddCommMonoid M] (f : α → β) (s : Finset α) (hf : Set.InjOn f s) (h : Finset β → M) :
    ∑ T ∈ (s.image f).powerset, h T = ∑ T ∈ s.powerset, h (T.image f) := by
  rw [powerset_image, sum_image]
  intro A hA B hB hAB
  exact image_injOn_powerset_of_injOn hf hA hB hAB

section
variable {n : ℕ} {E : Finset (ℕ × ℕ)} {r : ℕ}

theorem margI_indep (d : ℕ) {C : Finset (ℤ ⊕ ℤ)} (hC : C ⊆ UcI n r ∪ VeI n E) :
    margI n E r d C = margI n E r 0 C := by
  unfold margI
  congr 2
  apply propext
  apply not_congr
  constructor
  · rintro ⟨q, hq, h1, h2⟩
    refine ⟨q, ?_, h1, h2⟩
    obtain ⟨u, v⟩ := q
    rw [mem_MI] at hq ⊢
    rcases hq with h | h | ⟨t, _, a, b, he, rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exfalso
      rcases mem_union.1 (hC h1) with h | h
      · unfold UcI at h; rw [mem_image] at h
        obtain ⟨wl, _, hwl⟩ := h
        simp only [Sum.inl.injEq] at hwl
        have := cu_pos r wl.1 wl.2; have := bv_lt t; omega
      · unfold VeI at h; rw [mem_image] at h
        obtain ⟨_, _, h⟩ := h; cases h
  · rintro ⟨q, hq, h1, h2⟩
    refine ⟨q, ?_, h1, h2⟩
    obtain ⟨u, v⟩ := q
    rw [mem_MI] at hq ⊢
    rcases hq with h | h | ⟨t, ht, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · omega

/-- The generating polynomial of the marginal contributions. -/
noncomputable def genI (n : ℕ) (E : Finset (ℕ × ℕ)) (r : ℕ) : ℚ[X] :=
  ∑ C ∈ (UcI n r ∪ VeI n E).powerset, Polynomial.C (margI n E r 0 C) * X ^ C.card

theorem coeff_genI (k : ℕ) :
    (genI n E r).coeff k = ∑ C ∈ (UcI n r ∪ VeI n E).powersetCard k, margI n E r 0 C := by
  unfold genI
  rw [finsetSum_coeff, powersetCard_eq_filter, sum_filter]
  apply sum_congr rfl
  intro C _
  rw [coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

theorem margI_image (hE : ∀ e ∈ E, e.2 < n) {Tc : Finset (ℕ × ℕ)}
    (hTc : Tc ⊆ range (2 * n) ×ˢ range r) {S : Finset (ℕ × ℕ)} (hS : S ⊆ E) :
    margI n E r 0 (Tc.image (fun wl => Sum.inl (cu r wl.1 wl.2)) ∪
        S.image (fun e => Sum.inr (ev n e))) =
      if S.Nonempty ∧ Disjoint Tc (vset n S ×ˢ range r) then 1 else 0 := by
  unfold margI
  have hr : ∀ wl ∈ Tc, wl.2 < r := fun wl h => mem_range.1 (mem_product.1 (hTc h)).2
  congr 1
  apply propext
  apply and_congr
  · constructor
    · rintro ⟨e, he, h⟩
      rcases mem_union.1 h with h | h
      · rw [mem_image] at h; obtain ⟨_, _, h⟩ := h; cases h
      · rw [mem_image] at h
        obtain ⟨e', he', h⟩ := h
        exact ⟨e', he'⟩
    · rintro ⟨e, he⟩
      exact ⟨e, hS he, mem_union_right _ (mem_image_of_mem _ he)⟩
  · conv_rhs => rw [← not_not (a := Disjoint _ _)]
    rw [not_iff_not, not_disjoint_iff]
    constructor
    · rintro ⟨q, hq, h1, h2⟩
      obtain ⟨u, v⟩ := q
      simp only at h1 h2
      rcases mem_union.1 h1 with h1 | h1
      · rw [mem_image] at h1
        obtain ⟨wl, hwl, hwlu⟩ := h1
        simp only [Sum.inl.injEq] at hwlu
        rcases mem_union.1 h2 with h2 | h2
        · rw [mem_image] at h2; obtain ⟨_, _, h⟩ := h2; cases h
        rw [mem_image] at h2
        obtain ⟨e', he', he'v⟩ := h2
        simp only [Sum.inr.injEq] at he'v
        rw [mem_MI] at hq
        rcases hq with ⟨a, b, he, w, hw, l, hl, hu, hv⟩ | ⟨a, b, _, hu, _⟩ | ⟨t, _, _, _, _, hu, _⟩
        · have h1 : (w, l) = wl := cu_injOn r hl (hr wl hwl) (by simp only; rw [← hu, hwlu])
          have h2 : (a, b) = e' := ev_injOn hE he (hS he') (by rw [← hv, he'v])
          refine ⟨wl, hwl, mem_product.2 ⟨?_, mem_range.2 (hr wl hwl)⟩⟩
          unfold vset
          rw [mem_biUnion]
          refine ⟨e', he', ?_⟩
          rw [← h1, ← h2]
          simp only [mem_insert, mem_singleton]
          exact hw
        · have := cu_pos r wl.1 wl.2; omega
        · have := cu_pos r wl.1 wl.2; have := bv_lt t; omega
      · rw [mem_image] at h1; obtain ⟨_, _, h⟩ := h1; cases h
    · rintro ⟨wl, hwl, hmem⟩
      rw [mem_product] at hmem
      unfold vset at hmem
      rw [mem_biUnion] at hmem
      obtain ⟨⟨e, he, hw⟩, _⟩ := hmem
      refine ⟨(cu r wl.1 wl.2, ev n e), ?_, mem_union_left _ (mem_image_of_mem _ hwl),
        mem_union_right _ (mem_image_of_mem _ he)⟩
      rw [mem_MI]
      simp only [mem_insert, mem_singleton] at hw
      exact Or.inl ⟨e.1, e.2, hS he, wl.1, hw, wl.2, hr wl hwl, rfl, rfl⟩

theorem sum_disjoint_pow (U C : Finset (ℕ × ℕ)) (hCU : C ⊆ U) :
    ∑ T ∈ U.powerset, (if Disjoint T C then (X : ℚ[X]) ^ T.card else 0) =
      (X + 1) ^ (U.card - C.card) := by
  rw [← sum_filter]
  have : U.powerset.filter (fun T => Disjoint T C) = (U \ C).powerset := by
    ext T
    simp only [mem_filter, mem_powerset, subset_sdiff]
  rw [this, ← card_sdiff_of_subset hCU]
  have := sum_pow_mul_eq_add_pow (X : ℚ[X]) 1 (U \ C)
  simpa using this

/-- **The generating polynomial of case I.** -/
theorem genI_eq (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    genI n E r = ∑ S ∈ E.powerset,
      if S.Nonempty then X ^ S.card * (X + 1) ^ ((2 * n - (vset n S).card) * r) else 0 := by
  have hE2 : ∀ e ∈ E, e.2 < n := fun e he => (hE e he).2
  unfold genI
  rw [sum_powerset_union_disjoint _ _ disjoint_UcI_VeI]
  unfold UcI VeI
  rw [sum_powerset_image _ _ (fun a ha b hb h => cu_injOn r
    (show a.2 < r from mem_range.1 (mem_product.1 ha).2)
    (show b.2 < r from mem_range.1 (mem_product.1 hb).2) (Sum.inl_injective h))]
  simp_rw [sum_powerset_image _ E (fun a ha b hb h => ev_injOn hE2 ha hb (Sum.inr_injective h))]
  rw [sum_comm]
  apply sum_congr rfl
  intro S hS
  rw [mem_powerset] at hS
  have hcard : ∀ Tc ⊆ range (2 * n) ×ˢ range r,
      (Tc.image (fun wl => (Sum.inl (cu r wl.1 wl.2) : ℤ ⊕ ℤ)) ∪
        S.image (fun e => Sum.inr (ev n e))).card = Tc.card + S.card := by
    intro Tc hTc
    rw [card_union_of_disjoint, card_image_of_injOn, card_image_of_injOn
      (fun a ha b hb h => (ev_injOn hE2).mono hS ha hb (Sum.inr_injective h))]
    · intro a ha b hb h
      exact cu_injOn r (show a.2 < r from mem_range.1 (mem_product.1 (hTc ha)).2)
        (show b.2 < r from mem_range.1 (mem_product.1 (hTc hb)).2) (Sum.inl_injective h)
    · rw [disjoint_left]
      intro x hx hx'
      rw [mem_image] at hx hx'
      obtain ⟨_, _, rfl⟩ := hx
      obtain ⟨_, _, h⟩ := hx'
      cases h
  have hinner : ∀ Tc ∈ (range (2 * n) ×ˢ range r).powerset,
      Polynomial.C (margI n E r 0 (Tc.image (fun a => (Sum.inl (cu r a.1 a.2) : ℤ ⊕ ℤ)) ∪
        S.image (fun e => Sum.inr (ev n e)))) *
        X ^ (Tc.image (fun a => (Sum.inl (cu r a.1 a.2) : ℤ ⊕ ℤ)) ∪
          S.image (fun e => Sum.inr (ev n e))).card =
      Polynomial.C (if S.Nonempty ∧ Disjoint Tc (vset n S ×ˢ range r) then (1 : ℚ) else 0) *
        X ^ (Tc.card + S.card) := by
    intro Tc hTc
    rw [mem_powerset] at hTc
    rw [margI_image hE2 hTc hS, hcard Tc hTc]
  rw [sum_congr rfl hinner]
  have hsub : vset n S ×ˢ range r ⊆ range (2 * n) ×ˢ range r :=
    product_subset_product (vset_subset_of hE hS) (subset_refl _)
  split_ifs with hne
  · have : ∀ Tc ∈ (range (2 * n) ×ˢ range r).powerset,
        Polynomial.C (if S.Nonempty ∧ Disjoint Tc (vset n S ×ˢ range r) then (1 : ℚ) else 0) *
          X ^ (Tc.card + S.card) =
        X ^ S.card * (if Disjoint Tc (vset n S ×ˢ range r) then X ^ Tc.card else 0) := by
      intro Tc _
      split_ifs with h1 h2 h2
      · rw [map_one, one_mul, pow_add, mul_comm]
      · exact absurd h1.2 h2
      · exact absurd ⟨hne, h2⟩ h1
      · simp
    rw [sum_congr rfl this, ← mul_sum, sum_disjoint_pow _ _ hsub, card_product, card_product,
      card_range, card_range]
    congr 2
    rw [Nat.sub_mul]
  · apply sum_eq_zero
    intro Tc _
    rw [if_neg (fun h => hne h.1)]
    simp
where
  vset_subset_of (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) {S : Finset (ℕ × ℕ)} (hS : S ⊆ E) :
      vset n S ⊆ range (2 * n) := by
    intro w hw
    unfold vset at hw
    rw [mem_biUnion] at hw
    obtain ⟨e, he, hw⟩ := hw
    have := hE e (hS he)
    simp only [mem_insert, mem_singleton] at hw
    rw [mem_range]; omega

end

end Problem

namespace Problem

open Finset Polynomial

theorem coeff_X_sub_one_pow (k i : ℕ) :
    (((X : ℚ[X]) - 1) ^ k).coeff i = (-1) ^ (k + i) * (k.choose i : ℚ) := by
  have : (X : ℚ[X]) - 1 = X + Polynomial.C (-1) := by rw [map_neg, map_one, sub_eq_add_neg]
  rw [this, coeff_X_add_C_pow]
  by_cases h : i ≤ k
  · congr 1
    rw [show k + i = (k - i) + 2 * i by omega, pow_add, pow_mul]
    simp
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem comp_coeff (G : ℚ[X]) (K : ℕ) (hG : G.natDegree ≤ K) (i : ℕ) :
    (G.comp (X - 1)).coeff i =
      ∑ k ∈ range (K + 1), G.coeff k * ((-1) ^ (k + i) * (k.choose i : ℚ)) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow' G (show G.natDegree < K + 1 by omega)]
  rw [Polynomial.sum_comp, finsetSum_coeff]
  apply sum_congr rfl
  intro k _
  rw [mul_comp, C_comp, X_pow_comp, coeff_C_mul, coeff_X_sub_one_pow]

theorem natDegree_genI_le {n : ℕ} {E : Finset (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (r : ℕ) : (genI n E r).natDegree ≤ E.card + 2 * n * r := by
  rw [genI_eq hE]
  apply natDegree_sum_le_of_forall_le
  intro S hS
  split_ifs
  · refine (natDegree_mul_le).trans ?_
    rw [natDegree_X_pow, natDegree_pow]
    have h1 := card_le_card (mem_powerset.1 hS)
    have h2 : (2 * n - (vset n S).card) * r ≤ 2 * n * r := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have : (X + 1 : ℚ[X]).natDegree = 1 := by
      rw [show (X + 1 : ℚ[X]) = X + Polynomial.C 1 by rw [map_one]]; exact natDegree_X_add_C _
    rw [this]; omega
  · simp

theorem sum_alt_choose_mul_choose' (m n s : ℕ) (hm : m ≤ s) :
    ∑ i ∈ range (s + 1), (i.choose n : ℚ) * ((-1) ^ (m + i) * (m.choose i : ℚ)) =
      if m = n then 1 else 0 := by
  have hsplit : range (s + 1) = range (m + 1) ∪ Ico (m + 1) (s + 1) := by
    ext t; simp only [mem_range, mem_union, mem_Ico]; omega
  rw [hsplit, sum_union (by
    rw [disjoint_left]; intro t h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega)]
  rw [sum_eq_zero (s := Ico (m + 1) (s + 1)) (fun i hi => by
    rw [mem_Ico] at hi; rw [Nat.choose_eq_zero_of_lt (show m < i by omega)]; simp), add_zero]
  have h := sum_alt_choose_mul_choose m n
  have : ∀ i ∈ range (m + 1), (i.choose n : ℚ) * ((-1) ^ (m + i) * (m.choose i : ℚ)) =
      (-1) ^ m * ((-1) ^ i * m.choose i * i.choose n) := by
    intro i _; rw [pow_add]; ring
  rw [sum_congr rfl this, ← mul_sum, h]
  split_ifs with hmn
  · subst hmn; rw [← pow_add, ← two_mul, pow_mul]; simp
  · simp

/-- **Extraction of the cover count in case I.** -/
theorem extractI (A : List (List Bool)) (r : ℕ) (hr : (edges A).card < r) (hn : 1 ≤ A.length)
    (K : ℕ) (hK : (genI A.length (edges A) r).natDegree ≤ K) :
    ∑ i ∈ range ((edges A).card + 1), (i.choose A.length : ℚ) *
      ∑ k ∈ range (K + 1), (genI A.length (edges A) r).coeff k * ((-1) ^ (k + i) * (k.choose i : ℚ)) =
      coverCount A A.length := by
  set n := A.length
  set s := (edges A).card
  simp_rw [← comp_coeff _ K hK]
  rw [genI_eq edges_lt]
  have hcomp : ∀ S ∈ (edges A).powerset,
      (if S.Nonempty then (X : ℚ[X]) ^ S.card * (X + 1) ^ ((2 * n - (vset n S).card) * r) else 0).comp
        (X - 1) =
      if S.Nonempty then (X - 1) ^ S.card * X ^ ((2 * n - (vset n S).card) * r) else 0 := by
    intro S _
    split_ifs
    · rw [mul_comp, X_pow_comp, pow_comp, add_comp, X_comp, one_comp, sub_add_cancel]
    · rw [zero_comp]
  rw [Polynomial.sum_comp, sum_congr rfl hcomp]
  simp_rw [finsetSum_coeff]
  have hterm : ∀ i ∈ range (s + 1), ∀ S ∈ (edges A).powerset,
      (if S.Nonempty then ((X : ℚ[X]) - 1) ^ S.card * X ^ ((2 * n - (vset n S).card) * r)
        else 0).coeff i =
      if S.Nonempty ∧ (vset n S).card = 2 * n then (-1) ^ (S.card + i) * (S.card.choose i : ℚ)
        else 0 := by
    intro i hi S hS
    rw [mem_range] at hi
    have hle : (vset n S).card ≤ 2 * n := vset_card_le (mem_powerset.1 hS)
    by_cases hne : S.Nonempty
    · rw [if_pos hne, coeff_mul_X_pow']
      by_cases hsp : (vset n S).card = 2 * n
      · have hR : (2 * n - (vset n S).card) * r = 0 := by rw [hsp, Nat.sub_self, zero_mul]
        rw [hR, if_pos (Nat.zero_le _), Nat.sub_zero, coeff_X_sub_one_pow, if_pos ⟨hne, hsp⟩]
      · have h1 : 1 ≤ 2 * n - (vset n S).card := by omega
        have h2 : r ≤ (2 * n - (vset n S).card) * r := Nat.le_mul_of_pos_left _ (by omega)
        rw [if_neg (by omega), if_neg (fun h => hsp h.2)]
    · rw [if_neg hne, if_neg (fun h => hne h.1), coeff_zero]
  rw [sum_congr rfl (fun i hi => by rw [sum_congr rfl (hterm i hi)])]
  simp_rw [mul_sum]
  rw [sum_comm]
  have hS : ∀ S ∈ (edges A).powerset, ∑ i ∈ range (s + 1), (i.choose n : ℚ) *
      (if S.Nonempty ∧ (vset n S).card = 2 * n then (-1) ^ (S.card + i) * (S.card.choose i : ℚ)
        else 0) =
      if S.Nonempty ∧ (vset n S).card = 2 * n ∧ S.card = n then 1 else 0 := by
    intro S hS'
    by_cases h : S.Nonempty ∧ (vset n S).card = 2 * n
    · simp_rw [if_pos h]
      rw [sum_alt_choose_mul_choose' _ _ _ (card_le_card (mem_powerset.1 hS'))]
      by_cases h' : S.card = n
      · rw [if_pos h', if_pos ⟨h.1, h.2, h'⟩]
      · rw [if_neg h', if_neg (fun h'' => h' h''.2.2)]
    · simp_rw [if_neg h]
      rw [if_neg (fun h'' => h ⟨h''.1, h''.2.1⟩)]
      simp
  rw [sum_congr rfl hS, sum_boole]
  unfold coverCount
  congr 2
  ext S
  simp only [mem_filter, mem_powerset, mem_powersetCard]
  constructor
  · rintro ⟨hSE, _, hv, hc⟩
    exact ⟨⟨hSE, hc⟩, (vset_eq_iff_card hSE).2 hv⟩
  · rintro ⟨⟨hSE, hc⟩, hv⟩
    refine ⟨hSE, ?_, (vset_eq_iff_card hSE).1 hv, hc⟩
    rw [← card_pos, hc]; omega

end Problem
