import Proof.CaseI

/-!
# Case I: the concrete construction and its generating polynomial
-/

open Finset Polynomial

namespace Problem

theorem sum_powerset_union_disjoint {β : Type*} [DecidableEq β] {M : Type*} [AddCommMonoid M]
    (U V : Finset β) (h : Disjoint U V) (f : Finset β → M) :
    ∑ C ∈ (U ∪ V).powerset, f C = ∑ T ∈ U.powerset, ∑ S ∈ V.powerset, f (T ∪ S) := by
  induction V using Finset.induction_on generalizing f with
  | empty => simp
  | insert a V ha ih =>
    have haU : a ∉ U := fun h' => disjoint_left.1 h h' (mem_insert_self _ _)
    have h' : Disjoint U V := disjoint_of_subset_right (subset_insert _ _) h
    rw [union_insert, sum_powerset_insert (by simp [ha, haU]), ih h' f,
      ih h' (fun C => f (insert a C)), ← sum_add_distrib]
    apply sum_congr rfl
    intro T _
    rw [sum_powerset_insert ha]
    congr 1
    apply sum_congr rfl
    intro S _
    rw [union_insert]

/-- The copy `l` of vertex `w`. -/
def cu (r w l : ℕ) : ℤ := ((1 + w * r + l : ℕ) : ℤ)

/-- The membership pairs of case I. -/
def MI (n : ℕ) (E : Finset (ℕ × ℕ)) (r d : ℕ) : Finset (ℤ × ℤ) :=
  E.biUnion (fun e => (({e.1, n + e.2} : Finset ℕ) ×ˢ range r).image fun wl => (cu r wl.1 wl.2, ev n e))
    ∪ E.image (fun e => (0, ev n e))
    ∪ (range d ×ˢ E).image (fun te => (bv te.1, ev n te.2))

/-- The copies, as players. -/
def UcI (n r : ℕ) : Finset (ℤ ⊕ ℤ) := ((range (2 * n)) ×ˢ range r).image fun wl => Sum.inl (cu r wl.1 wl.2)

/-- The edges, as players. -/
def VeI (n : ℕ) (E : Finset (ℕ × ℕ)) : Finset (ℤ ⊕ ℤ) := E.image fun e => Sum.inr (ev n e)

/-- The blocking elements, as players. -/
def BlI (d : ℕ) : Finset (ℤ ⊕ ℤ) := (range d).image fun t => Sum.inl (bv t)

/-- The players of case I. -/
def PpI (n : ℕ) (E : Finset (ℕ × ℕ)) (r d : ℕ) : Finset (ℤ ⊕ ℤ) :=
  insert (Sum.inl 0) ((UcI n r ∪ VeI n E) ∪ BlI d)

theorem cu_pos (r w l : ℕ) : 0 < cu r w l := by unfold cu; omega

theorem cu_injOn (r : ℕ) : Set.InjOn (fun wl : ℕ × ℕ => cu r wl.1 wl.2) {wl | wl.2 < r} := by
  intro a ha b hb h
  simp only [cu] at h
  have ha' : a.2 < r := ha
  have hb' : b.2 < r := hb
  have h' : a.1 * r + a.2 = b.1 * r + b.2 := by omega
  have h2 : a.2 = b.2 := by
    have := congrArg (· % r) h'
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at this
    exact this
  have h1 : a.1 = b.1 := by
    have hpos : 0 < r := by omega
    have h3 : a.1 * r = b.1 * r := by rw [h2] at h'; omega
    exact Nat.eq_of_mul_eq_mul_right hpos h3
  exact Prod.ext h1 h2

section
variable {n : ℕ} {E : Finset (ℕ × ℕ)} {r d : ℕ}

theorem mem_MI (u v : ℤ) : (u, v) ∈ MI n E r d ↔
    (∃ a b, (a, b) ∈ E ∧ ∃ w, (w = a ∨ w = n + b) ∧ ∃ l < r, u = cu r w l ∧ v = ev n (a, b)) ∨
    (∃ a b, (a, b) ∈ E ∧ u = 0 ∧ v = ev n (a, b)) ∨
    (∃ t < d, ∃ a b, (a, b) ∈ E ∧ u = bv t ∧ v = ev n (a, b)) := by
  unfold MI
  simp only [mem_union, mem_biUnion, mem_image, mem_product, mem_range, mem_insert, mem_singleton,
    Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ((⟨a, b, he, w, l, ⟨hw, hl⟩, rfl, rfl⟩ | ⟨a, b, he, rfl, rfl⟩) | ⟨t, a, b, ⟨ht, he⟩, rfl, rfl⟩)
    · exact Or.inl ⟨a, b, he, w, hw, l, hl, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨a, b, he, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨t, ht, a, b, he, rfl, rfl⟩)
  · rintro (⟨a, b, he, w, hw, l, hl, rfl, rfl⟩ | ⟨a, b, he, rfl, rfl⟩ | ⟨t, ht, a, b, he, rfl, rfl⟩)
    · exact Or.inl (Or.inl ⟨a, b, he, w, l, ⟨hw, hl⟩, rfl, rfl⟩)
    · exact Or.inl (Or.inr ⟨a, b, he, rfl, rfl⟩)
    · exact Or.inr ⟨t, a, b, ⟨ht, he⟩, rfl, rfl⟩

end


/-- The marginal contribution of the distinguished element in case I. -/
def margI (n : ℕ) (E : Finset (ℕ × ℕ)) (r d : ℕ) (C : Finset (ℤ ⊕ ℤ)) : ℚ :=
  if (∃ e ∈ E, Sum.inr (ev n e) ∈ C) ∧ ¬ (∃ q ∈ MI n E r d, Sum.inl q.1 ∈ C ∧ Sum.inr q.2 ∈ C)
  then 1 else 0

section
variable {n : ℕ} {E : Finset (ℕ × ℕ)} {r d : ℕ}

theorem MI_snd {q : ℤ × ℤ} (hq : q ∈ MI n E r d) : ∃ e ∈ E, q.2 = ev n e := by
  obtain ⟨u, v⟩ := q
  rw [mem_MI] at hq
  rcases hq with ⟨a, b, he, _, _, _, _, _, rfl⟩ | ⟨a, b, he, _, rfl⟩ | ⟨_, _, a, b, he, _, rfl⟩ <;>
    exact ⟨(a, b), he, rfl⟩

theorem zero_mem_MI {e : ℕ × ℕ} (he : e ∈ E) : ((0 : ℤ), ev n e) ∈ MI n E r d :=
  (mem_MI _ _).2 (Or.inr (Or.inl ⟨e.1, e.2, he, rfl, rfl⟩))

theorem bv_mem_MI {t : ℕ} (ht : t < d) {e : ℕ × ℕ} (he : e ∈ E) : (bv t, ev n e) ∈ MI n E r d :=
  (mem_MI _ _).2 (Or.inr (Or.inr ⟨t, ht, e.1, e.2, he, rfl, rfl⟩))

theorem MI_fst_zero {v : ℤ} (hq : ((0 : ℤ), v) ∈ MI n E r d) : ∃ e ∈ E, v = ev n e := by
  rw [mem_MI] at hq
  rcases hq with ⟨a, b, he, w, _, l, _, hu, _⟩ | ⟨a, b, he, _, rfl⟩ | ⟨t, _, a, b, he, hu, _⟩
  · have := cu_pos r w l; omega
  · exact ⟨(a, b), he, rfl⟩
  · have := bv_lt t; omega

theorem nuI_insert_sub (C : Finset (ℤ ⊕ ℤ)) (hC : Sum.inl 0 ∉ C) :
    nuI (MI n E r d) (insert (Sum.inl 0) C) - nuI (MI n E r d) C =
      if (∃ e ∈ E, Sum.inr (ev n e) ∈ C) ∧
          ¬ (∃ q ∈ MI n E r d, Sum.inl q.1 ∈ C ∧ Sum.inr q.2 ∈ C) then 1 else 0 := by
  have key : (∃ q ∈ MI n E r d, Sum.inl q.1 ∈ insert (Sum.inl 0) C ∧
      Sum.inr q.2 ∈ insert (Sum.inl 0) C) ↔
      (∃ q ∈ MI n E r d, Sum.inl q.1 ∈ C ∧ Sum.inr q.2 ∈ C) ∨ ∃ e ∈ E, Sum.inr (ev n e) ∈ C := by
    simp only [mem_insert, reduceCtorEq, false_or, Sum.inl.injEq]
    constructor
    · rintro ⟨q, hq, h1 | h1, h2⟩
      · obtain ⟨u, v⟩ := q
        simp only at h1 h2
        subst h1
        obtain ⟨e, he, rfl⟩ := MI_fst_zero hq
        exact Or.inr ⟨e, he, h2⟩
      · exact Or.inl ⟨q, hq, h1, h2⟩
    · rintro (⟨q, hq, h1, h2⟩ | ⟨e, he, h⟩)
      · exact ⟨q, hq, Or.inr h1, h2⟩
      · exact ⟨(0, ev n e), zero_mem_MI he, Or.inl rfl, h⟩
  have himp : (∃ q ∈ MI n E r d, Sum.inl q.1 ∈ C ∧ Sum.inr q.2 ∈ C) →
      ∃ e ∈ E, Sum.inr (ev n e) ∈ C := by
    rintro ⟨q, hq, _, h2⟩
    obtain ⟨e, he, hqe⟩ := MI_snd hq
    exact ⟨e, he, hqe ▸ h2⟩
  unfold nuI
  rw [if_congr key rfl rfl]
  by_cases h1 : ∃ q ∈ MI n E r d, Sum.inl q.1 ∈ C ∧ Sum.inr q.2 ∈ C
  · rw [if_pos (Or.inl h1), if_pos h1, if_neg (fun h => h.2 h1)]; ring
  · by_cases h2 : ∃ e ∈ E, Sum.inr (ev n e) ∈ C
    · rw [if_pos (Or.inr h2), if_neg h1, if_pos ⟨h2, h1⟩]; ring
    · rw [if_neg (fun h => h.elim h1 h2), if_neg h1, if_neg (fun h => h2 h.1)]; ring

theorem card_UcI (n r : ℕ) : (UcI n r).card = 2 * n * r := by
  unfold UcI
  rw [card_image_of_injOn, card_product, card_range, card_range]
  intro a ha b hb h
  simp only [Sum.inl.injEq] at h
  exact cu_injOn r (show a.2 < r from mem_range.1 (mem_product.1 ha).2)
    (show b.2 < r from mem_range.1 (mem_product.1 hb).2) h

theorem card_VeI (hE : ∀ e ∈ E, e.2 < n) : (VeI n E).card = E.card := by
  unfold VeI
  rw [card_image_of_injOn]
  intro a ha b hb h
  simp only [Sum.inr.injEq] at h
  exact ev_injOn hE ha hb h

theorem disjoint_UcI_VeI : Disjoint (UcI n r) (VeI n E) := by
  rw [disjoint_left]
  intro a ha hb
  unfold UcI at ha; unfold VeI at hb
  rw [mem_image] at ha hb
  obtain ⟨_, _, rfl⟩ := ha
  obtain ⟨_, _, h⟩ := hb
  cases h

/-- **Shapley value of the case I construction.** -/
theorem shap_I (hE : ∀ e ∈ E, e.2 < n) :
    shap (PpI n E r d) (Sum.inl 0) (nuI (MI n E r d)) =
      ∑ k ∈ range (2 * n * r + E.card + 1), shapCoeff k (2 * n * r + E.card + d + 1) *
        ∑ C ∈ (UcI n r ∪ VeI n E).powersetCard k, margI n E r d C := by
  have hcard : (UcI n r ∪ VeI n E).card = 2 * n * r + E.card := by
    rw [card_union_of_disjoint disjoint_UcI_VeI, card_UcI, card_VeI hE]
  have hdisj : Disjoint (UcI n r ∪ VeI n E) (BlI d) := by
    rw [disjoint_left]
    intro a ha hb
    unfold BlI at hb
    rw [mem_image] at hb
    obtain ⟨t, _, rfl⟩ := hb
    rcases mem_union.1 ha with h | h
    · unfold UcI at h
      rw [mem_image] at h
      obtain ⟨wl, _, hwl⟩ := h
      simp only [Sum.inl.injEq] at hwl
      have := cu_pos r wl.1 wl.2; have := bv_lt t; omega
    · unfold VeI at h
      rw [mem_image] at h
      obtain ⟨_, _, h⟩ := h
      cases h
  have hiB : (Sum.inl 0 : ℤ ⊕ ℤ) ∉ UcI n r ∪ VeI n E := by
    intro h
    rcases mem_union.1 h with h | h
    · unfold UcI at h
      rw [mem_image] at h
      obtain ⟨wl, _, hwl⟩ := h
      simp only [Sum.inl.injEq] at hwl
      have := cu_pos r wl.1 wl.2; omega
    · unfold VeI at h
      rw [mem_image] at h
      obtain ⟨_, _, h⟩ := h
      cases h
  have hiBl : (Sum.inl 0 : ℤ ⊕ ℤ) ∉ BlI d := by
    unfold BlI
    rw [mem_image]
    rintro ⟨t, _, h⟩
    simp only [Sum.inl.injEq] at h
    have := bv_lt t; omega
  unfold PpI
  rw [shap_blockers _ _ _ hdisj hiB hiBl, hcard]
  · simp only [BlI, card_image_of_injective _ (fun a b h => bv_injective (Sum.inl_injective h)),
      card_range]
    apply sum_congr rfl
    intro k _
    congr 1
    apply sum_congr rfl
    intro C hC
    have hC' := (mem_powersetCard.1 hC).1
    rw [nuI_insert_sub C (fun h => hiB (hC' h))]
    rfl
  · intro C hC hmeet
    have hCi : Sum.inl 0 ∉ C := fun h => by
      rcases mem_union.1 (hC h) with h' | h'
      · exact hiB h'
      · exact hiBl h'
    rw [nuI_insert_sub C hCi]
    rw [not_disjoint_iff] at hmeet
    obtain ⟨b, hbC, hbBl⟩ := hmeet
    unfold BlI at hbBl
    rw [mem_image] at hbBl
    obtain ⟨t, ht, rfl⟩ := hbBl
    rw [if_neg]
    rintro ⟨⟨e, he, hev⟩, h⟩
    exact h ⟨(bv t, ev n e), bv_mem_MI (mem_range.1 ht) he, hbC, hev⟩

end

end Problem
