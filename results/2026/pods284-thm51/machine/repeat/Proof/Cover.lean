import Proof.CaseII
import Proof.Perm

/-!
# The set-cover gadget of case II

Elements: `ρ` copies `el w l` of each block `w ≤ 2n` (blocks `w < 2n` are the vertices of the
bipartite graph of the table, block `2n` is the star block) and `P` padding elements `padv j`.
Sets: an edge `e` (value `ev n e ≥ 2`) contains the copies of its two vertices; the distinguished
set `1` and the `d` blocking sets `-1 - t` contain the copies of the star block; the padding set
`0` contains the padding elements.
-/

open Finset

namespace Problem

/-- The value of an edge. -/
def ev (n : ℕ) (e : ℕ × ℕ) : ℤ := ((e.1 * n + e.2 : ℕ) : ℤ) + 2

/-- The value of a blocking set. -/
def bv (t : ℕ) : ℤ := -1 - (t : ℤ)

/-- The membership pairs. -/
def memb (n : ℕ) (E : Finset (ℕ × ℕ)) (ρ d P : ℕ) (el : ℕ → ℕ → ℤ) (padv : ℕ → ℤ) :
    Finset (ℤ × ℤ) :=
  E.biUnion (fun e => (({e.1, n + e.2} : Finset ℕ) ×ˢ range ρ).image fun wl => (el wl.1 wl.2, ev n e))
    ∪ (range ρ).image (fun l => (el (2 * n) l, 1))
    ∪ (range d ×ˢ range ρ).image (fun tl => (el (2 * n) tl.2, bv tl.1))
    ∪ (range P).image (fun j => (padv j, 0))

/-- The endogenous sets: the edges, the distinguished set and the blocking sets. -/
def setsP (n : ℕ) (E : Finset (ℕ × ℕ)) (d : ℕ) : Finset ℤ :=
  insert 1 (E.image (ev n) ∪ (range d).image bv)

/-- The blocks covered by the sets `W`. -/
def blocks (n : ℕ) (E : Finset (ℕ × ℕ)) (d : ℕ) (W : Finset ℤ) : Finset ℕ :=
  vset n (E.filter fun e => ev n e ∈ W) ∪
    if (1 ∈ W ∨ ∃ t < d, bv t ∈ W) then {2 * n} else ∅

theorem ev_ge (n : ℕ) (e : ℕ × ℕ) : 2 ≤ ev n e := by unfold ev; omega

theorem bv_lt (t : ℕ) : bv t < 0 := by unfold bv; omega

theorem ev_injOn {n : ℕ} {E : Finset (ℕ × ℕ)} (hE : ∀ e ∈ E, e.2 < n) : Set.InjOn (ev n) E := by
  intro e he f hf h
  have he2 := hE e he
  have hf2 := hE f hf
  unfold ev at h
  have h' : e.1 * n + e.2 = f.1 * n + f.2 := by omega
  have h1 : e.2 = f.2 := by
    have := congrArg (· % n) h'
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt he2, Nat.mod_eq_of_lt hf2] at this
    exact this
  have h2 : e.1 = f.1 := by
    rw [h1] at h'
    have : e.1 * n = f.1 * n := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  exact Prod.ext h2 h1

theorem bv_injective : Function.Injective bv := by
  intro s t h; unfold bv at h; omega

section
variable {n : ℕ} {E : Finset (ℕ × ℕ)} {ρ d P : ℕ} {el : ℕ → ℕ → ℤ} {padv : ℕ → ℤ}

theorem mem_memb (u v : ℤ) : (u, v) ∈ memb n E ρ d P el padv ↔
    (∃ a b, (a, b) ∈ E ∧ ∃ w, (w = a ∨ w = n + b) ∧ ∃ l < ρ, u = el w l ∧ v = ev n (a, b)) ∨
    (∃ l < ρ, u = el (2 * n) l ∧ v = 1) ∨
    (∃ t < d, ∃ l < ρ, u = el (2 * n) l ∧ v = bv t) ∨
    (∃ j < P, u = padv j ∧ v = 0) := by
  unfold memb
  simp only [mem_union, mem_biUnion, mem_image, mem_product, mem_range, mem_insert, mem_singleton,
    Prod.mk.injEq, Prod.exists]
  constructor
  · rintro (((⟨a, b, he, w, l, ⟨hw, hl⟩, rfl, rfl⟩ | ⟨l, hl, rfl, rfl⟩) |
      ⟨t, l, ⟨ht, hl⟩, rfl, rfl⟩) | ⟨j, hj, rfl, rfl⟩)
    · exact Or.inl ⟨a, b, he, w, hw, l, hl, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨l, hl, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨t, ht, l, hl, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j, hj, rfl, rfl⟩))
  · rintro (⟨a, b, he, w, hw, l, hl, rfl, rfl⟩ | ⟨l, hl, rfl, rfl⟩ | ⟨t, ht, l, hl, rfl, rfl⟩ |
      ⟨j, hj, rfl, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨a, b, he, w, l, ⟨hw, hl⟩, rfl, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨l, hl, rfl, rfl⟩))
    · exact Or.inl (Or.inr ⟨t, l, ⟨ht, hl⟩, rfl, rfl⟩)
    · exact Or.inr ⟨j, hj, rfl, rfl⟩

theorem mem_blocks (W : Finset ℤ) (w : ℕ) : w ∈ blocks n E d W ↔
    (∃ e ∈ E, ev n e ∈ W ∧ (w = e.1 ∨ w = n + e.2)) ∨
      (w = 2 * n ∧ (1 ∈ W ∨ ∃ t < d, bv t ∈ W)) := by
  unfold blocks vset
  rw [mem_union, mem_biUnion]
  simp only [mem_filter, mem_insert, mem_singleton]
  split_ifs with h
  · simp only [mem_singleton]
    constructor
    · rintro (⟨e, ⟨he, hev⟩, hw⟩ | hw)
      · exact Or.inl ⟨e, he, hev, hw⟩
      · exact Or.inr ⟨hw, h⟩
    · rintro (⟨e, he, hev, hw⟩ | ⟨hw, _⟩)
      · exact Or.inl ⟨e, ⟨he, hev⟩, hw⟩
      · exact Or.inr hw
  · simp only [notMem_empty, or_false]
    constructor
    · rintro ⟨e, ⟨he, hev⟩, hw⟩; exact Or.inl ⟨e, he, hev, hw⟩
    · rintro (⟨e, he, hev, hw⟩ | ⟨_, h'⟩)
      · exact ⟨e, ⟨he, hev⟩, hw⟩
      · exact absurd h' h

/-- The covered elements of a set of sets containing the padding set. -/
theorem covered_memb (W : Finset ℤ) :
    covered (memb n E ρ d P el padv) (W ∪ {0}) =
      (blocks n E d W ×ˢ range ρ).image (fun wl => el wl.1 wl.2) ∪ (range P).image padv := by
  ext u
  unfold covered
  simp only [mem_image, mem_filter, mem_union, mem_product, mem_range, mem_singleton, Prod.exists]
  constructor
  · rintro ⟨u', v, ⟨hm, hv⟩, rfl⟩
    rw [mem_memb] at hm
    rcases hm with ⟨a, b, he, w, hw, l, hl, rfl, rfl⟩ | ⟨l, hl, rfl, rfl⟩ |
      ⟨t, ht, l, hl, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
    · have hev : ev n (a, b) ∈ W := by
        rcases hv with hv | hv
        · exact hv
        · have := ev_ge n (a, b); omega
      exact Or.inl ⟨w, l, ⟨(mem_blocks W w).2 (Or.inl ⟨(a, b), he, hev, hw⟩), hl⟩, rfl⟩
    · have : (1 : ℤ) ∈ W := by rcases hv with hv | hv; exact hv; omega
      exact Or.inl ⟨2 * n, l, ⟨(mem_blocks W _).2 (Or.inr ⟨rfl, Or.inl this⟩), hl⟩, rfl⟩
    · have : bv t ∈ W := by rcases hv with hv | hv; exact hv; have := bv_lt t; omega
      exact Or.inl ⟨2 * n, l, ⟨(mem_blocks W _).2 (Or.inr ⟨rfl, Or.inr ⟨t, ht, this⟩⟩), hl⟩, rfl⟩
    · exact Or.inr ⟨j, hj, rfl⟩
  · rintro (⟨w, l, ⟨hw, hl⟩, rfl⟩ | ⟨j, hj, rfl⟩)
    · rw [mem_blocks] at hw
      rcases hw with ⟨e, he, hev, hw⟩ | ⟨rfl, h1 | ⟨t, ht, hbt⟩⟩
      · exact ⟨el w l, ev n e, ⟨(mem_memb _ _).2 (Or.inl ⟨e.1, e.2, he, w, hw, l, hl, rfl, rfl⟩),
          Or.inl hev⟩, rfl⟩
      · exact ⟨el (2 * n) l, 1, ⟨(mem_memb _ _).2 (Or.inr (Or.inl ⟨l, hl, rfl, rfl⟩)),
          Or.inl h1⟩, rfl⟩
      · exact ⟨el (2 * n) l, bv t, ⟨(mem_memb _ _).2 (Or.inr (Or.inr (Or.inl
          ⟨t, ht, l, hl, rfl, rfl⟩))), Or.inl hbt⟩, rfl⟩
    · exact ⟨padv j, 0, ⟨(mem_memb _ _).2 (Or.inr (Or.inr (Or.inr ⟨j, hj, rfl, rfl⟩))),
        Or.inr rfl⟩, rfl⟩

theorem blocks_subset (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (W : Finset ℤ) :
    blocks n E d W ⊆ range (2 * n + 1) := by
  intro w hw
  rw [mem_blocks] at hw
  rw [mem_range]
  rcases hw with ⟨e, he, _, hw⟩ | ⟨rfl, _⟩
  · have := hE e he; omega
  · omega

end

end Problem

namespace Problem

open Finset

theorem filter_ev_image {n : ℕ} {E : Finset (ℕ × ℕ)} (hE : ∀ e ∈ E, e.2 < n) {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ E) : E.filter (fun e => ev n e ∈ S.image (ev n)) = S := by
  ext e
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨he, f, hf, hfe⟩
    rw [ev_injOn hE (hS hf) he hfe] at hf
    exact hf
  · intro he
    exact ⟨hS he, e, he, rfl⟩

theorem blocks_image {n : ℕ} {E : Finset (ℕ × ℕ)} (hE : ∀ e ∈ E, e.2 < n) (d : ℕ)
    {S : Finset (ℕ × ℕ)} (hS : S ⊆ E) : blocks n E d (S.image (ev n)) = vset n S := by
  unfold blocks
  rw [filter_ev_image hE hS, if_neg]
  · simp
  · rintro (h | ⟨t, _, h⟩)
    · rw [mem_image] at h
      obtain ⟨e, _, he⟩ := h
      have := ev_ge n e; omega
    · rw [mem_image] at h
      obtain ⟨e, _, he⟩ := h
      have := ev_ge n e; have := bv_lt t; omega

theorem blocks_insert_image {n : ℕ} {E : Finset (ℕ × ℕ)} (hE : ∀ e ∈ E, e.2 < n) (d : ℕ)
    {S : Finset (ℕ × ℕ)} (hS : S ⊆ E) :
    blocks n E d (insert 1 (S.image (ev n))) = insert (2 * n) (vset n S) := by
  unfold blocks
  have : E.filter (fun e => ev n e ∈ insert 1 (S.image (ev n))) =
      E.filter (fun e => ev n e ∈ S.image (ev n)) := by
    apply filter_congr
    intro e _
    rw [mem_insert]
    have := ev_ge n e
    constructor
    · rintro (h | h); · omega
      exact h
    · intro h; exact Or.inr h
  rw [this, filter_ev_image hE hS, if_pos (Or.inl (mem_insert_self _ _))]
  ext w; simp

/-- **The cover game with blocking sets.** -/
theorem shap_cover (n : ℕ) (E : Finset (ℕ × ℕ)) (hE : ∀ e ∈ E, e.2 < n) (d : ℕ)
    (φ : Finset ℕ → ℚ) :
    shap (setsP n E d) 1 (fun W => φ (blocks n E d W)) =
      ∑ k ∈ range (E.card + 1), shapCoeff k (E.card + d + 1) *
        ∑ S ∈ E.powersetCard k, (φ (insert (2 * n) (vset n S)) - φ (vset n S)) := by
  have hdisj : Disjoint (E.image (ev n)) ((range d).image bv) := by
    rw [disjoint_left]
    intro v hv hv'
    rw [mem_image] at hv hv'
    obtain ⟨e, _, rfl⟩ := hv
    obtain ⟨t, _, ht⟩ := hv'
    have := ev_ge n e; have := bv_lt t; omega
  have h1B : (1 : ℤ) ∉ E.image (ev n) := by
    rw [mem_image]; rintro ⟨e, _, he⟩; have := ev_ge n e; omega
  have h1Bl : (1 : ℤ) ∉ (range d).image bv := by
    rw [mem_image]; rintro ⟨t, _, ht⟩; have := bv_lt t; omega
  unfold setsP
  rw [shap_blockers _ _ 1 hdisj h1B h1Bl]
  · rw [card_image_of_injOn (ev_injOn hE), card_image_of_injective _ bv_injective, card_range]
    apply sum_congr rfl
    intro k _
    congr 1
    have hpc : (E.image (ev n)).powersetCard k = (E.powersetCard k).image (·.image (ev n)) := by
      ext C
      rw [mem_powersetCard, mem_image]
      constructor
      · rintro ⟨hC, hk⟩
        obtain ⟨S, hS, rfl⟩ := subset_image_iff.1 hC
        refine ⟨S, mem_powersetCard.2 ⟨hS, ?_⟩, rfl⟩
        rwa [card_image_of_injOn ((ev_injOn hE).mono hS)] at hk
      · rintro ⟨S, hS, rfl⟩
        rw [mem_powersetCard] at hS
        exact ⟨image_subset_image hS.1, by rw [card_image_of_injOn ((ev_injOn hE).mono hS.1), hS.2]⟩
    rw [hpc, sum_image]
    · apply sum_congr rfl
      intro S hS
      rw [mem_powersetCard] at hS
      rw [blocks_image hE d hS.1, blocks_insert_image hE d hS.1]
    · intro S hS T hT h
      rw [mem_coe, mem_powersetCard] at hS hT
      exact image_injOn_powerset_of_injOn (ev_injOn hE) (mem_powerset.2 hS.1)
        (mem_powerset.2 hT.1) h
  · intro C hC hmeet
    rw [not_disjoint_iff] at hmeet
    obtain ⟨v, hvC, hvBl⟩ := hmeet
    rw [mem_image] at hvBl
    obtain ⟨t, ht, rfl⟩ := hvBl
    have : blocks n E d (insert 1 C) = blocks n E d C := by
      unfold blocks
      have hf : E.filter (fun e => ev n e ∈ insert 1 C) = E.filter (fun e => ev n e ∈ C) := by
        apply filter_congr
        intro e _
        rw [mem_insert]
        have := ev_ge n e
        constructor
        · rintro (h | h); · omega
          exact h
        · intro h; exact Or.inr h
      rw [hf, if_pos (Or.inl (mem_insert_self _ _)),
        if_pos (Or.inr ⟨t, mem_range.1 ht, hvC⟩)]
    show φ (blocks n E d (insert 1 C)) - φ (blocks n E d C) = 0
    rw [this, sub_self]

end Problem
