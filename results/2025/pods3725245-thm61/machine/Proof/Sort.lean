import Spec
import CslibFrontier.Foundations.Data.List.EraseDupsBy

/-!
# Sorting facts by rank selection

`sortF l` removes duplicates and lists the facts in increasing lexicographic order, by selecting,
for each rank `i`, the fact with exactly `i` smaller facts. It computes `Spec.sortedFacts`.
-/

namespace Res

open Problem

/-- Strict lexicographic order on facts. -/
def ltB (f g : Fact) : Bool :=
  decide (f.1 < g.1) || (decide (f.1 = g.1) && (decide (f.2.1 < g.2.1) ||
    (decide (f.2.1 = g.2.1) && decide (f.2.2 < g.2.2))))

theorem ltB_irrefl (f : Fact) : ltB f f = false := by simp [ltB]

theorem ltB_trans {f g h : Fact} (h1 : ltB f g = true) (h2 : ltB g h = true) : ltB f h = true := by
  simp only [ltB, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at *
  omega

theorem ltB_total {f g : Fact} (h : f ≠ g) : ltB f g = true ∨ ltB g f = true := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨a', b', c'⟩ := g
  simp only [ne_eq, Prod.mk.injEq, not_and] at h
  simp only [ltB, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
  omega

theorem ltB_asymm {f g : Fact} (h : ltB f g = true) : ltB g f = false := by
  by_contra h'
  have := ltB_trans h (by simpa using h')
  rw [ltB_irrefl] at this
  exact Bool.false_ne_true this

theorem ltB_iff (f g : Fact) : ltB f g = true ↔ Spec.factLex f < Spec.factLex g := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨a', b', c'⟩ := g
  show _ ↔ (toLex (a, toLex (b, c)) : Lex (ℕ × Lex (ℕ × ℕ))) < toLex (a', toLex (b', c'))
  rw [Prod.Lex.toLex_lt_toLex]
  simp only [Prod.Lex.toLex_lt_toLex, ltB, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
    toLex_inj, Prod.mk.injEq]

/-- Two strictly sorted lists with the same elements are equal. -/
theorem eq_of_sorted : ∀ {l m : List Fact}, l.Pairwise (fun a b => ltB a b = true) →
    m.Pairwise (fun a b => ltB a b = true) → (∀ x, x ∈ l ↔ x ∈ m) → l = m
  | [], [], _, _, _ => rfl
  | [], b :: m, _, _, h => absurd ((h b).2 (by simp)) (by simp)
  | a :: l, [], _, _, h => absurd ((h a).1 (by simp)) (by simp)
  | a :: l, b :: m, hl, hm, h => by
    rw [List.pairwise_cons] at hl hm
    have hab : a = b := by
      by_contra hne
      have hb : b ∈ l := by
        rcases List.mem_cons.1 ((h b).2 (by simp)) with h1 | h1
        · exact absurd h1.symm hne
        · exact h1
      have ha : a ∈ m := by
        rcases List.mem_cons.1 ((h a).1 (by simp)) with h1 | h1
        · exact absurd h1 hne
        · exact h1
      have := ltB_asymm (hl.1 b hb)
      rw [hm.1 a ha] at this
      exact absurd this (by simp)
    subst hab
    congr 1
    apply eq_of_sorted hl.2 hm.2
    intro x
    have hx := h x
    simp only [List.mem_cons] at hx
    constructor
    · intro hxl
      have hne : x ≠ a := by
        rintro rfl; have := hl.1 x hxl; rw [ltB_irrefl] at this; exact Bool.false_ne_true this
      exact (hx.1 (Or.inr hxl)).resolve_left hne
    · intro hxm
      have hne : x ≠ a := by
        rintro rfl; have := hm.1 x hxm; rw [ltB_irrefl] at this; exact Bool.false_ne_true this
      exact (hx.2 (Or.inr hxm)).resolve_left hne

theorem sortedFacts_sorted (D : Finset Fact) :
    (Spec.sortedFacts D).Pairwise (fun a b => ltB a b = true) := by
  have hs := Finset.pairwise_sort (D.map Spec.factLex) (· ≤ ·)
  have hnd := Finset.sort_nodup (D.map Spec.factLex) (· ≤ ·)
  have hlt : ((D.map Spec.factLex).sort (· ≤ ·)).Pairwise (· < ·) := by
    refine (hs.and (List.nodup_iff_pairwise_ne.1 hnd)).imp ?_
    rintro x y ⟨h1, h2⟩
    exact lt_of_le_of_ne h1 h2
  unfold Spec.sortedFacts
  rw [List.pairwise_map]
  refine hlt.imp ?_
  intro x y hxy
  rw [ltB_iff]
  exact hxy

/-! ### Rank selection -/

/-- The number of facts of `d` smaller than `y`. -/
def rankOf (d : List Fact) (y : Fact) : ℕ := d.countP (fun z => ltB z y)

/-- The facts of `d` listed by increasing rank. -/
def rsel (d : List Fact) : List Fact :=
  (List.range d.length).map (fun i => (d.find? (fun y => rankOf d y == i)).getD (0, 0, 0))

/-- Remove duplicates and sort. -/
def sortF (l : List Fact) : List Fact := rsel (l.eraseDupsBy fun a b => decide (a = b))

theorem countP_lt_countP {p q : Fact → Bool} :
    ∀ {d : List Fact}, (∀ z ∈ d, p z = true → q z = true) → (∃ z ∈ d, q z = true ∧ p z = false) →
      d.countP p < d.countP q
  | [], _, ⟨_, hz, _⟩ => by simp at hz
  | a :: d, h, ⟨z, hz, hq, hp⟩ => by
    simp only [List.countP_cons]
    have hmono : d.countP p ≤ d.countP q :=
      List.countP_mono_left (fun x hx hpx => h x (by simp [hx]) hpx)
    rcases List.mem_cons.1 hz with rfl | hz
    · simp [hq, hp]; omega
    · have := countP_lt_countP (fun x hx hpx => h x (by simp [hx]) hpx) ⟨z, hz, hq, hp⟩
      have hpa : p a = true → q a = true := h a (by simp)
      split_ifs <;> simp_all <;> omega

theorem rank_lt_rank {d : List Fact} {y y' : Fact} (hy : y ∈ d) (h : ltB y y' = true) :
    rankOf d y < rankOf d y' :=
  countP_lt_countP (fun z _ hz => ltB_trans hz h) ⟨y, hy, h, ltB_irrefl y⟩

theorem rank_lt_length {d : List Fact} {y : Fact} (hy : y ∈ d) : rankOf d y < d.length := by
  have := countP_lt_countP (p := fun z => ltB z y) (q := fun _ => true) (d := d)
    (fun _ _ _ => rfl) ⟨y, hy, rfl, ltB_irrefl y⟩
  simpa [rankOf] using this

theorem rank_inj {d : List Fact} {y y' : Fact} (hy : y ∈ d) (hy' : y' ∈ d)
    (h : rankOf d y = rankOf d y') : y = y' := by
  by_contra hne
  rcases ltB_total hne with h1 | h1
  · have := rank_lt_rank hy h1; omega
  · have := rank_lt_rank hy' h1; omega

theorem rank_surj {d : List Fact} (hd : d.Nodup) {i : ℕ} (hi : i < d.length) :
    ∃ y ∈ d, rankOf d y = i := by
  classical
  have hinj : Set.InjOn (rankOf d) (d.toFinset : Set Fact) := by
    intro y hy y' hy' h
    exact rank_inj (List.mem_toFinset.1 hy) (List.mem_toFinset.1 hy') h
  have himg : d.toFinset.image (rankOf d) = Finset.range d.length := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hj
      exact Finset.mem_range.2 (rank_lt_length (List.mem_toFinset.1 hy))
    · rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hd, Finset.card_range]
  have : i ∈ d.toFinset.image (rankOf d) := by rw [himg]; exact Finset.mem_range.2 hi
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 this
  exact ⟨y, List.mem_toFinset.1 hy, rfl⟩

theorem rsel_get {d : List Fact} (hd : d.Nodup) {i : ℕ} (hi : i < d.length) :
    ∃ y ∈ d, rankOf d y = i ∧ (d.find? (fun y => rankOf d y == i)).getD (0, 0, 0) = y := by
  obtain ⟨y, hy, hr⟩ := rank_surj hd hi
  refine ⟨y, hy, hr, ?_⟩
  cases hf : d.find? (fun y => rankOf d y == i) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp [hr]) (hf y hy)
  | some y' =>
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    simp only [beq_iff_eq] at h1
    simp only [Option.getD_some]
    exact rank_inj h2 hy (h1.trans hr.symm)

theorem rsel_spec {d : List Fact} (hd : d.Nodup) :
    (rsel d).Pairwise (fun a b => ltB a b = true) ∧ ∀ x, x ∈ rsel d ↔ x ∈ d := by
  constructor
  · unfold rsel
    rw [List.pairwise_map]
    refine (List.pairwise_lt_range (n := d.length)).imp_of_mem ?_
    intro i j hi hj hij
    rw [List.mem_range] at hi hj
    obtain ⟨y, hy, hr, hye⟩ := rsel_get hd hi
    obtain ⟨y', hy', hr', hye'⟩ := rsel_get hd hj
    rw [hye, hye']
    have hne : y ≠ y' := by rintro rfl; omega
    rcases ltB_total hne with h | h
    · exact h
    · have := rank_lt_rank hy' h; omega
  · intro x
    unfold rsel
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨y, hy, -, hye⟩ := rsel_get hd hi
      rw [hye]; exact hy
    · intro hx
      have hi := rank_lt_length hx
      obtain ⟨y, hy, hr, hye⟩ := rsel_get hd hi
      exact ⟨_, hi, hye.trans (rank_inj hy hx hr)⟩

/-- **Sorting computes the encoding order.** -/
theorem sortF_eq (l : List Fact) : sortF l = Spec.sortedFacts l.toFinset := by
  have hnd : (l.eraseDupsBy fun a b => decide (a = b)).Nodup := List.nodup_eraseDupsBy_eq l
  obtain ⟨h1, h2⟩ := rsel_spec hnd
  unfold sortF
  apply eq_of_sorted h1 (sortedFacts_sorted _)
  intro x
  rw [h2, List.mem_eraseDupsBy_eq, Spec.mem_sortedFacts, List.mem_toFinset]

end Res
