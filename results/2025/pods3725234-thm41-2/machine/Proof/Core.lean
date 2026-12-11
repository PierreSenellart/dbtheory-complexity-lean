import Problem

/-!
# The combinatorial core of the reduction

Points are indicator vectors of sets of coordinates. A finite set `P` of "slot" coordinates is
given, and every slot `p ∈ P` carries an edge `{α p, β p}` of two distinct non-slot coordinates.
The negative examples are the indicators of `{p, α p, β p}` and the positive examples those of
`{p, α p}` and `{p, β p}`. If every edge carries at least `r + 1` slots, then for `k = 2r + 1` a
set `X` of coordinates is a sufficient reason for the zero vector exactly when it meets every edge.
-/

namespace Proof

open Finset Problem

section General

variable {α : Type*} [DecidableEq α]

/-- Every large enough finite set has `k` elements that are at most as far as all the others. -/
theorem exists_nearest (S : Finset α) (d : α → ℕ) :
    ∀ k, k ≤ S.card → ∃ T ⊆ S, T.card = k ∧ ∀ y ∈ T, ∀ w ∈ S \ T, d y ≤ d w := by
  intro k
  induction k with
  | zero => intro _; exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨T, hTS, hTc, hT⟩ := ih (by omega)
    have hne : (S \ T).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hTS]; omega
    obtain ⟨w, hw, hwmin⟩ := exists_min_image (S \ T) d hne
    have hwT : w ∉ T := (mem_sdiff.1 hw).2
    refine ⟨insert w T, insert_subset (mem_sdiff.1 hw).1 hTS, by rw [card_insert_of_notMem hwT, hTc],
      ?_⟩
    intro y hy w' hw'
    have hw'T : w' ∈ S \ T := by
      rw [mem_sdiff] at hw' ⊢
      exact ⟨hw'.1, fun h => hw'.2 (mem_insert_of_mem h)⟩
    rcases mem_insert.1 hy with rfl | hy
    · exact hwmin w' hw'T
    · exact hT y hy w' hw'T

end General

variable {N : ℕ}

/-- The indicator vector of a set of coordinates. -/
def ind (A : Finset (Fin N)) : Fin N → Bool := fun i => decide (i ∈ A)

/-- The support of a vector. -/
def supp (z : Fin N → Bool) : Finset (Fin N) := univ.filter fun i => z i = true

theorem ind_supp (z : Fin N → Bool) : ind (supp z) = z := by
  funext i; simp [ind, supp]

theorem ind_injective : Function.Injective (ind (N := N)) := by
  intro A B h
  ext i
  have := congrFun h i
  simpa [ind] using this

theorem dist_ind (z : Fin N → Bool) (A : Finset (Fin N)) :
    Problem.dist z (ind A) = (symmDiff (supp z) A).card := by
  unfold Problem.dist
  congr 1
  ext i
  rw [Finset.mem_filter, Finset.mem_symmDiff]
  simp only [Finset.mem_univ, true_and, ind, supp, Finset.mem_filter]
  cases z i <;> by_cases h : i ∈ A <;> simp [h]

theorem dist_ind_erase (Z A : Finset (Fin N)) {c : Fin N} (hcA : c ∈ A) (hcZ : c ∉ Z) :
    (symmDiff Z A).card = (symmDiff Z (A.erase c)).card + 1 := by
  have h : symmDiff Z A = insert c (symmDiff Z (A.erase c)) := by
    ext i
    simp only [Finset.mem_symmDiff, mem_insert, mem_erase]
    by_cases hi : i = c
    · subst hi; simp [hcA, hcZ]
    · simp [hi]
  rw [h, card_insert_of_notMem]
  simp [Finset.mem_symmDiff, hcZ]

theorem two_le_card_of {s : Finset (Fin N)} {a b : Fin N} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    2 ≤ s.card := by
  have : ({a, b} : Finset (Fin N)) ⊆ s := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have h2 := card_le_card this
  rwa [card_pair hab] at h2

theorem two_le_pair {a b q γ : Fin N} (hqa : q ≠ a) (hqb : q ≠ b) (hab : a ≠ b) :
    2 ≤ (symmDiff ({a, b} : Finset (Fin N)) {q, γ}).card := by
  by_cases h : γ = a
  · subst h
    refine two_le_card_of (a := q) (b := b) ?_ ?_ hqb
    · simp [Finset.mem_symmDiff, hqa, hqb]
    · simp [Finset.mem_symmDiff, Ne.symm hqb, Ne.symm hab]
  · refine two_le_card_of (a := q) (b := a) ?_ ?_ hqa
    · simp [Finset.mem_symmDiff, hqa, hqb]
    · simp [Finset.mem_symmDiff, Ne.symm hqa, Ne.symm h]

/-- The slot structure. -/
structure Slots (N : ℕ) (r : ℕ) where
  P : Finset (Fin N)
  α : Fin N → Fin N
  β : Fin N → Fin N
  hα : ∀ p ∈ P, α p ∉ P
  hβ : ∀ p ∈ P, β p ∉ P
  hαβ : ∀ p ∈ P, α p ≠ β p
  hmult : ∀ p ∈ P, r + 1 ≤ (P.filter fun q => α q = α p ∧ β q = β p).card
  hne : P.Nonempty

namespace Slots

variable {r : ℕ} (s : Slots N r)

def negs : Finset (Fin N → Bool) := s.P.image fun p => ind {p, s.α p, s.β p}

def poss : Finset (Fin N → Bool) :=
  s.P.image (fun p => ind {p, s.α p}) ∪ s.P.image (fun p => ind {p, s.β p})

theorem mem_triple_P {p q : Fin N} (hp : p ∈ s.P) (hq : q ∈ s.P)
    (h : q ∈ ({p, s.α p, s.β p} : Finset (Fin N))) : q = p := by
  simp only [mem_insert, mem_singleton] at h
  rcases h with h | h | h
  · exact h
  · exact absurd (h ▸ hq) (s.hα p hp)
  · exact absurd (h ▸ hq) (s.hβ p hp)

theorem mem_pair_P {p q c : Fin N} (_hp : p ∈ s.P) (hq : q ∈ s.P) (hc : c ∉ s.P)
    (h : q ∈ ({p, c} : Finset (Fin N))) : q = p := by
  simp only [mem_insert, mem_singleton] at h
  rcases h with h | h
  · exact h
  · exact absurd (h ▸ hq) hc

theorem neg_not_pos : ∀ y ∈ s.negs, y ∉ s.poss := by

  intro y hy hy'
  simp only [negs, poss, mem_image, mem_union] at hy hy'
  obtain ⟨p, hp, rfl⟩ := hy
  have h3 : ({p, s.α p, s.β p} : Finset (Fin N)).card = 3 := by
    have h1 : p ≠ s.α p := fun h => s.hα p hp (h ▸ hp)
    have h2 : p ≠ s.β p := fun h => s.hβ p hp (h ▸ hp)
    rw [card_insert_of_notMem (by simp [h1, h2]), card_pair (s.hαβ p hp)]
  rcases hy' with ⟨q, hq, he⟩ | ⟨q, hq, he⟩
  · have := ind_injective he
    have h2 : ({q, s.α q} : Finset (Fin N)).card ≤ 2 := card_le_two
    rw [← this] at h3; omega
  · have := ind_injective he
    have h2 : ({q, s.β q} : Finset (Fin N)).card ≤ 2 := card_le_two
    rw [← this] at h3; omega

theorem card_P : r + 1 ≤ s.P.card := by
  obtain ⟨p, hp⟩ := s.hne
  exact (s.hmult p hp).trans (card_le_card (filter_subset _ _))

theorem card_negs : s.negs.card = s.P.card := by
  apply card_image_of_injOn
  intro p hp q hq h
  have := ind_injective h
  exact (s.mem_triple_P hp hq (by rw [this]; simp)).symm

theorem card_poss : s.P.card ≤ s.poss.card := by
  calc s.P.card = (s.P.image fun p => ind {p, s.α p}).card := by
        symm
        apply card_image_of_injOn
        intro p hp q hq h
        have := ind_injective h
        exact (s.mem_pair_P hp hq (s.hα p hp) (by rw [this]; simp)).symm
    _ ≤ s.poss.card := card_le_card subset_union_left

theorem card_union : 2 * r + 1 ≤ (s.poss ∪ s.negs).card := by
  have hd : Disjoint s.poss s.negs := by
    rw [disjoint_left]; intro y h1 h2; exact s.neg_not_pos y h2 h1
  rw [card_union_of_disjoint hd, card_negs]
  have := s.card_P
  have := s.card_poss
  omega

/-- Forward direction: if the support of `z` contains no edge, `z` is classified positive. -/
theorem knnPos_of (z : Fin N → Bool) (hz : ∀ p ∈ s.P, z (s.α p) = false ∨ z (s.β p) = false) :
    knnPos (2 * r + 1) s.poss s.negs z := by
  obtain ⟨T, hTS, hTc, hT⟩ := exists_nearest (s.poss ∪ s.negs) (dist z) (2 * r + 1) s.card_union
  refine ⟨T, hTS, hTc, ?_, fun y hy w hw => hT y hy w hw⟩
  by_contra hmaj
  -- the slots whose negative example lies in `T`
  set Pn := s.P.filter fun p => ind {p, s.α p, s.β p} ∈ T with hPn
  have hTsplit : (T.filter fun y => y ∈ s.poss).card + (T.filter fun y => y ∉ s.poss).card =
      2 * r + 1 := by rw [card_filter_add_card_filter_not, hTc]
  have hneg : (T.filter fun y => y ∉ s.poss).card ≤ Pn.card := by
    have : (T.filter fun y => y ∉ s.poss) ⊆ Pn.image fun p => ind {p, s.α p, s.β p} := by
      intro y hy
      rw [mem_filter] at hy
      have hy' : y ∈ s.negs := by
        rcases mem_union.1 (hTS hy.1) with h | h
        · exact absurd h hy.2
        · exact h
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hy'
      exact mem_image.2 ⟨p, mem_filter.2 ⟨hp, hy.1⟩, rfl⟩
    exact (card_le_card this).trans card_image_le
  -- the partner of a slot
  let φ : Fin N → (Fin N → Bool) := fun p =>
    if z (s.α p) = false then ind {p, s.β p} else ind {p, s.α p}
  have hφpos : ∀ p ∈ s.P, φ p ∈ s.poss := by
    intro p hp
    simp only [φ, poss]
    split_ifs
    · exact mem_union_right _ (mem_image_of_mem _ hp)
    · exact mem_union_left _ (mem_image_of_mem _ hp)
  have hφlt : ∀ p ∈ s.P, dist z (φ p) < dist z (ind {p, s.α p, s.β p}) := by
    intro p hp
    have hpa : p ≠ s.α p := fun h => s.hα p hp (h ▸ hp)
    have hpb : p ≠ s.β p := fun h => s.hβ p hp (h ▸ hp)
    have hab := s.hαβ p hp
    simp only [φ]
    split_ifs with h
    · rw [dist_ind, dist_ind, dist_ind_erase (supp z) ({p, s.α p, s.β p}) (c := s.α p) (by simp) (by simp [supp, h])]
      have : ({p, s.α p, s.β p} : Finset (Fin N)).erase (s.α p) = {p, s.β p} := by
        ext i; simp only [mem_erase, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h1, h2 | h2 | h2⟩ <;> [exact Or.inl h2; exact absurd h2 h1; exact Or.inr h2]
        · rintro (h2 | h2) <;> subst h2 <;> [exact ⟨hpa, Or.inl rfl⟩;
            exact ⟨fun h => hab h.symm, Or.inr (Or.inr rfl)⟩]
      rw [this]; omega
    · have h' : z (s.β p) = false := (hz p hp).resolve_left h
      rw [dist_ind, dist_ind, dist_ind_erase (supp z) ({p, s.α p, s.β p}) (c := s.β p) (by simp) (by simp [supp, h'])]
      have : ({p, s.α p, s.β p} : Finset (Fin N)).erase (s.β p) = {p, s.α p} := by
        ext i; simp only [mem_erase, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h1, h2 | h2 | h2⟩ <;> [exact Or.inl h2; exact Or.inr h2; exact absurd h2 h1]
        · rintro (h2 | h2) <;> subst h2 <;> [exact ⟨hpb, Or.inl rfl⟩;
            exact ⟨hab, Or.inr (Or.inl rfl)⟩]
      rw [this]; omega
  have hφinj : Set.InjOn φ s.P := by
    intro p hp q hq h
    have key : ∀ p ∈ s.P, ∀ q ∈ s.P, ∀ c d : Fin N, c ∉ s.P →
        ind {p, c} = φ q → q = p := by
      intro p hp q hq c d hc he
      simp only [φ] at he
      split_ifs at he
      · have := ind_injective he
        exact s.mem_pair_P hp hq hc (by rw [this]; simp)
      · have := ind_injective he
        exact s.mem_pair_P hp hq hc (by rw [this]; simp)
    have hp' : p ∈ s.P := Finset.mem_coe.1 hp
    have hq' : q ∈ s.P := Finset.mem_coe.1 hq
    by_cases hz' : z (s.α p) = false
    · have e : ind {p, s.β p} = φ q := by rw [← h]; simp [φ, hz']
      exact (key p hp' q hq' _ p (s.hβ p hp') e).symm
    · have e : ind {p, s.α p} = φ q := by rw [← h]; simp [φ, hz']
      exact (key p hp' q hq' _ p (s.hα p hp') e).symm
  have hpos : Pn.card ≤ (T.filter fun y => y ∈ s.poss).card := by
    apply card_le_card_of_injOn φ
    · intro p hp
      rw [coe_filter] at hp
      obtain ⟨hp, hpT⟩ := hp
      rw [coe_filter]
      refine ⟨?_, hφpos p hp⟩
      by_contra hφT
      have := hT _ hpT (φ p) (mem_sdiff.2 ⟨mem_union_left _ (hφpos p hp), hφT⟩)
      have := hφlt p hp
      omega
    · exact hφinj.mono (by intro p hp; rw [coe_filter] at hp; exact hp.1)
  omega

/-- Backward direction: the indicator of an edge is classified negative. -/
theorem not_knnPos_edge {p₀ : Fin N} (hp₀ : p₀ ∈ s.P) :
    ¬ knnPos (2 * r + 1) s.poss s.negs (ind {s.α p₀, s.β p₀}) := by
  set Z : Finset (Fin N) := {s.α p₀, s.β p₀} with hZ
  set Q := s.P.filter fun q => ({s.α q, s.β q} : Finset (Fin N)) = Z
  set N1 := Q.image fun q => ind {q, s.α q, s.β q}
  have hsuppZ : supp (ind Z) = Z := by ext i; simp [supp, ind]
  have hN1card : r + 1 ≤ N1.card := by
    rw [card_image_of_injOn]
    · refine (s.hmult p₀ hp₀).trans (card_le_card ?_)
      intro q hq
      simp only [Q, mem_filter] at hq ⊢
      refine ⟨hq.1, ?_⟩
      rw [hq.2.1, hq.2.2]
    · intro p hp q hq h
      have := ind_injective h
      exact (s.mem_triple_P (mem_filter.1 hp).1 (mem_filter.1 hq).1 (by rw [this]; simp)).symm
  have hN1neg : N1 ⊆ s.negs := image_subset_image (filter_subset _ _)
  have hα0 := s.hα p₀ hp₀
  have hβ0 := s.hβ p₀ hp₀
  have hab0 := s.hαβ p₀ hp₀
  have hnotZ : ∀ q ∈ s.P, q ∉ Z := by
    intro q hq h
    simp only [hZ, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl
    · exact hα0 hq
    · exact hβ0 hq
  have hclose : ∀ y ∈ N1, dist (ind Z) y ≤ 1 := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
    rw [mem_filter] at hq
    rw [dist_ind, hsuppZ]
    have : ({q, s.α q, s.β q} : Finset (Fin N)) = insert q Z := by rw [← hq.2]
    rw [this]
    have : symmDiff Z (insert q Z) = {q} := by
      ext i
      simp only [Finset.mem_symmDiff, mem_insert, mem_singleton]
      by_cases hi : i = q
      · subst hi; simp [hnotZ i hq.1]
      · simp [hi]
    rw [this, card_singleton]
  have hfar : ∀ y ∈ s.poss ∪ s.negs, y ∉ N1 → 2 ≤ dist (ind Z) y := by
    intro y hy hyN
    rw [mem_union] at hy
    rcases hy with hy | hy
    · simp only [poss, mem_union, mem_image] at hy
      rcases hy with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · rw [dist_ind, hsuppZ]
        exact two_le_pair (fun h => hα0 (h ▸ hq)) (fun h => hβ0 (h ▸ hq)) hab0
      · rw [dist_ind, hsuppZ]
        exact two_le_pair (fun h => hα0 (h ▸ hq)) (fun h => hβ0 (h ▸ hq)) hab0
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
      have hqQ : ({s.α q, s.β q} : Finset (Fin N)) ≠ Z := by
        intro h; exact hyN (mem_image.2 ⟨q, mem_filter.2 ⟨hq, h⟩, rfl⟩)
      rw [dist_ind, hsuppZ]
      have hqZ := hnotZ q hq
      have hq1 : q ∈ symmDiff Z {q, s.α q, s.β q} := by simp [Finset.mem_symmDiff, hqZ]
      -- some vertex coordinate is in exactly one of the two edges
      have : ∃ c, c ∉ s.P ∧ c ∈ symmDiff Z {q, s.α q, s.β q} := by
        by_contra hc
        push Not at hc
        apply hqQ
        ext c
        by_cases hcP : c ∈ s.P
        · constructor
          · intro h; simp only [mem_insert, mem_singleton] at h
            rcases h with rfl | rfl
            · exact absurd hcP (s.hα q hq)
            · exact absurd hcP (s.hβ q hq)
          · intro h; exact absurd h (hnotZ c hcP)
        · have := hc c hcP
          simp only [Finset.mem_symmDiff, not_or, not_and, not_not] at this
          have hcq : c ≠ q := fun h => hcP (h ▸ hq)
          constructor
          · intro h
            have := this.2
            simp only [mem_insert, mem_singleton] at h this
            rcases h with rfl | rfl <;> simp_all
          · intro h
            have := this.1 h
            simp only [mem_insert, mem_singleton] at this ⊢
            rcases this with h' | h' | h'
            · exact absurd h' hcq
            · exact Or.inl h'
            · exact Or.inr h'
      obtain ⟨c, hcP, hc⟩ := this
      exact two_le_card_of hq1 hc (fun h => hcP (h ▸ hq))
  rintro ⟨T, hTS, hTc, hmaj, hT⟩
  have hN1pos : ∀ y ∈ N1, y ∉ s.poss := fun y hy => s.neg_not_pos y (hN1neg hy)
  by_cases hout : ∃ y ∈ T, y ∉ N1
  · obtain ⟨y, hyT, hyN⟩ := hout
    have hyfar := hfar y (hTS hyT) hyN
    have hsub : N1 ⊆ T := by
      intro w hw
      by_contra hwT
      have := hT y hyT w (mem_sdiff.2 ⟨mem_union_right _ (hN1neg hw), hwT⟩)
      have := hclose w hw
      omega
    have : (T.filter fun y => y ∈ s.poss) ⊆ T \ N1 := by
      intro w hw
      rw [mem_filter] at hw
      exact mem_sdiff.2 ⟨hw.1, fun h => hN1pos w h hw.2⟩
    have := card_le_card this
    rw [card_sdiff_of_subset hsub, hTc] at this
    omega
  · push Not at hout
    have : (T.filter fun y => y ∈ s.poss) = ∅ := by
      apply filter_eq_empty_iff.2
      intro w hw
      exact hN1pos w (hout w hw)
    rw [this, card_empty] at hmaj
    omega

/-- **Core theorem.** A set of coordinates is a sufficient reason for the zero vector exactly
when it meets every edge. -/
theorem isSufficientReason_iff (X : Finset (Fin N)) :
    IsSufficientReason (2 * r + 1) s.poss s.negs (fun _ => false) X ↔
      ∀ p ∈ s.P, s.α p ∈ X ∨ s.β p ∈ X := by
  have hx : knnPos (2 * r + 1) s.poss s.negs (fun _ => false) :=
    s.knnPos_of _ (fun _ _ => Or.inl rfl)
  constructor
  · intro h p hp
    by_contra hX
    push Not at hX
    have := (h (ind {s.α p, s.β p}) (by
      intro i hi
      simp only [ind, mem_insert, mem_singleton, decide_eq_false_iff_not]
      rintro (rfl | rfl)
      · exact hX.1 hi
      · exact hX.2 hi)).2 hx
    exact s.not_knnPos_edge hp this
  · intro h y hy
    refine iff_of_true (s.knnPos_of y fun p hp => ?_) hx
    rcases h p hp with h' | h'
    · exact Or.inl (hy _ h')
    · exact Or.inr (hy _ h')

end Slots

end Proof
