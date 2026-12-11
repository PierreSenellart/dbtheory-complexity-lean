import DescriptiveComplexity

/-!
# General lemmas on binary numbers along a relation-given linear order

Helpers used by the membership proof: induction along the positions of a finite
linear order, the closed form of the carries of a ripple-carry addition, doubling
as a shift, and the existence of the bits of any number that fits.
-/

namespace DCProof

open DescriptiveComplexity

section Order

variable {A : Type} {Le : A → A → Prop} {Posn : A → Prop}

theorem succPos_left_unique' (hlin : IsLinOrd Le) {p p' q : A}
    (h : SuccPos Le Posn p q) (h' : SuccPos Le Posn p' q) : p = p' := by
  rcases hlin.2.2.2 p p' with hle | hle
  · rcases h.2.2.2.2 p' h'.1 hle h'.2.2.1 with h1 | h1
    · exact h1.symm
    · exact absurd h1 h'.2.2.2.1
  · rcases h'.2.2.2.2 p h.1 hle h.2.2.1 with h1 | h1
    · exact h1
    · exact absurd h1 h.2.2.2.1

theorem succPos_right_unique' (hlin : IsLinOrd Le) {p q q' : A}
    (h : SuccPos Le Posn p q) (h' : SuccPos Le Posn p q') : q = q' := by
  rcases hlin.2.2.2 q q' with hle | hle
  · rcases h'.2.2.2.2 q h.2.1 h.2.2.1 hle with h1 | h1
    · exact absurd h1.symm h.2.2.2.1
    · exact h1
  · rcases h.2.2.2.2 q' h'.2.1 h'.2.2.1 hle with h1 | h1
    · exact absurd h1.symm h'.2.2.2.1
    · exact h1.symm

theorem not_succPos_of_minPos (hlin : IsLinOrd Le) {p q : A} (hq : MinPos Le Posn q) :
    ¬ SuccPos Le Posn p q :=
  fun h => h.2.2.2.1 (hlin.2.2.1 _ _ h.2.2.1 (hq.2 p h.1))

theorem not_succPos_of_maxPos (hlin : IsLinOrd Le) {p q : A} (hp : MaxPos Le Posn p) :
    ¬ SuccPos Le Posn p q :=
  fun h => h.2.2.2.1 (hlin.2.2.1 _ _ h.2.2.1 (hp.2 q h.2.1))

theorem minPos_unique (hlin : IsLinOrd Le) {p q : A} (hp : MinPos Le Posn p)
    (hq : MinPos Le Posn q) : p = q :=
  hlin.2.2.1 _ _ (hp.2 q hq.1) (hq.2 p hp.1)

theorem maxPos_unique (hlin : IsLinOrd Le) {p q : A} (hp : MaxPos Le Posn p)
    (hq : MaxPos Le Posn q) : p = q :=
  hlin.2.2.1 _ _ (hq.2 p hp.1) (hp.2 q hq.1)

/-- Strictly below the successor of `p` are exactly the positions up to `p`. -/
theorem succPos_lt_iff (hlin : IsLinOrd Le) {p q z : A} (h : SuccPos Le Posn p q) (hz : Posn z) :
    (Le z q ∧ z ≠ q) ↔ Le z p := by
  constructor
  · rintro ⟨hzq, hne⟩
    rcases hlin.2.2.2 z p with h1 | h1
    · exact h1
    · rcases h.2.2.2.2 z hz h1 hzq with h2 | h2
      · exact h2 ▸ hlin.1 p
      · exact absurd h2 hne
  · intro hzp
    refine ⟨hlin.2.1 _ _ _ hzp h.2.2.1, fun hzq => ?_⟩
    subst hzq
    exact h.2.2.2.1 (hlin.2.2.1 _ _ h.2.2.1 hzp)

variable [Finite A]

theorem exists_minPos' (hlin : IsLinOrd Le) (hne : ∃ p, Posn p) :
    ∃ p, MinPos Le Posn p := by
  classical
  obtain ⟨p₀, hp₀, hmin⟩ :=
    Set.exists_min_image {p : A | Posn p} (bitRank Le Posn) (Set.toFinite _) hne
  refine ⟨p₀, hp₀, fun q hq => ?_⟩
  by_contra hle
  have hql : Le q p₀ := (hlin.2.2.2 p₀ q).resolve_left hle
  have hne' : q ≠ p₀ := fun h => hle (h ▸ hlin.1 q)
  have hsub : {r : A | Posn r ∧ Le r q ∧ r ≠ q} ⊆ {r : A | Posn r ∧ Le r p₀ ∧ r ≠ p₀} := by
    rintro r ⟨hr, hrq, hrne⟩
    refine ⟨hr, hlin.2.1 r q p₀ hrq hql, fun hcon => ?_⟩
    exact hrne (hlin.2.2.1 r q hrq (hcon ▸ hql))
  have hmem : q ∈ {r : A | Posn r ∧ Le r p₀ ∧ r ≠ p₀} := ⟨hq, hql, hne'⟩
  have hnot : q ∉ {r : A | Posn r ∧ Le r q ∧ r ≠ q} := fun h => h.2.2 rfl
  have hlt : bitRank Le Posn q < bitRank Le Posn p₀ :=
    Set.ncard_lt_ncard ⟨hsub, fun hcon => hnot (hcon hmem)⟩ (Set.toFinite _)
  exact absurd (hmin q hq) (by omega)

theorem exists_maxPos' (hlin : IsLinOrd Le) (hne : ∃ p, Posn p) :
    ∃ p, MaxPos Le Posn p := by
  obtain ⟨p, hp, hmax⟩ := exists_minPos' (Le := fun a b => Le b a) hlin.reverse hne
  exact ⟨p, hp, hmax⟩

theorem bitRank_lt' (hlin : IsLinOrd Le) {p q : A} (hp : Posn p) (hle : Le p q)
    (hne : p ≠ q) : bitRank Le Posn p < bitRank Le Posn q := by
  have hsub : {r : A | Posn r ∧ Le r p ∧ r ≠ p} ⊆ {r : A | Posn r ∧ Le r q ∧ r ≠ q} := by
    rintro r ⟨hr, hrp, hrne⟩
    refine ⟨hr, hlin.2.1 r p q hrp hle, fun hcon => ?_⟩
    exact hrne (hlin.2.2.1 r p hrp (hcon ▸ hle))
  have hmem : p ∈ {r : A | Posn r ∧ Le r q ∧ r ≠ q} := ⟨hp, hle, hne⟩
  have hnot : p ∉ {r : A | Posn r ∧ Le r p ∧ r ≠ p} := fun h => h.2.2 rfl
  exact Set.ncard_lt_ncard ⟨hsub, fun hcon => hnot (hcon hmem)⟩ (Set.toFinite _)

/-- Induction along the positions of a finite linear order. -/
theorem posn_induction (hlin : IsLinOrd Le) {P : A → Prop}
    (hmin : ∀ p, MinPos Le Posn p → P p)
    (hstep : ∀ p q, SuccPos Le Posn p q → P p → P q) : ∀ p, Posn p → P p := by
  suffices h : ∀ n, ∀ p, Posn p → bitRank Le Posn p = n → P p from
    fun p hp => h _ p hp rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro p hp hn
    by_cases hm : MinPos Le Posn p
    · exact hmin p hm
    · obtain ⟨q, hq⟩ := exists_predPos hlin hp hm
      exact hstep q p hq (IH _ (hn ▸ bitRank_lt' hlin hq.1 hq.2.2.1 hq.2.2.2.1) q hq.1 rfl)

end Order

/-! ### Carries in closed form -/

section Carry

variable {A : Type} {Le : A → A → Prop} {Posn : A → Prop}

/-- The carry into `x` of the addition of `a` and `b` with carry-in `cin`, in closed
form: some position below generates a carry and every position in between propagates
it, or the carry-in propagates all the way. -/
def carryOf (Le : A → A → Prop) (Posn : A → Prop) (a b : A → Prop) (cin : Prop) (x : A) :
    Prop :=
  (∃ y, Posn y ∧ Le y x ∧ y ≠ x ∧ a y ∧ b y ∧
      ∀ z, Posn z → Le y z → z ≠ y → Le z x → z ≠ x → (a z ∨ b z)) ∨
    (cin ∧ ∀ z, Posn z → Le z x → z ≠ x → (a z ∨ b z))

theorem carryOf_min (hlin : IsLinOrd Le) {a b : A → Prop} {cin : Prop} {x : A}
    (hx : MinPos Le Posn x) : carryOf Le Posn a b cin x ↔ cin := by
  have hno : ∀ z, Posn z → Le z x → z ≠ x → False :=
    fun z hz hzx hne => hne (hlin.2.2.1 _ _ hzx (hx.2 z hz))
  constructor
  · rintro (⟨y, hy, hyx, hne, -⟩ | ⟨hc, -⟩)
    · exact (hno y hy hyx hne).elim
    · exact hc
  · intro hc
    exact Or.inr ⟨hc, fun z hz hzx hne => (hno z hz hzx hne).elim⟩

theorem carryOf_succ (hlin : IsLinOrd Le) {a b : A → Prop} {cin : Prop} {p q : A}
    (h : SuccPos Le Posn p q) :
    carryOf Le Posn a b cin q ↔ maj (a p) (b p) (carryOf Le Posn a b cin p) := by
  have hlt := fun z (hz : Posn z) => succPos_lt_iff (Le := Le) hlin h hz (z := z)
  unfold carryOf maj
  constructor
  · rintro (⟨y, hy, hyq, hne, hay, hby, hall⟩ | ⟨hc, hall⟩)
    · have hyp : Le y p := (hlt y hy).mp ⟨hyq, hne⟩
      rcases eq_or_ne y p with rfl | hyp'
      · exact Or.inl ⟨hay, hby⟩
      · have hprop : a p ∨ b p := hall p h.1 hyp (Ne.symm hyp') h.2.2.1 h.2.2.2.1
        have hcp : (∃ y, Posn y ∧ Le y p ∧ y ≠ p ∧ a y ∧ b y ∧
            ∀ z, Posn z → Le y z → z ≠ y → Le z p → z ≠ p → (a z ∨ b z)) :=
          ⟨y, hy, hyp, hyp', hay, hby, fun z hz h1 h2 h3 _ =>
            hall z hz h1 h2 ((hlt z hz).mpr h3).1 ((hlt z hz).mpr h3).2⟩
        rcases hprop with hp | hp
        · exact Or.inr (Or.inl ⟨hp, Or.inl hcp⟩)
        · exact Or.inr (Or.inr ⟨hp, Or.inl hcp⟩)
    · have hprop : a p ∨ b p := hall p h.1 h.2.2.1 h.2.2.2.1
      have hcp : cin ∧ ∀ z, Posn z → Le z p → z ≠ p → (a z ∨ b z) :=
        ⟨hc, fun z hz h1 _ => hall z hz ((hlt z hz).mpr h1).1 ((hlt z hz).mpr h1).2⟩
      rcases hprop with hp | hp
      · exact Or.inr (Or.inl ⟨hp, Or.inr hcp⟩)
      · exact Or.inr (Or.inr ⟨hp, Or.inr hcp⟩)
  · have key : ∀ (hp : a p ∨ b p), ((∃ y, Posn y ∧ Le y p ∧ y ≠ p ∧ a y ∧ b y ∧
        ∀ z, Posn z → Le y z → z ≠ y → Le z p → z ≠ p → (a z ∨ b z)) ∨
        (cin ∧ ∀ z, Posn z → Le z p → z ≠ p → (a z ∨ b z))) →
        (∃ y, Posn y ∧ Le y q ∧ y ≠ q ∧ a y ∧ b y ∧
          ∀ z, Posn z → Le y z → z ≠ y → Le z q → z ≠ q → (a z ∨ b z)) ∨
        (cin ∧ ∀ z, Posn z → Le z q → z ≠ q → (a z ∨ b z)) := by
      intro hp hc
      rcases hc with ⟨y, hy, hyp, hne, hay, hby, hall⟩ | ⟨hc, hall⟩
      · refine Or.inl ⟨y, hy, ((hlt y hy).mpr hyp).1, ((hlt y hy).mpr hyp).2, hay, hby,
          fun z hz h1 h2 h3 h4 => ?_⟩
        have hzp : Le z p := (hlt z hz).mp ⟨h3, h4⟩
        rcases eq_or_ne z p with rfl | hzp'
        · exact hp
        · exact hall z hz h1 h2 hzp hzp'
      · refine Or.inr ⟨hc, fun z hz h1 h2 => ?_⟩
        have hzp : Le z p := (hlt z hz).mp ⟨h1, h2⟩
        rcases eq_or_ne z p with rfl | hzp'
        · exact hp
        · exact hall z hz hzp hzp'
    rintro (⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩)
    · refine Or.inl ⟨p, h.1, h.2.2.1, h.2.2.2.1, ha, hb, fun z hz h1 h2 h3 h4 => ?_⟩
      exact absurd (hlin.2.2.1 _ _ ((hlt z hz).mp ⟨h3, h4⟩) h1) h2
    · exact key (Or.inl ha) hc
    · exact key (Or.inr hb) hc

end Carry

/-! ### Doubling is a shift -/

section Shift

variable {A : Type} [Finite A] {Le : A → A → Prop} {Posn : A → Prop}

/-- The bits shifted one position up: bit `x` is the bit of the position right below. -/
def shiftUp (Le : A → A → Prop) (Posn : A → Prop) (r : A → Prop) (x : A) : Prop :=
  ∃ y, SuccPos Le Posn y x ∧ r y

/-- The top bit: the bit at the highest position. -/
def topBit (Le : A → A → Prop) (Posn : A → Prop) (r : A → Prop) : Prop :=
  ∃ m, MaxPos Le Posn m ∧ r m

open Classical in
theorem binNum_shiftUp (hlin : IsLinOrd Le) {n : ℕ} (hn : ({p : A | Posn p} : Set A).ncard = n)
    (r : A → Prop) :
    binNum Le Posn (shiftUp Le Posn r) + 2 ^ n * (if topBit Le Posn r then 1 else 0) =
      2 * binNum Le Posn r := by
  have h := binNum_ripple (a := r) (b := r) (s := shiftUp Le Posn r) hlin n Posn
    (shiftUp Le Posn r) False (topBit Le Posn r) hn ?_ ?_ ?_ ?_ ?_
  · rw [h]; simp; ring
  · intro p _
    unfold Xor
    tauto
  · intro p q hpq
    unfold maj shiftUp
    constructor
    · rintro ⟨y, hy, hr⟩
      rw [succPos_left_unique' hlin hy hpq] at hr
      exact Or.inl ⟨hr, hr⟩
    · rintro (⟨hr, -⟩ | ⟨hr, -⟩ | ⟨hr, -⟩) <;> exact ⟨p, hpq, hr⟩
  · intro p hp
    simp only [iff_false]
    rintro ⟨y, hy, -⟩
    exact not_succPos_of_minPos hlin hp hy
  · intro p hp
    unfold maj topBit
    constructor
    · rintro ⟨m, hm, hr⟩
      rw [maxPos_unique hlin hm hp] at hr
      exact Or.inl ⟨hr, hr⟩
    · rintro (⟨hr, -⟩ | ⟨hr, -⟩ | ⟨hr, -⟩) <;> exact ⟨p, hp, hr⟩
  · intro hno
    simp only [iff_false]
    rintro ⟨m, hm, -⟩
    exact hno m hm.1

end Shift

/-! ### Bits of a number that fits -/

section Bits

variable {A : Type} [Finite A] {Le : A → A → Prop}

theorem exists_bits (hlin : IsLinOrd Le) :
    ∀ (n : ℕ) (Posn : A → Prop), ({p : A | Posn p} : Set A).ncard = n →
      ∀ m < 2 ^ n, ∃ b : A → Prop, binNum Le Posn b = m := by
  intro n
  induction n with
  | zero =>
    intro Posn _ m hm
    refine ⟨fun _ => False, ?_⟩
    rw [binNum_bot]
    simp at hm
    omega
  | succ n IH =>
    intro Posn hn m hm
    have hne : ∃ p, Posn p := by
      by_contra hcon
      push Not at hcon
      have : ({p : A | Posn p} : Set A) = ∅ := by
        ext p; simp [hcon p]
      rw [this, Set.ncard_empty] at hn
      omega
    obtain ⟨p₀, hp₀, hmin⟩ := exists_minPos' hlin hne
    have hset' : {p : A | Posn p ∧ p ≠ p₀} = {p : A | Posn p} \ {p₀} := by
      ext p
      simp
    have hcard : ({p : A | Posn p ∧ p ≠ p₀} : Set A).ncard = n := by
      rw [hset', Set.ncard_sdiff_singleton_of_mem (show p₀ ∈ {p : A | Posn p} from hp₀), hn]
      omega
    obtain ⟨b', hb'⟩ := IH (fun q => Posn q ∧ q ≠ p₀) hcard (m / 2) (by
      rw [pow_succ] at hm
      omega)
    classical
    refine ⟨fun q => if q = p₀ then m % 2 = 1 else b' q, ?_⟩
    rw [binNum_peel_min hlin hp₀ hmin]
    have : binNum Le (fun q => Posn q ∧ q ≠ p₀) (fun q => if q = p₀ then m % 2 = 1 else b' q) =
        binNum Le (fun q => Posn q ∧ q ≠ p₀) b' :=
      binNum_congr_on fun q hq => by simp [hq.2]
    rw [this, hb']
    simp only [ite_true]
    split <;> omega

/-- Two numbers that fit, with overflow bits, agree when their sums agree. -/
theorem eq_of_add_two_pow {n x y : ℕ} {a b : Prop} [Decidable a] [Decidable b]
    (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : x + 2 ^ n * (if a then 1 else 0) = y + 2 ^ n * (if b then 1 else 0)) :
    x = y ∧ (a ↔ b) := by
  generalize 2 ^ n = K at *
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb] at h ⊢ <;> omega

end Bits

end DCProof
