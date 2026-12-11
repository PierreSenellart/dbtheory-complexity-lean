import Problem

/-!
# The ultrametric of the construction, its balls and its tree

Elements of the universe are binary words. The *path* of an element `e` is `e.reverse`;
the distance of two distinct elements is `(1/4) ^ i`, where `i` is the length of the longest
common prefix of their paths (i.e. of the longest common suffix of the words). This is the
ultrametric of the proof of Theorem 6.3 (with base `1/4` instead of `1/3`, and words read
from the end, which suits stack machines).

For a finite set `S` of elements whose paths all have the same length, the balls of `S`
are exactly the non-empty sets `Bw S w = {e ∈ S | w is a prefix of the path of e}`, and the
children of such a ball are described by `isChildBall_iff_of_two` and
`not_isChildBall_of_card_le_one`.
-/

namespace Proof

open Problem

/-- Length of the longest common prefix of two words. -/
def lcp : List Bool → List Bool → ℕ
  | a :: as, b :: bs => if a = b then lcp as bs + 1 else 0
  | _, _ => 0

@[simp] theorem lcp_nil_left (b : List Bool) : lcp [] b = 0 := by cases b <;> rfl
@[simp] theorem lcp_nil_right (a : List Bool) : lcp a [] = 0 := by cases a <;> rfl
theorem lcp_cons (a b : Bool) (as bs : List Bool) :
    lcp (a :: as) (b :: bs) = if a = b then lcp as bs + 1 else 0 := rfl

theorem lcp_comm : ∀ a b : List Bool, lcp a b = lcp b a
  | [], b => by simp
  | a :: as, [] => by simp
  | a :: as, b :: bs => by
    rw [lcp_cons, lcp_cons, lcp_comm as bs]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]

theorem le_lcp_iff : ∀ (j : ℕ) (a b : List Bool),
    j ≤ lcp a b ↔ j ≤ a.length ∧ j ≤ b.length ∧ a.take j = b.take j
  | 0, a, b => by simp
  | j + 1, [], b => by simp
  | j + 1, a :: as, [] => by simp
  | j + 1, a :: as, b :: bs => by
    rw [lcp_cons]
    by_cases h : a = b
    · subst h
      simp only [ite_true, List.length_cons, List.take_succ_cons, List.cons.injEq, true_and]
      rw [Nat.add_le_add_iff_right, le_lcp_iff j as bs]
      simp only [Nat.add_le_add_iff_right]
    · simp [h]

theorem lcp_self (a : List Bool) : lcp a a = a.length := by
  apply le_antisymm
  · exact ((le_lcp_iff _ a a).mp le_rfl).1
  · exact (le_lcp_iff _ a a).mpr ⟨le_rfl, le_rfl, rfl⟩

theorem lcp_le_length_left (a b : List Bool) : lcp a b ≤ a.length :=
  ((le_lcp_iff _ a b).mp le_rfl).1

theorem lcp_le_length_right (a b : List Bool) : lcp a b ≤ b.length :=
  ((le_lcp_iff _ a b).mp le_rfl).2.1

theorem lcp_min (a b c : List Bool) : min (lcp a b) (lcp b c) ≤ lcp a c := by
  set j := min (lcp a b) (lcp b c)
  have h1 := (le_lcp_iff j a b).mp (min_le_left _ _)
  have h2 := (le_lcp_iff j b c).mp (min_le_right _ _)
  exact (le_lcp_iff j a c).mpr ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩

theorem lcp_lt_of_ne {a b : List Bool} (hab : a ≠ b) (h : a.length = b.length) :
    lcp a b < a.length := by
  by_contra hc
  have := (le_lcp_iff a.length a b).mp (by omega)
  apply hab
  rw [← List.take_length (l := a), this.2.2, h, List.take_length]

/-- `take j a` is a prefix of `e` iff `a` and `e` agree on at least `j` letters. -/
theorem take_prefix_iff {j : ℕ} {a e : List Bool} (hj : j ≤ a.length) :
    a.take j <+: e ↔ j ≤ lcp a e := by
  rw [le_lcp_iff, List.prefix_iff_eq_take, List.length_take, min_eq_left hj]
  constructor
  · intro h
    have hl : j ≤ e.length := by
      have := congrArg List.length h
      rw [List.length_take, List.length_take, min_eq_left hj] at this
      omega
    exact ⟨hj, hl, h⟩
  · rintro ⟨_, _, h⟩
    exact h

/-- The ultrametric: `0` on equal words, and otherwise `(1/4) ^ i` where `i` is the length
of the longest common prefix of the paths (the reversed words). -/
def uD (a b : List Bool) : ℚ≥0 :=
  if a = b then 0 else (1 / 4 : ℚ≥0) ^ lcp a.reverse b.reverse

theorem quarter_pow_le_iff (j m : ℕ) : (1 / 4 : ℚ≥0) ^ m ≤ (1 / 4) ^ j ↔ j ≤ m := by
  apply pow_le_pow_iff_right_of_lt_one₀ <;> norm_num

theorem uD_comm (a b : List Bool) : uD a b = uD b a := by
  unfold uD
  by_cases h : a = b
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h), lcp_comm]

theorem uD_ultra (a b c : List Bool) : uD a c ≤ max (uD a b) (uD b c) := by
  by_cases hac : a = c
  · subst hac; simp [uD]
  by_cases hab : a = b
  · subst hab; exact le_max_right _ _
  by_cases hbc : b = c
  · subst hbc; exact le_max_left _ _
  simp only [uD, if_neg hac, if_neg hab, if_neg hbc]
  have hm := lcp_min a.reverse b.reverse c.reverse
  rcases le_total (lcp a.reverse b.reverse) (lcp b.reverse c.reverse) with h | h
  · rw [min_eq_left h] at hm
    exact le_max_of_le_left ((quarter_pow_le_iff _ _).mpr hm)
  · rw [min_eq_right h] at hm
    exact le_max_of_le_right ((quarter_pow_le_iff _ _).mpr hm)

theorem uD_isUltrametric : IsUltrametricOn Set.univ uD := by
  refine ⟨fun a _ b _ => ?_, fun a _ b _ => uD_comm a b, fun a _ b _ c _ => ?_,
    fun a _ b _ c _ => uD_ultra a b c⟩
  · unfold uD
    by_cases h : a = b
    · simp [h]
    · simp [h]
  · exact (uD_ultra a b c).trans (max_le le_self_add le_add_self)

/-! ### Balls -/

/-- The elements of `S` whose path starts with `w`. -/
def Bw (S : Finset (List Bool)) (w : List Bool) : Finset (List Bool) :=
  S.filter (fun e => w <+: e.reverse)

theorem mem_Bw {S : Finset (List Bool)} {w e : List Bool} :
    e ∈ Bw S w ↔ e ∈ S ∧ w <+: e.reverse := Finset.mem_filter

theorem Bw_nil (S : Finset (List Bool)) : Bw S [] = S := by
  ext e; simp [mem_Bw]

theorem Bw_mono {S : Finset (List Bool)} {v w : List Bool} (h : v <+: w) : Bw S w ⊆ Bw S v :=
  fun e he => mem_Bw.mpr ⟨(mem_Bw.mp he).1, h.trans (mem_Bw.mp he).2⟩

section Balls

variable {S : Finset (List Bool)} {L : ℕ} (hS : ∀ e ∈ S, e.reverse.length = L)
include hS

/-- A ball of `S` around `a` of radius `(1/4)^j` (for `j ≤ L`) is `Bw S (take j path)`. -/
theorem ball_eq_Bw_of_le {a : List Bool} (ha : a ∈ S) {j : ℕ} (hj : j ≤ L) (r : ℚ≥0)
    (hr : ∀ m, m < L → ((1 / 4 : ℚ≥0) ^ m ≤ r ↔ j ≤ m)) :
    ball uD S a r = Bw S (a.reverse.take j) := by
  ext e
  simp only [ball, Finset.mem_filter, mem_Bw]
  refine and_congr_right fun he => ?_
  rw [take_prefix_iff (by rw [hS a ha]; exact hj)]
  unfold uD
  by_cases hae : a = e
  · subst hae
    simp only [ite_true, zero_le, true_iff, lcp_self]
    rw [hS a ha]; exact hj
  · rw [if_neg hae]
    have hne : a.reverse ≠ e.reverse := fun h => hae (List.reverse_injective h)
    have hlt := lcp_lt_of_ne hne (by rw [hS a ha, hS e he])
    rw [hS a ha] at hlt
    exact hr _ hlt

/-- Every ball of `S` is of the form `Bw S w`. -/
theorem exists_Bw_of_ball {a : List Bool} (ha : a ∈ S) (r : ℚ≥0) :
    ∃ w, ball uD S a r = Bw S w := by
  classical
  have hex : ∃ j, j = L ∨ (1 / 4 : ℚ≥0) ^ j ≤ r := ⟨L, Or.inl rfl⟩
  let j := Nat.find hex
  have hjL : j ≤ L := Nat.find_min' hex (Or.inl rfl)
  refine ⟨a.reverse.take j, ball_eq_Bw_of_le hS ha hjL r fun m hm => ?_⟩
  constructor
  · intro h
    exact Nat.find_min' hex (Or.inr h)
  · intro h
    rcases Nat.find_spec hex with h' | h'
    · omega
    · exact h'.trans' ((quarter_pow_le_iff _ _).mpr h)

theorem isBall_iff_exists {B : Finset (List Bool)} :
    IsBall uD S B → ∃ w, B = Bw S w ∧ (Bw S w).Nonempty := by
  rintro ⟨a, ha, r, rfl⟩
  obtain ⟨w, hw⟩ := exists_Bw_of_ball hS ha r
  refine ⟨w, hw, ⟨a, ?_⟩⟩
  rw [← hw]
  simp [ball, ha, uD]

theorem isBall_Bw {w : List Bool} (hne : (Bw S w).Nonempty) : IsBall uD S (Bw S w) := by
  obtain ⟨e, he⟩ := hne
  have heS := (mem_Bw.mp he).1
  have hpre := (mem_Bw.mp he).2
  have hwl : w.length ≤ L := by rw [← hS e heS]; exact hpre.length_le
  refine ⟨e, heS, (1 / 4 : ℚ≥0) ^ w.length, ?_⟩
  have hw : e.reverse.take w.length = w := (List.prefix_iff_eq_take.mp hpre).symm
  rw [ball_eq_Bw_of_le hS heS hwl _ fun m _ => quarter_pow_le_iff _ _, hw]

end Balls

/-! ### Children -/

theorem prefix_comparable {S : Finset (List Bool)} {v w e : List Bool} (hv : e ∈ Bw S v)
    (hw : e ∈ Bw S w) : v <+: w ∨ w <+: v :=
  List.prefix_or_prefix_of_prefix (mem_Bw.mp hv).2 (mem_Bw.mp hw).2

theorem Bw_disjoint {S : Finset (List Bool)} {w : List Bool} {b : Bool} {e : List Bool}
    (h1 : e ∈ Bw S (w ++ [b])) (h2 : e ∈ Bw S (w ++ [!b])) : False := by
  rcases prefix_comparable h1 h2 with h | h
  · have := (List.prefix_concat_iff.mp h)
    rcases this with h' | h'
    · simp at h'
    · have := h'.length_le; simp at this
  · rcases (List.prefix_concat_iff.mp h) with h' | h'
    · simp at h'
    · have := h'.length_le; simp at this

theorem Bw_ssubset {S : Finset (List Bool)} {w : List Bool} {b : Bool}
    (h : (Bw S (w ++ [!b])).Nonempty) : Bw S (w ++ [b]) ⊂ Bw S w := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Bw_mono (List.prefix_append _ _), fun heq => ?_⟩
  obtain ⟨e, he⟩ := h
  have : e ∈ Bw S (w ++ [b]) := heq ▸ Bw_mono (List.prefix_append _ _) he
  exact Bw_disjoint this he

theorem exists_child_prefix {v w : List Bool} (h : w <+: v) (hne : v ≠ w) :
    ∃ b, w ++ [b] <+: v := by
  obtain ⟨t, rfl⟩ := h
  cases t with
  | nil => simp at hne
  | cons b t => exact ⟨b, ⟨t, by simp⟩⟩

section Children

variable {S : Finset (List Bool)} {L : ℕ} (hS : ∀ e ∈ S, e.reverse.length = L)
include hS

/-- If both `Bw S (w ++ [false])` and `Bw S (w ++ [true])` are non-empty, they are exactly
the children of `Bw S w` in the ultrametric tree. -/
theorem isChildBall_iff_of_two {w : List Bool} (h0 : (Bw S (w ++ [false])).Nonempty)
    (h1 : (Bw S (w ++ [true])).Nonempty) (B' : Finset (List Bool)) :
    IsChildBall uD S (Bw S w) B' ↔ B' = Bw S (w ++ [false]) ∨ B' = Bw S (w ++ [true]) := by
  have hne : ∀ b, (Bw S (w ++ [b])).Nonempty := fun b => by cases b <;> assumption
  have hss : ∀ b, Bw S (w ++ [b]) ⊂ Bw S w := fun b => Bw_ssubset (hne (!b))
  have hball : IsBall uD S (Bw S w) :=
    isBall_Bw hS ((hne false).mono (hss false).subset)
  constructor
  · rintro ⟨_, hB', hsub, hnot⟩
    obtain ⟨v, rfl, ⟨e, he⟩⟩ := isBall_iff_exists hS hB'
    have hew : e ∈ Bw S w := hsub.subset he
    rcases prefix_comparable he hew with hvw | hwv
    · exact absurd (Bw_mono hvw) (not_subset_of_ssubset hsub)
    · have hvne : v ≠ w := by rintro rfl; exact absurd rfl (ne_of_ssubset hsub)
      obtain ⟨b, hb⟩ := exists_child_prefix hwv hvne
      have hsub' : Bw S v ⊆ Bw S (w ++ [b]) := Bw_mono hb
      have heq : Bw S v = Bw S (w ++ [b]) := by
        by_contra hc
        exact hnot ⟨_, isBall_Bw hS (hne b), Finset.ssubset_iff_subset_ne.mpr ⟨hsub', hc⟩,
          hss b⟩
      cases b
      · exact Or.inl heq
      · exact Or.inr heq
  · intro hB'
    obtain ⟨b, rfl⟩ : ∃ b, B' = Bw S (w ++ [b]) := by
      rcases hB' with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    refine ⟨hball, isBall_Bw hS (hne b), hss b, ?_⟩
    rintro ⟨B'', hB'', hlt, hgt⟩
    obtain ⟨v, rfl, _⟩ := isBall_iff_exists hS hB''
    obtain ⟨e, he⟩ := hne b
    have hev : e ∈ Bw S v := hlt.subset he
    rcases prefix_comparable he hev with hbv | hvb
    · exact absurd (Bw_mono hbv) (not_subset_of_ssubset hlt)
    · rcases List.prefix_concat_iff.mp hvb with h | h
      · subst h; exact absurd rfl (ne_of_ssubset hlt)
      · exact absurd (Bw_mono h) (not_subset_of_ssubset hgt)

end Children

/-- A ball with at most one element has no children. -/
theorem not_isChildBall_of_card_le_one {S B B' : Finset (List Bool)} (hB : B.card ≤ 1) :
    ¬ IsChildBall uD S B B' := by
  rintro ⟨_, ⟨a, ha, r, rfl⟩, hsub, _⟩
  have h1 : (ball uD S a r).card ≥ 1 := by
    apply Finset.card_pos.mpr
    exact ⟨a, by simp [ball, ha, uD]⟩
  have := Finset.card_lt_card hsub
  omega

end Proof
