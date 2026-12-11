import DescriptiveComplexity.Numbers.BinEnum
import DescriptiveComplexity.Numbers.BinRel

/-!
# Small facts on binary numbers over an enumeration of positions
-/

open DescriptiveComplexity

namespace WRed

section Exists

/-- Every finite linear order has an increasing enumeration of any of its
subsets. -/
theorem exists_binEnum {M : Type} [Finite M] {Le : M → M → Prop} (h : IsLinOrd Le)
    (Q : M → Prop) : ∃ (N : ℕ) (e : Fin N → M), BinEnum Le Q e := by
  classical
  let _ : LinearOrder M := h.toLinearOrder
  have : Fintype M := Fintype.ofFinite M
  let s : Finset M := Finset.univ.filter Q
  refine ⟨s.card, s.orderEmbOfFin rfl, ?_⟩
  refine ⟨(s.orderEmbOfFin rfl).injective, fun q => ?_, fun p p' => ?_⟩
  · have hr := Finset.range_orderEmbOfFin s (rfl : s.card = s.card)
    constructor
    · intro hq
      have : q ∈ Set.range (s.orderEmbOfFin rfl) := by
        rw [hr]; simpa [s] using hq
      obtain ⟨p, hp⟩ := this
      exact ⟨p, hp.symm⟩
    · rintro ⟨p, rfl⟩
      have : (s.orderEmbOfFin rfl) p ∈ Set.range (s.orderEmbOfFin rfl) := ⟨p, rfl⟩
      rw [hr] at this
      simpa [s] using this
  · exact (s.orderEmbOfFin rfl).le_iff_le

end Exists

end WRed

namespace DescriptiveComplexity.BinEnum

variable {M : Type} {Le : M → M → Prop} {Posn : M → Prop} {N : ℕ} {e : Fin N → M}

theorem posn_eq (h : BinEnum Le Posn e) {p : M} (hp : Posn p) : ∃ j, p = e j :=
  (h.posn_iff p).mp hp

theorem posn_e (h : BinEnum Le Posn e) (j : Fin N) : Posn (e j) :=
  (h.posn_iff _).mpr ⟨j, rfl⟩

open Classical in
/-- A single bit. -/
theorem binNum_single (h : BinEnum Le Posn e) {p : M} (hp : Posn p) :
    binNum Le Posn (· = p) = 2 ^ bitRank Le Posn p := by
  obtain ⟨j, rfl⟩ := h.posn_eq hp
  rw [h.binNum_eq_sum, h.bitRank_eq, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    exact ite_eq_right (fun he => hij (h.injective he))
  · simp

private theorem sum_two_pow (j : ℕ) : ∑ i ∈ Finset.range j, 2 ^ i = 2 ^ j - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    omega

open Classical in
/-- All the bits strictly below a position. -/
theorem binNum_below (h : BinEnum Le Posn e) {p : M} (hp : Posn p) :
    binNum Le Posn (fun q => Le q p ∧ q ≠ p) = 2 ^ bitRank Le Posn p - 1 := by
  obtain ⟨j, rfl⟩ := h.posn_eq hp
  rw [h.binNum_eq_sum, h.bitRank_eq]
  have hc : ∀ i : Fin N, (Le (e i) (e j) ∧ e i ≠ e j) ↔ (i : ℕ) < j := by
    intro i
    rw [h.le_iff]
    constructor
    · rintro ⟨hle, hne⟩
      exact lt_of_le_of_ne hle (fun he => hne (congrArg e (Fin.ext he)))
    · intro hlt
      exact ⟨le_of_lt hlt, fun he => (ne_of_lt hlt) (congrArg Fin.val (h.injective he))⟩
  simp_rw [hc]
  rw [← sum_two_pow, Fin.sum_univ_eq_sum_range (fun i => if i < (j : ℕ) then 2 ^ i else 0),
    ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

open Classical in
/-- Disjoint union of bit sets. -/
theorem binNum_or (h : BinEnum Le Posn e) {b₁ b₂ : M → Prop}
    (hdisj : ∀ q, Posn q → b₁ q → ¬b₂ q) :
    binNum Le Posn (fun q => b₁ q ∨ b₂ q) = binNum Le Posn b₁ + binNum Le Posn b₂ := by
  rw [h.binNum_eq_sum, h.binNum_eq_sum, h.binNum_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : b₁ (e i)
  · have h2 := hdisj _ (h.posn_e i) h1
    simp [h1, h2]
  · simp [h1]

/-- Ranks are increasing. -/
theorem bitRank_lt (h : BinEnum Le Posn e) {p q : M} (hp : Posn p) (hq : Posn q)
    (hle : Le p q) (hne : p ≠ q) : bitRank Le Posn p < bitRank Le Posn q := by
  obtain ⟨i, rfl⟩ := h.posn_eq hp
  obtain ⟨j, rfl⟩ := h.posn_eq hq
  rw [h.bitRank_eq, h.bitRank_eq]
  exact lt_of_le_of_ne ((h.le_iff i j).mp hle) (fun he => hne (congrArg e (Fin.ext he)))

open Classical in
/-- A set of bits containing `p` is at least `2 ^ rank p`. -/
theorem two_pow_le_binNum (h : BinEnum Le Posn e) {p : M} (hp : Posn p)
    {b : M → Prop} (hb : b p) : 2 ^ bitRank Le Posn p ≤ binNum Le Posn b := by
  obtain ⟨j, rfl⟩ := h.posn_eq hp
  rw [h.binNum_eq_sum, h.bitRank_eq]
  calc 2 ^ (j : ℕ) = if b (e j) then 2 ^ (j : ℕ) else 0 := by rw [ite_eq_left hb]
    _ ≤ ∑ i : Fin N, if b (e i) then 2 ^ (i : ℕ) else 0 :=
      Finset.single_le_sum (f := fun i : Fin N => if b (e i) then 2 ^ (i : ℕ) else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

end DescriptiveComplexity.BinEnum
