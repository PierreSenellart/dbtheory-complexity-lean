import DescriptiveComplexity.Numbers.BinRel
import DescriptiveComplexity.Numbers.BinEnum
import Mathlib

/-!
# Arithmetic certificates on a guessed linear order

Generic lemmas used by the `Σ₁` definition of the repair problem:

* binary numbers on a linear order where every element is a position, read
  through an enumeration (`exists_binEnum`);
* doubling as a ripple-carry addition of a number to itself (`binNum_double`);
* a multiplication certificate (`MulCert`): Horner rows `R q = 2 R (q+1) + Y q · X`,
  each a ripple-carry addition; it is sound (`MulCert.sound`) and exists when
  the product fits (`MulCert.exists_of_lt`);
* numbers on the positions of an instance, embedded at the bottom of a larger
  order (`binNum_embed`);
* cardinality certificates: bijections (`ncard_eq_iff_exists_bij`) and
  non-surjective injections (`ncard_lt_iff_exists_injNS`).
-/

open DescriptiveComplexity

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace RepairProof

/-- Every element is a position. -/
abbrev AllP (W : Type) : W → Prop := fun _ => True

section Basic

variable {A : Type}

theorem binNum_eq_zero_iff [Finite A] {Le : A → A → Prop} {Posn b : A → Prop} :
    binNum Le Posn b = 0 ↔ ∀ p, Posn p → ¬ b p := by
  constructor
  · intro h p hp hb
    have hfin : ({p | Posn p ∧ b p} : Set A).Finite := Set.toFinite _
    have hle : 2 ^ bitRank Le Posn p ≤ binNum Le Posn b := by
      unfold binNum
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
      exact Finset.single_le_sum (f := fun p => 2 ^ bitRank Le Posn p)
        (fun _ _ => Nat.zero_le _) (by simp [hp, hb])
    have := Nat.one_le_two_pow (n := bitRank Le Posn p)
    omega
  · intro h
    have : ({p | Posn p ∧ b p} : Set A) = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact h p
    unfold binNum
    rw [this, finsum_mem_empty]

/-- `bitRank` and `binNum` only read the order between positions. -/
theorem bitRank_congr_le {Le Le' : A → A → Prop} {Posn : A → Prop}
    (h : ∀ p q, Posn p → Posn q → (Le p q ↔ Le' p q)) {p : A} (hp : Posn p) :
    bitRank Le Posn p = bitRank Le' Posn p := by
  unfold bitRank
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hq, hle, hne⟩
    exact ⟨hq, (h q p hq hp).mp hle, hne⟩
  · rintro ⟨hq, hle, hne⟩
    exact ⟨hq, (h q p hq hp).mpr hle, hne⟩

theorem binNum_congr_le {Le Le' : A → A → Prop} {Posn : A → Prop}
    (h : ∀ p q, Posn p → Posn q → (Le p q ↔ Le' p q)) (b : A → Prop) :
    binNum Le Posn b = binNum Le' Posn b := by
  unfold binNum
  exact finsum_mem_congr rfl fun p hp => by rw [bitRank_congr_le h hp.1]

end Basic

/-! ### Enumerations of a linear order -/

section Enum

variable {W : Type} [Finite W] {Le : W → W → Prop}

theorem exists_binEnum (hlin : IsLinOrd Le) :
    ∃ e : Fin (Nat.card W) → W, BinEnum Le (AllP W) e := by
  classical
  let := hlin.toLinearOrder
  let := Fintype.ofFinite W
  let iso := Fintype.orderIsoFinOfCardEq W (Nat.card_eq_fintype_card).symm
  refine ⟨iso, iso.injective, fun q => ⟨fun _ => ⟨iso.symm q, by simp⟩, fun _ => trivial⟩,
    fun p p' => iso.le_iff_le⟩

variable {N : ℕ} {e : Fin N → W}

theorem _root_.DescriptiveComplexity.BinEnum.surj (h : BinEnum Le (AllP W) e) (q : W) : ∃ i, q = e i :=
  (h.posn_iff q).mp trivial

theorem _root_.DescriptiveComplexity.BinEnum.succ_iff (h : BinEnum Le (AllP W) e) (i j : Fin N) :
    SuccPos Le (AllP W) (e i) (e j) ↔ (j : ℕ) = i + 1 := by
  constructor
  · rintro ⟨-, -, hle, hne, hbet⟩
    have hij : i ≤ j := (h.le_iff i j).mp hle
    have hij' : i ≠ j := fun hc => hne (by rw [hc])
    have hlt : (i : ℕ) < j := lt_of_le_of_ne hij (fun hc => hij' (Fin.ext hc))
    by_contra hcon
    have hk : (i : ℕ) + 1 < N := by omega
    rcases hbet (e ⟨i + 1, hk⟩) trivial ((h.le_iff _ _).mpr (by
        show (i : ℕ) ≤ i + 1; omega))
      ((h.le_iff _ _).mpr (by show (i : ℕ) + 1 ≤ j; omega)) with hc | hc
    · have := congrArg Fin.val (h.injective hc); simp at this
    · have := congrArg Fin.val (h.injective hc); simp at this; omega
  · intro hj
    refine ⟨trivial, trivial, (h.le_iff i j).mpr (by
      show (i : ℕ) ≤ j; omega), fun hc => ?_, fun r _ h1 h2 => ?_⟩
    · have := congrArg Fin.val (h.injective hc); omega
    · obtain ⟨k, rfl⟩ := h.surj r
      have h1' : (i : ℕ) ≤ k := (h.le_iff i k).mp h1
      have h2' : (k : ℕ) ≤ j := (h.le_iff k j).mp h2
      rcases Nat.lt_or_ge (k : ℕ) j with hk | hk
      · left; congr 1; ext; omega
      · right; congr 1; ext; omega

theorem _root_.DescriptiveComplexity.BinEnum.minPos_iff (h : BinEnum Le (AllP W) e) (i : Fin N) :
    MinPos Le (AllP W) (e i) ↔ (i : ℕ) = 0 := by
  constructor
  · rintro ⟨-, hmin⟩
    have := (h.le_iff i ⟨0, by have := i.2; omega⟩).mp (hmin _ trivial)
    have : (i : ℕ) ≤ 0 := this
    omega
  · intro hi
    refine ⟨trivial, fun q _ => ?_⟩
    obtain ⟨k, rfl⟩ := h.surj q
    exact (h.le_iff i k).mpr (by show (i : ℕ) ≤ k; omega)

theorem _root_.DescriptiveComplexity.BinEnum.maxPos_iff (h : BinEnum Le (AllP W) e) (i : Fin N) :
    MaxPos Le (AllP W) (e i) ↔ (i : ℕ) + 1 = N := by
  constructor
  · rintro ⟨-, hmax⟩
    have := (h.le_iff ⟨N - 1, by have := i.2; omega⟩ i).mp (hmax _ trivial)
    have : N - 1 ≤ (i : ℕ) := this
    omega
  · intro hi
    refine ⟨trivial, fun q _ => ?_⟩
    obtain ⟨k, rfl⟩ := h.surj q
    exact (h.le_iff k i).mpr (by show (k : ℕ) ≤ i; omega)

theorem _root_.DescriptiveComplexity.BinEnum.card_eq (h : BinEnum Le (AllP W) e) : Nat.card W = N := by
  have hb : Function.Bijective e := ⟨h.injective, fun q => (h.surj q).imp fun _ h => h.symm⟩
  rw [← Nat.card_eq_of_bijective e hb, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem ncard_allP : ({p : W | AllP W p} : Set W).ncard = Nat.card W := by
  have : ({p : W | AllP W p} : Set W) = Set.univ := by ext; simp
  rw [this, Set.ncard_univ]

end Enum

/-! ### Doubling -/

section Double

variable {W : Type} [Finite W] {Le : W → W → Prop}

/-- A number shifted up by one position is twice the number, when its top bit
is zero: this is the ripple-carry addition of the number to itself. -/
theorem binNum_double (hlin : IsLinOrd Le) (R D : W → Prop)
    (hD : ∀ w, D w ↔ ∃ w', SuccPos Le (AllP W) w' w ∧ R w')
    (htop : ∀ w, MaxPos Le (AllP W) w → ¬ R w) :
    binNum Le (AllP W) D = 2 * binNum Le (AllP W) R := by
  obtain ⟨e, he⟩ := exists_binEnum hlin
  have key := binNum_ripple hlin (a := R) (b := R) (s := D) (Nat.card W) (AllP W) D False False
    ncard_allP
    (fun p _ => by unfold Xor; tauto)
    (fun p q hpq => by
      rw [hD q]
      unfold maj
      constructor
      · rintro ⟨w', hw', hR⟩
        obtain ⟨i, rfl⟩ := he.surj p
        obtain ⟨j, rfl⟩ := he.surj q
        obtain ⟨k, rfl⟩ := he.surj w'
        have h1 := (he.succ_iff i j).mp hpq
        have h2 := (he.succ_iff k j).mp hw'
        have : i = k := Fin.ext (by omega)
        subst this
        exact Or.inl ⟨hR, hR⟩
      · intro hm
        have hR : R p := by tauto
        exact ⟨p, hpq, hR⟩)
    (fun p hp => by
      rw [hD p]
      simp only [iff_false, not_exists, not_and]
      intro w' hw' _
      obtain ⟨i, rfl⟩ := he.surj p
      obtain ⟨k, rfl⟩ := he.surj w'
      have h1 := (he.minPos_iff i).mp hp
      have h2 := (he.succ_iff k i).mp hw'
      omega)
    (fun p hp => by
      have := htop p hp
      unfold maj
      constructor
      · intro h; exact h.elim
      · intro h; rcases h with h | h | h <;> exact absurd h.1 this)
    (fun _ => Iff.rfl)
  simp only [if_false, mul_zero, add_zero] at key
  omega

end Double

/-! ### Multiplication certificates -/

section Mul

open Classical

variable {W : Type} [Finite W] {Le : W → W → Prop}

/-- The previous row of a Horner scheme, shifted up by one position: the bit
`w` of twice the row above `q`. -/
def Shift (Le : W → W → Prop) (R : W → W → Prop) (q w : W) : Prop :=
  ∃ q' w', SuccPos Le (AllP W) q q' ∧ SuccPos Le (AllP W) w' w ∧ R q' w'

/-- A multiplication certificate: the rows `R q` of the Horner scheme computing
`X * Y` from the top bit of `Y` down, each row `R q = 2 R (q+1) + Y q · X`
computed by ripple-carry addition with the carries `C q`, without overflow. -/
structure MulCert (Le : W → W → Prop) (X Y : W → Prop) (R C : W → W → Prop) : Prop where
  row : ∀ q w, R q w ↔ Xor (Shift Le R q w) (Xor (Y q ∧ X w) (C q w))
  carry : ∀ q w w', SuccPos Le (AllP W) w w' →
    (C q w' ↔ maj (Shift Le R q w) (Y q ∧ X w) (C q w))
  bot : ∀ q w, MinPos Le (AllP W) w → ¬ C q w
  top : ∀ q w, MaxPos Le (AllP W) w → ¬ maj (Shift Le R q w) (Y q ∧ X w) (C q w)
  dbl : ∀ q q' w, SuccPos Le (AllP W) q q' → MaxPos Le (AllP W) w → ¬ R q' w

open Classical in
/-- One row: the ripple-carry addition. -/
private theorem row_value (hlin : IsLinOrd Le) {X Y : W → Prop} {R C : W → W → Prop}
    (hc : MulCert Le X Y R C) (q : W) :
    binNum Le (AllP W) (R q) =
      binNum Le (AllP W) (Shift Le R q) + (if Y q then binNum Le (AllP W) X else 0) := by
  have key := binNum_ripple hlin (a := Shift Le R q) (b := fun w => Y q ∧ X w) (s := R q)
    (Nat.card W) (AllP W) (C q) False False ncard_allP
    (fun p _ => hc.row q p)
    (fun p p' hpp' => hc.carry q p p' hpp')
    (fun p hp => iff_false_intro (hc.bot q p hp))
    (fun p hp => iff_of_false id (hc.top q p hp))
    (fun _ => Iff.rfl)
  simp only [if_false, mul_zero, add_zero] at key
  rw [key]
  congr 1
  by_cases hy : Y q
  · rw [if_pos hy]
    exact binNum_congr fun w => ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
  · rw [if_neg hy]
    rw [binNum_congr (b' := fun _ => False) fun w => ⟨fun h => hy h.1, False.elim⟩, binNum_bot]

/-- The shifted row is twice the row above. -/
private theorem shift_value (hlin : IsLinOrd Le) {R : W → W → Prop}
    (hdbl : ∀ q q' w, SuccPos Le (AllP W) q q' → MaxPos Le (AllP W) w → ¬ R q' w)
    {N : ℕ} {e : Fin N → W} (he : BinEnum Le (AllP W) e) (i : Fin N) :
    binNum Le (AllP W) (Shift Le R (e i)) =
      if h : (i : ℕ) + 1 < N then 2 * binNum Le (AllP W) (R (e ⟨i + 1, h⟩)) else 0 := by
  split_ifs with h
  · refine binNum_double hlin _ _ (fun w => ?_) (fun w hw => hdbl _ _ w
      ((he.succ_iff i ⟨i + 1, h⟩).mpr rfl) hw)
    constructor
    · rintro ⟨q', w', hq', hw', hR⟩
      obtain ⟨k, rfl⟩ := he.surj q'
      have := (he.succ_iff i k).mp hq'
      have hk : k = ⟨i + 1, h⟩ := Fin.ext this
      subst hk
      exact ⟨w', hw', hR⟩
    · rintro ⟨w', hw', hR⟩
      exact ⟨_, w', (he.succ_iff i ⟨i + 1, h⟩).mpr rfl, hw', hR⟩
  · rw [binNum_congr (b' := fun _ => False), binNum_bot]
    intro w
    refine ⟨fun ⟨q', _, hq', _⟩ => ?_, False.elim⟩
    obtain ⟨k, rfl⟩ := he.surj q'
    have := (he.succ_iff i k).mp hq'
    omega

/-- The tail of `Y` from the index `i`, as a sum of place values. -/
noncomputable def ytail {N : ℕ} (e : Fin N → W) (Y : W → Prop) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico i N, if h : j < N then (if Y (e ⟨j, h⟩) then 2 ^ j else 0) else 0

theorem ytail_succ {N : ℕ} (e : Fin N → W) (Y : W → Prop) (i : ℕ) (hi : i < N) :
    ytail e Y i = (if Y (e ⟨i, hi⟩) then 2 ^ i else 0) + ytail e Y (i + 1) := by
  unfold ytail
  rw [Finset.sum_eq_sum_Ico_succ_bot hi, dif_pos hi]

theorem ytail_zero {N : ℕ} {e : Fin N → W} (he : BinEnum Le (AllP W) e) (Y : W → Prop) :
    ytail e Y 0 = binNum Le (AllP W) Y := by
  rw [he.binNum_eq_sum, ytail, ← Finset.range_eq_Ico,
    ← Fin.sum_univ_eq_sum_range (fun j => if h : j < N then (if Y (e ⟨j, h⟩) then 2 ^ j else 0)
      else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dif_pos i.2]

theorem ytail_top {N : ℕ} (e : Fin N → W) (Y : W → Prop) : ytail e Y N = 0 := by
  simp [ytail]

theorem MulCert.sound_aux (hlin : IsLinOrd Le) {X Y : W → Prop} {R C : W → W → Prop}
    (hc : MulCert Le X Y R C) {N : ℕ} {e : Fin N → W} (he : BinEnum Le (AllP W) e) :
    ∀ k : ℕ, ∀ i : Fin N, (i : ℕ) + k + 1 = N →
      binNum Le (AllP W) (R (e i)) * 2 ^ (i : ℕ) = binNum Le (AllP W) X * ytail e Y i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [row_value hlin hc, shift_value hlin hc.dbl he, dif_neg (by omega),
      ytail_succ e Y i i.2, show (i : ℕ) + 1 = N by omega, ytail_top]
    split_ifs <;> ring
  | succ k ih =>
    intro i hi
    have hlt : (i : ℕ) + 1 < N := by omega
    have h2 := ih ⟨i + 1, hlt⟩ (by simp; omega)
    rw [row_value hlin hc, shift_value hlin hc.dbl he, dif_pos hlt, ytail_succ e Y i i.2]
    simp only at h2
    rw [pow_succ] at h2
    split_ifs <;> nlinarith [h2]

/-- **Soundness of a multiplication certificate**: the bottom row is the
product. -/
theorem MulCert.sound (hlin : IsLinOrd Le) {X Y : W → Prop} {R C : W → W → Prop}
    (hc : MulCert Le X Y R C) (q : W) (hq : MinPos Le (AllP W) q) :
    binNum Le (AllP W) (R q) = binNum Le (AllP W) X * binNum Le (AllP W) Y := by
  obtain ⟨e, he⟩ := exists_binEnum hlin
  obtain ⟨i, rfl⟩ := he.surj q
  have hi0 := (he.minPos_iff i).mp hq
  have hN : 0 < Nat.card W := i.pos
  have := hc.sound_aux hlin he (Nat.card W - 1 - i) i (by omega)
  rw [hi0, pow_zero, mul_one] at this
  rw [this, ytail_zero he]

/-- The value of the row of index `i` in the canonical certificate. -/
noncomputable def rowVal {N : ℕ} (e : Fin N → W) (x : ℕ) (Y : W → Prop) (i : ℕ) : ℕ :=
  x * ∑ j ∈ Finset.Ico i N, if h : j < N then (if Y (e ⟨j, h⟩) then 2 ^ (j - i) else 0) else 0

theorem rowVal_succ {N : ℕ} (e : Fin N → W) (x : ℕ) (Y : W → Prop) (i : ℕ) (hi : i < N) :
    rowVal e x Y i = (if Y (e ⟨i, hi⟩) then x else 0) + 2 * rowVal e x Y (i + 1) := by
  unfold rowVal
  rw [Finset.sum_eq_sum_Ico_succ_bot hi, dif_pos hi, Nat.sub_self, pow_zero, mul_add]
  congr 1
  · split_ifs <;> simp
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := (Finset.mem_Ico.mp hj).1
    split_ifs
    · rw [show j - i = (j - (i + 1)) + 1 by omega, pow_succ]; ring
    · simp
    · simp

theorem rowVal_zero {N : ℕ} {e : Fin N → W} (he : BinEnum Le (AllP W) e) (x : ℕ)
    (Y : W → Prop) : rowVal e x Y 0 = x * binNum Le (AllP W) Y := by
  rw [← ytail_zero he, rowVal, ytail]
  congr 1

theorem rowVal_top {N : ℕ} (e : Fin N → W) (x : ℕ) (Y : W → Prop) : rowVal e x Y N = 0 := by
  simp [rowVal]

theorem rowVal_le {N : ℕ} (e : Fin N → W) (x : ℕ) (Y : W → Prop) :
    ∀ i, i ≤ N → 2 ^ i * rowVal e x Y i ≤ rowVal e x Y 0 := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := rowVal_succ e x Y i (by omega)
    calc 2 ^ (i + 1) * rowVal e x Y (i + 1) = 2 ^ i * (2 * rowVal e x Y (i + 1)) := by ring
      _ ≤ 2 ^ i * rowVal e x Y i := Nat.mul_le_mul_left _ (by omega)
      _ ≤ rowVal e x Y 0 := h1

theorem binNum_and_const (Y : Prop) (X : W → Prop) :
    binNum Le (AllP W) (fun w => Y ∧ X w) = if Y then binNum Le (AllP W) X else 0 := by
  by_cases hy : Y
  · rw [if_pos hy]
    exact binNum_congr fun w => ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
  · rw [if_neg hy]
    rw [binNum_congr (b' := fun _ => False) fun w => ⟨fun h => hy h.1, False.elim⟩, binNum_bot]

theorem MulCert.exists_aux (hlin : IsLinOrd Le) (X Y : W → Prop) {N : ℕ} {e : Fin N → W}
    (he : BinEnum Le (AllP W) e)
    (hlt : binNum Le (AllP W) X * binNum Le (AllP W) Y < 2 ^ N) :
    ∃ R C : W → W → Prop, MulCert Le X Y R C := by
  have hcard : Nat.card W = N := he.card_eq
  obtain ⟨x, hx⟩ : ∃ x, binNum Le (AllP W) X = x := ⟨_, rfl⟩
  rw [hx] at hlt
  let v : ℕ → ℕ := rowVal e x Y
  have hv0 : v 0 = x * binNum Le (AllP W) Y := rowVal_zero he x Y
  have hvlt : ∀ i, i ≤ N → v i < 2 ^ N := by
    intro i hi
    have := rowVal_le e x Y i hi
    have h1 : v i ≤ 2 ^ i * v i := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos i)
    show v i < 2 ^ N
    simp only [v] at h1 hv0 ⊢
    omega
  have hvlt1 : ∀ i, 1 ≤ i → i ≤ N → v i < 2 ^ (N - 1) := by
    intro i h1 hi
    have := rowVal_le e x Y i hi
    have h2 : 2 * v i ≤ 2 ^ i * v i := Nat.mul_le_mul_right _ (by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h1)
    have hN1 : 2 ^ N = 2 * 2 ^ (N - 1) := by
      rw [← pow_succ']; congr 1; omega
    show v i < 2 ^ (N - 1)
    simp only [v] at h2 hv0 ⊢
    omega
  -- the inverse of the enumeration
  have hsurj := he.surj
  let ix : W → Fin N := fun q => Classical.choose (hsurj q)
  have hix : ∀ q, q = e (ix q) := fun q => Classical.choose_spec (hsurj q)
  have hixe : ∀ i, ix (e i) = i := fun i => he.injective (hix (e i)).symm
  let R : W → W → Prop := fun q w => (v (ix q)).testBit (ix w)
  have hRval : ∀ q, binNum Le (AllP W) (R q) = v (ix q) := by
    intro q
    refine he.binNum_eq_of_testBit _ (hvlt _ (ix q).2.le) _ fun p => ?_
    simp only [R, hixe]
  have hdbl : ∀ q q' w, SuccPos Le (AllP W) q q' → MaxPos Le (AllP W) w → ¬ R q' w := by
    intro q q' w hqq' hw
    obtain ⟨i, rfl⟩ := he.surj q
    obtain ⟨j, rfl⟩ := he.surj q'
    obtain ⟨k, rfl⟩ := he.surj w
    have h1 := (he.succ_iff i j).mp hqq'
    have h2 := (he.maxPos_iff k).mp hw
    simp only [R, hixe]
    have := hvlt1 j (by omega) j.2.le
    rw [show (k : ℕ) = N - 1 by omega, Nat.testBit_lt_two_pow this]
    simp
  have hsum : ∀ q, binNum Le (AllP W) (Shift Le R q) +
      binNum Le (AllP W) (fun w => Y q ∧ X w) = v (ix q) := by
    intro q
    obtain ⟨i, rfl⟩ := he.surj q
    rw [shift_value hlin hdbl he, binNum_and_const, hixe, hx]
    show _ = rowVal e x Y i
    rw [rowVal_succ e x Y i i.2]
    split_ifs with h h' h'
    · rw [hRval, hixe]; simp only [v]; ring
    · rw [hRval, hixe]; simp only [v]; ring
    · have hN : (i : ℕ) + 1 = N := by omega
      simp only [hN, rowVal_top]; ring
    · have hN : (i : ℕ) + 1 = N := by omega
      simp only [hN, rowVal_top]
  have hrip : ∀ q, ∃ s c : W → Prop,
      (∀ p, AllP W p → (s p ↔ Xor (Shift Le R q p) (Xor (Y q ∧ X p) (c p)))) ∧
      (∀ p p', SuccPos Le (AllP W) p p' → (c p' ↔ maj (Shift Le R q p) (Y q ∧ X p) (c p))) ∧
      (∀ p, MinPos Le (AllP W) p → (c p ↔ False)) ∧
      (∀ p, MaxPos Le (AllP W) p → ¬maj (Shift Le R q p) (Y q ∧ X p) (c p)) ∧
      binNum Le (AllP W) s = v (ix q) := by
    intro q
    obtain ⟨s, c, h1, h2, h3, h4, h5⟩ := exists_ripple hlin N (AllP W) (Shift Le R q)
      (fun w => Y q ∧ X w) False (by rw [ncard_allP, hcard])
      (by rw [if_neg not_false, add_zero, hsum]; exact hvlt _ (ix q).2.le)
    refine ⟨s, c, h1, h2, h3, h4, ?_⟩
    rw [h5, if_neg not_false, add_zero, hsum]
  choose S C hS using hrip
  refine ⟨R, C, ⟨fun q w => ?_, fun q w w' hw => (hS q).2.1 w w' hw,
    fun q w hw => ((hS q).2.2.1 w hw).mp, fun q w hw => (hS q).2.2.2.1 w hw, hdbl⟩⟩
  have hval : binNum Le (AllP W) (S q) = binNum Le (AllP W) (R q) := by
    rw [(hS q).2.2.2.2, hRval]
  have := binNum_inj_on hlin N (AllP W) (by rw [ncard_allP, hcard]) (S q) (R q) hval w trivial
  rw [← this]
  exact (hS q).1 w trivial

/-- **A multiplication certificate exists** when the product fits. -/
theorem MulCert.exists_of_lt (hlin : IsLinOrd Le) (X Y : W → Prop)
    (hlt : binNum Le (AllP W) X * binNum Le (AllP W) Y < 2 ^ Nat.card W) :
    ∃ R C : W → W → Prop, MulCert Le X Y R C := by
  obtain ⟨e, he⟩ := exists_binEnum hlin
  exact MulCert.exists_aux hlin X Y he hlt

end Mul

end RepairProof

namespace RepairProof

/-! ### Numbers of the instance, embedded at the bottom of a larger order -/

section Embed

variable {A W : Type} {le : A → A → Prop} {posn : A → Prop} {Le : W → W → Prop}

theorem bitRank_embed (hanti : ∀ u w, Le u w → Le w u → u = w)
    (f : A → W) (hinj : ∀ p q, posn p → posn q → f p = f q → p = q)
    (hord : ∀ p q, posn p → posn q → (Le (f p) (f q) ↔ le p q))
    (hseg : ∀ w, (∀ p, posn p → w ≠ f p) → ∀ p, posn p → Le (f p) w)
    {p : A} (hp : posn p) :
    bitRank Le (AllP W) (f p) = bitRank le posn p := by
  unfold bitRank
  have hset : {w : W | AllP W w ∧ Le w (f p) ∧ w ≠ f p} =
      f '' {q : A | posn q ∧ le q p ∧ q ≠ p} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨-, hle, hne⟩
      by_cases him : ∃ q, posn q ∧ w = f q
      · obtain ⟨q, hq, rfl⟩ := him
        exact ⟨q, ⟨hq, (hord q p hq hp).mp hle, fun h => hne (by rw [h])⟩, rfl⟩
      · push Not at him
        exact absurd (hanti _ _ hle (hseg w him p hp)) hne
    · rintro ⟨q, ⟨hq, hle, hne⟩, rfl⟩
      exact ⟨trivial, (hord q p hq hp).mpr hle, fun h => hne (hinj q p hq hp h)⟩
  rw [hset, Set.InjOn.ncard_image]
  rintro q ⟨hq, -⟩ q' ⟨hq', -⟩ h
  exact hinj q q' hq hq' h

theorem binNum_embed (hanti : ∀ u w, Le u w → Le w u → u = w)
    (f : A → W) (hinj : ∀ p q, posn p → posn q → f p = f q → p = q)
    (hord : ∀ p q, posn p → posn q → (Le (f p) (f q) ↔ le p q))
    (hseg : ∀ w, (∀ p, posn p → w ≠ f p) → ∀ p, posn p → Le (f p) w)
    (b : A → Prop) :
    binNum Le (AllP W) (fun w => ∃ p, posn p ∧ w = f p ∧ b p) = binNum le posn b := by
  unfold binNum
  have hset : {w : W | AllP W w ∧ ∃ p, posn p ∧ w = f p ∧ b p} = f '' {p : A | posn p ∧ b p} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨-, p, hp, rfl, hb⟩
      exact ⟨p, ⟨hp, hb⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hb⟩, rfl⟩
      exact ⟨trivial, p, hp, rfl, hb⟩
  rw [hset, finsum_mem_image]
  · exact finsum_mem_congr rfl fun p hp => by
      rw [bitRank_embed hanti f hinj hord hseg hp.1]
  · rintro q ⟨hq, -⟩ q' ⟨hq', -⟩ h
    exact hinj q q' hq hq' h

/-- A single position at the bottom is the number one. -/
theorem binNum_min [Finite W] (hlin : IsLinOrd Le) (b : W → Prop)
    (hb : ∀ w, b w ↔ MinPos Le (AllP W) w) (hne : Nonempty W) :
    binNum Le (AllP W) b = 1 := by
  obtain ⟨e, he⟩ := exists_binEnum hlin
  have hN : 0 < Nat.card W := Nat.card_pos
  rw [he.binNum_eq_sum, Finset.sum_eq_single ⟨0, hN⟩]
  · rw [if_pos ((hb _).mpr ((he.minPos_iff _).mpr rfl))]; simp
  · intro i _ hi
    rw [if_neg]
    rw [hb, he.minPos_iff]
    exact fun h => hi (Fin.ext h)
  · simp

end Embed

/-! ### Cardinality certificates -/

section Card

open Classical

variable {A : Type}

/-- `R` is a bijection between `X` and `Y`. -/
def IsBijRel (R : A → A → Prop) (X Y : A → Prop) : Prop :=
  (∀ x y, R x y → X x ∧ Y y) ∧ (∀ x, X x → ∃ y, R x y) ∧ (∀ y, Y y → ∃ x, R x y) ∧
    (∀ x y y', R x y → R x y' → y = y') ∧ (∀ x x' y, R x y → R x' y → x = x')

/-- `R` is an injection from `X` into `Y`, missing some element of `Y`. -/
def IsInjNS (R : A → A → Prop) (X Y : A → Prop) : Prop :=
  (∀ x y, R x y → X x ∧ Y y) ∧ (∀ x, X x → ∃ y, R x y) ∧
    (∀ x y y', R x y → R x y' → y = y') ∧ (∀ x x' y, R x y → R x' y → x = x') ∧
    (∃ y, Y y ∧ ∀ x, ¬ R x y)

theorem exists_bij_of_ncard_eq [Finite A] {X Y : A → Prop}
    (h : ({x | X x} : Set A).ncard = ({y | Y y} : Set A).ncard) : ∃ R, IsBijRel R X Y := by
  have h' : Nat.card ({x | X x} : Set A) = Nat.card ({y | Y y} : Set A) := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, h]
  let e : ({x | X x} : Set A) ≃ ({y | Y y} : Set A) :=
    (Finite.equivFin _).trans ((finCongr h').trans (Finite.equivFin _).symm)
  refine ⟨fun x y => ∃ hx : X x, (e ⟨x, hx⟩ : A) = y, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x y ⟨hx, rfl⟩
    exact ⟨hx, (e ⟨x, hx⟩).2⟩
  · intro x hx
    exact ⟨_, hx, rfl⟩
  · intro y hy
    refine ⟨(e.symm ⟨y, hy⟩ : A), (e.symm ⟨y, hy⟩).2, ?_⟩
    simp
  · rintro x y y' ⟨hx, rfl⟩ ⟨hx', rfl⟩
    rfl
  · rintro x x' y ⟨hx, rfl⟩ ⟨hx', h2⟩
    have := e.injective (Subtype.ext h2)
    exact (congrArg Subtype.val this).symm

theorem ncard_eq_of_bij [Finite A] {X Y : A → Prop} {R : A → A → Prop} (hR : IsBijRel R X Y) :
    ({x | X x} : Set A).ncard = ({y | Y y} : Set A).ncard := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hR
  refine Set.ncard_congr (fun x hx => Classical.choose (h2 x hx)) (fun x hx => ?_)
    (fun x x' hx hx' hxx' => ?_) (fun y hy => ?_)
  · exact (h1 _ _ (Classical.choose_spec (h2 x hx))).2
  · have a := Classical.choose_spec (h2 x hx)
    have b := Classical.choose_spec (h2 x' hx')
    rw [hxx'] at a
    exact h5 _ _ _ a b
  · obtain ⟨x, hx⟩ := h3 y hy
    have hX : X x := (h1 _ _ hx).1
    exact ⟨x, hX, h4 _ _ _ (Classical.choose_spec (h2 x hX)) hx⟩

theorem ncard_eq_iff_exists_bij [Finite A] {X Y : A → Prop} :
    ({x | X x} : Set A).ncard = ({y | Y y} : Set A).ncard ↔ ∃ R, IsBijRel R X Y :=
  ⟨exists_bij_of_ncard_eq, fun ⟨_, hR⟩ => ncard_eq_of_bij hR⟩

theorem ncard_lt_of_injNS [Finite A] {X Y : A → Prop} {R : A → A → Prop} (hR : IsInjNS R X Y) :
    ({x | X x} : Set A).ncard < ({y | Y y} : Set A).ncard := by
  obtain ⟨h1, h2, h4, h5, y₀, hy₀, hmiss⟩ := hR
  have hle : ({x | X x} : Set A).ncard ≤ (({y | Y y} : Set A) \ {y₀}).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun x => if hx : X x then Classical.choose (h2 x hx) else x)
      (fun x hx => ?_) (fun x hx x' hx' hxx' => ?_) (Set.toFinite _)
    · have hx' : X x := hx
      simp only [dif_pos hx']
      have := Classical.choose_spec (h2 x hx')
      refine ⟨(h1 _ _ this).2, fun h => ?_⟩
      have h' : Classical.choose (h2 x hx') = y₀ := h
      exact hmiss x (h' ▸ this)
    · have hx1 : X x := hx
      have hx2 : X x' := hx'
      simp only [dif_pos hx1, dif_pos hx2] at hxx'
      have a := Classical.choose_spec (h2 x hx1)
      have b := Classical.choose_spec (h2 x' hx2)
      rw [hxx'] at a
      exact h5 _ _ _ a b
  rw [Set.ncard_sdiff_singleton_of_mem (show y₀ ∈ ({y | Y y} : Set A) from hy₀)] at hle
  have hpos : 0 < ({y | Y y} : Set A).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨y₀, hy₀⟩
  omega

theorem exists_injNS_of_ncard_lt [Finite A] {X Y : A → Prop}
    (h : ({x | X x} : Set A).ncard < ({y | Y y} : Set A).ncard) : ∃ R, IsInjNS R X Y := by
  obtain ⟨T, hT, hTc⟩ := Set.exists_subset_card_eq (s := ({y | Y y} : Set A)) h.le
  obtain ⟨R, h1, h2, h3, h4, h5⟩ := exists_bij_of_ncard_eq (X := X) (Y := fun y => y ∈ T)
    (by rw [Set.setOf_mem_eq, hTc])
  have hne : T ≠ {y | Y y} := fun hc => by rw [hc] at hTc; omega
  obtain ⟨y₀, hy₀, hy₀T⟩ : ∃ y, Y y ∧ y ∉ T := by
    by_contra hcon
    push Not at hcon
    exact hne (Set.Subset.antisymm hT fun y hy => hcon y hy)
  refine ⟨R, fun x y hxy => ⟨(h1 x y hxy).1, hT (h1 x y hxy).2⟩, h2, h4, h5, y₀, hy₀,
    fun x hx => hy₀T (h1 x y₀ hx).2⟩

theorem ncard_lt_iff_exists_injNS [Finite A] {X Y : A → Prop} :
    ({x | X x} : Set A).ncard < ({y | Y y} : Set A).ncard ↔ ∃ R, IsInjNS R X Y :=
  ⟨exists_injNS_of_ncard_lt, fun ⟨_, hR⟩ => ncard_lt_of_injNS hR⟩

end Card

end RepairProof
