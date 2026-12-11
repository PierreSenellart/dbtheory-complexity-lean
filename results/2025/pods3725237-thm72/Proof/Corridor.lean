import Proof.PartB
import DescriptiveComplexity.Problems.Wide.CorridorHard

/-!
# The numeric corridor is the wide corridor

For an instance whose order is linear, with `ds` its digits in increasing order, the corridor
of the wide tile system can be tiled iff the numeric corridor `IsNumCorr` can.
-/

namespace VM

open DescriptiveComplexity FirstOrder Language

variable {A : Type}

/-! ## Bits -/

theorem exists_bits : ∀ (m : ℕ) (f : ℕ → Bool), ∃ k < 2 ^ m, ∀ j < m, k.testBit j = f j
  | 0, _ => ⟨0, by simp, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | m + 1, f => by
    obtain ⟨k, hk, hbits⟩ := exists_bits m f
    by_cases hm : f m = true
    · refine ⟨2 ^ m + k, by rw [pow_succ]; omega, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j m with hlt | hge
      · rw [Nat.testBit_two_pow_add_gt hlt, hbits j hlt]
      · have : j = m := by omega
        subst this
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hk, hm]; rfl
    · refine ⟨k, by rw [pow_succ]; omega, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j m with hlt | hge
      · exact hbits j hlt
      · have : j = m := by omega
        subst this
        rw [Nat.testBit_lt_two_pow hk]
        simpa using hm

/-! ## Addresses as sets of digits -/

variable (ds : List A)

/-- The set of digits of the address of cell `k`. -/
def posSet (k : ℕ) : A → Prop := fun y => y ∈ ds ∧ addr ds k y = true

open Classical in
theorem exists_posSet (hnd : ds.Nodup) (s : A → Prop) (hs : ∀ x, s x → x ∈ ds) :
    ∃ k < 2 ^ ds.length, posSet ds k = s := by
  obtain ⟨k, hk, hbits⟩ := exists_bits ds.length fun j =>
    decide (∃ y, ds[ds.length - 1 - j]? = some y ∧ s y)
  refine ⟨k, hk, funext fun y => propext ?_⟩
  have key : ∀ i (hi : i < ds.length), addr ds k ds[i] = decide (s ds[i]) := by
    intro i hi
    rw [addr_get ds hnd k hi, hbits _ (by omega)]
    have e : ds.length - 1 - (ds.length - 1 - i) = i := by omega
    rw [e]
    simp [hi]
  constructor
  · rintro ⟨hy, hy1⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    rw [key i hi] at hy1
    simpa using hy1
  · intro hy
    have hy' := hs y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy'
    exact ⟨hy', by rw [key i hi]; simpa using hy⟩

theorem posSet_inj (hnd : ds.Nodup) {k k' : ℕ} (hk : k < 2 ^ ds.length) (hk' : k' < 2 ^ ds.length)
    (h : posSet ds k = posSet ds k') : k = k' := by
  refine addr_inj ds hnd hk hk' fun d hd => ?_
  have := congrFun h d
  simp only [posSet, hd, true_and] at this
  exact Bool.eq_iff_iff.mpr (by rw [this])

/-! ## The order on addresses -/

variable {ds}

/-- The digits are listed in strictly increasing order. -/
def SortedBy (le : A → A → Prop) (ds : List A) : Prop :=
  ∀ i j (hi : i < ds.length) (hj : j < ds.length), i < j → le ds[i] ds[j] ∧ ¬le ds[j] ds[i]

theorem wmSetLe_posSet (le : A → A → Prop) (hnd : ds.Nodup) (hsort : SortedBy le ds)
    {k k' : ℕ} (hk : k < 2 ^ ds.length) (hk' : k' < 2 ^ ds.length) :
    WMSetLe le (posSet ds k) (posSet ds k') ↔ k ≤ k' := by
  constructor
  · rintro (h | ⟨x, hagree, hx, hx'⟩)
    · exact le_of_eq (posSet_inj ds hnd hk hk' (funext fun y => propext (h y)))
    · obtain ⟨hxm, hx1⟩ := hx'
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hxm
      have hx0 : addr ds k ds[m] = false := by
        by_contra hc
        exact hx ⟨hxm, by simpa using hc⟩
      refine le_of_lt (Nat.lt_of_testBit (ds.length - 1 - m) ?_ ?_ fun j hj => ?_)
      · rw [← addr_get ds hnd k hm]; exact hx0
      · rw [← addr_get ds hnd k' hm]; exact hx1
      · by_cases hjN : j < ds.length
        · rw [addr_testBit ds hnd k hjN, addr_testBit ds hnd k' hjN]
          have hlt : ds.length - 1 - j < m := by omega
          have := hagree ds[ds.length - 1 - j] (hsort _ _ (by omega) hm hlt)
          simp only [posSet, List.getElem_mem, true_and] at this
          exact Bool.eq_iff_iff.mpr this
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega) (by omega))),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hk' (Nat.pow_le_pow_right (by omega) (by omega)))]
  · intro hle
    rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · right
      have hne : k ^^^ k' ≠ 0 := by
        intro h0
        have : k = k' := Nat.eq_of_testBit_eq fun j => by
          have := congrArg (fun n => n.testBit j) h0
          simp only [Nat.testBit_xor, Nat.zero_testBit] at this
          cases h1 : k.testBit j <;> cases h2 : k'.testBit j <;> simp_all
        omega
      obtain ⟨i, hi1, hiabove⟩ := Nat.exists_most_significant_bit hne
      rw [Nat.testBit_xor] at hi1
      have hagree : ∀ j, i < j → k.testBit j = k'.testBit j := by
        intro j hj
        have := hiabove j hj
        rw [Nat.testBit_xor] at this
        cases h1 : k.testBit j <;> cases h2 : k'.testBit j <;> simp_all
      have hki : k.testBit i = false := by
        by_contra hc
        have hc' : k.testBit i = true := by simpa using hc
        have hk'i : k'.testBit i = false := by rw [hc'] at hi1; simpa using hi1
        have := Nat.lt_of_testBit i hk'i hc' fun j hj => (hagree j hj).symm
        omega
      have hk'i : k'.testBit i = true := by rw [hki] at hi1; simpa using hi1
      have hiN : i < ds.length := by
        by_contra hc
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hk' (Nat.pow_le_pow_right (by omega) (by omega)))]
          at hk'i
        cases hk'i
      refine ⟨ds[ds.length - 1 - i], fun y hyy => ?_, ?_, ?_⟩
      · obtain ⟨hyx, hxy⟩ := hyy
        by_cases hy : y ∈ ds
        · obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hy
          have hi'lt : i' < ds.length - 1 - i := by
            by_contra hc
            rcases Nat.lt_or_eq_of_le (not_lt.mp hc) with hgt | heq
            · exact (hsort _ _ (by omega) hi' hgt).2 hyx
            · have : ds[ds.length - 1 - i] = ds[i'] := by congr 1
              rw [this] at hxy hyx; exact hxy hyx
          simp only [posSet, List.getElem_mem, true_and]
          rw [addr_get ds hnd k hi', addr_get ds hnd k' hi', hagree _ (by omega)]
        · simp [posSet, hy]
      · rintro ⟨-, h1⟩
        rw [addr_get ds hnd k (by omega), show ds.length - 1 - (ds.length - 1 - i) = i by omega,
          hki] at h1
        cases h1
      · refine ⟨List.getElem_mem _, ?_⟩
        rw [addr_get ds hnd k' (by omega), show ds.length - 1 - (ds.length - 1 - i) = i by omega]
        exact hk'i
    · exact Or.inl fun _ => Iff.rfl

/-! ## The bottom row -/

theorem exists_max_idx (P : ℕ → Prop) : ∀ (N : ℕ), (∃ i < N, P i) →
    ∃ m < N, P m ∧ ∀ i < N, P i → i ≤ m
  | 0, ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero _)
  | N + 1, h => by
    by_cases hN : P N
    · exact ⟨N, by omega, hN, fun i hi _ => by omega⟩
    · obtain ⟨i, hi, hPi⟩ := h
      have hi' : i < N := by
        rcases Nat.lt_or_ge i N with h1 | h1
        · exact h1
        · have : i = N := by omega
          subst this; exact absurd hPi hN
      obtain ⟨m, hm, hPm, hmax⟩ := exists_max_idx P N ⟨i, hi', hPi⟩
      refine ⟨m, by omega, hPm, fun j hj hPj => ?_⟩
      rcases Nat.lt_or_ge j N with h1 | h1
      · exact hmax j h1 hPj
      · have : j = N := by omega
        subst this; exact absurd hPj hN

variable (S : TSys A)

/-- The address `α` is the segment cut by `x`, as a file segment. -/
def SegAt (ds : List A) (α : A → Bool) (x : A) : Prop :=
  ∀ y, (y ∈ ds ∧ α y = true) ↔ (S.le y x ∧ S.hasFirst y)

variable {S}

theorem seg_i (hdig : ∀ y, S.dig y ↔ y ∈ ds) (α : A → Bool) (x : A) :
    (segOK S x ∧ ∀ d ∈ ds, segBit S x d (α d)) ↔ S.hasFirst x ∧ SegAt S ds α x := by
  constructor
  · rintro ⟨⟨hx, hok⟩, hbits⟩
    refine ⟨hx, fun y => ⟨fun ⟨hy, hy1⟩ => (hbits y hy).mp hy1, fun ⟨h1, h2⟩ => ?_⟩⟩
    have hy : y ∈ ds := (hdig y).mp (hok y h2 h1)
    exact ⟨hy, (hbits y hy).mpr ⟨h1, h2⟩⟩
  · rintro ⟨hx, hseg⟩
    refine ⟨⟨hx, fun y hy hyx => (hdig y).mpr ((hseg y).mpr ⟨hyx, hy⟩).1⟩, fun d hd => ?_⟩
    constructor
    · intro h1; exact (hseg d).mp ⟨hd, h1⟩
    · intro h1; exact ((hseg d).mpr h1).2

theorem seg_unique (hlin : DescriptiveComplexity.IsLinOrd S.le) {α : A → Bool} {x x' : A}
    (hx : S.hasFirst x) (h : SegAt S ds α x) (hx' : S.hasFirst x') (h' : SegAt S ds α x') :
    x = x' := by
  have h1 := (h' x).mp ((h x).mpr ⟨hlin.1 x, hx⟩)
  have h2 := (h x').mp ((h' x').mpr ⟨hlin.1 x', hx'⟩)
  exact hlin.2.2.1 _ _ h1.1 h2.1

theorem viol_iff (hnd : ds.Nodup) (hsort : SortedBy S.le ds) (hdig : ∀ y, S.dig y ↔ y ∈ ds)
    (hlin : DescriptiveComplexity.IsLinOrd S.le) {α : A → Bool} (hα : ∃ e ∈ ds, α e = true) :
    Viol ds S α ↔ ¬∃ x, S.hasFirst x ∧ SegAt S ds α x := by
  constructor
  · rintro hv ⟨x, hx, hseg⟩
    rcases hv with ⟨e, he, he1, hvo | ⟨y, hy, hny, hye, -⟩⟩ |
        ⟨i, j, y, e, hij, hiy, hje, hy0, hyf, he1⟩
    · exact hvo ((hseg e).mp ⟨he, he1⟩).2
    · have hex := ((hseg e).mp ⟨he, he1⟩).1
      have := ((hseg y).mpr ⟨hlin.2.1 _ _ _ hye hex, hy⟩).1
      exact hny ((hdig y).mpr this)
    · have hjl : j < ds.length := by
        by_contra hc; rw [List.getElem?_eq_none (by omega)] at hje; cases hje
      have hjy : ds[i] = y := by
        rw [List.getElem?_eq_getElem (by omega)] at hiy; exact Option.some.inj hiy
      have hje' : ds[j] = e := by rw [List.getElem?_eq_getElem hjl] at hje; exact Option.some.inj hje
      have hex := ((hseg e).mp ⟨List.mem_of_getElem? hje, he1⟩).1
      have hye := (hsort i j (by omega) hjl hij).1
      rw [hjy, hje'] at hye
      have := ((hseg y).mpr ⟨hlin.2.1 _ _ _ hye hex, hyf⟩).2
      rw [hy0] at this; cases this
  · intro hno
    by_contra hnv
    apply hno
    obtain ⟨m, hm, hm1, hmax⟩ := exists_max_idx (fun i => ∃ h : i < ds.length, α ds[i] = true)
      ds.length (by
        obtain ⟨e, he, he1⟩ := hα
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
        exact ⟨i, hi, hi, he1⟩)
    obtain ⟨hm', hm1⟩ := hm1
    have hxf : S.hasFirst ds[m] := by
      by_contra hc
      exact hnv (Or.inl ⟨ds[m], List.getElem_mem _, hm1, Or.inl hc⟩)
    refine ⟨ds[m], hxf, fun y => ⟨fun ⟨hy, hy1⟩ => ?_, fun ⟨hyx, hyf⟩ => ?_⟩⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      have him := hmax i hi ⟨hi, hy1⟩
      refine ⟨?_, ?_⟩
      · rcases Nat.lt_or_eq_of_le him with hlt | rfl
        · exact (hsort i m hi hm hlt).1
        · exact hlin.1 _
      · by_contra hc
        exact hnv (Or.inl ⟨ds[i], List.getElem_mem _, hy1, Or.inl hc⟩)
    · by_cases hy : y ∈ ds
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
        refine ⟨hy, ?_⟩
        by_contra hc
        have hc' : α ds[i] = false := by simpa using hc
        rcases lt_trichotomy i m with hlt | rfl | hgt
        · exact hnv (Or.inr ⟨i, m, ds[i], ds[m], hlt, by simp [hi], by simp [hm], hc', hyf, hm1⟩)
        · rw [hc'] at hm1; cases hm1
        · exact (hsort m i hm hi hgt).2 hyx
      · have hne : y ≠ ds[m] := fun h => hy (h ▸ List.getElem_mem _)
        exact (hnv (Or.inl ⟨ds[m], List.getElem_mem _, hm1, Or.inr ⟨y, hyf,
          fun hd => hy ((hdig y).mp hd), hyx, hne⟩⟩)).elim

/-- **The bottom-row condition**: for a nonzero address, no bottom-row error means that the
tile is one the description allows there. -/
theorem botErr_iff (hnd : ds.Nodup) (hsort : SortedBy S.le ds) (hdig : ∀ y, S.dig y ↔ y ∈ ds)
    (hlin : DescriptiveComplexity.IsLinOrd S.le) {α : A → Bool} (hα : ∃ e ∈ ds, α e = true)
    (t : A) :
    ¬BotErr ds S α t ↔ (∃ x, SegAt S ds α x ∧ S.first x t) ∨
      ((∀ x u, SegAt S ds α x → ¬S.first x u) ∧ S.base t) := by
  unfold BotErr
  have key : ∀ x, (segOK S x ∧ (∀ d ∈ ds, segBit S x d (α d)) ∧ ¬S.first x t) ↔
      (S.hasFirst x ∧ SegAt S ds α x) ∧ ¬S.first x t := fun x => by
    rw [← and_assoc, seg_i hdig]
  simp only [key]
  by_cases hex : ∃ x, S.hasFirst x ∧ SegAt S ds α x
  · obtain ⟨x0, hx0, hseg0⟩ := hex
    have hnv : ¬Viol ds S α := fun hv => (viol_iff hnd hsort hdig hlin hα).mp hv ⟨x0, hx0, hseg0⟩
    constructor
    · intro hnb
      left
      refine ⟨x0, hseg0, ?_⟩
      by_contra hc
      exact hnb (Or.inl ⟨x0, ⟨hx0, hseg0⟩, hc⟩)
    · rintro (⟨x, hseg, hft⟩ | ⟨hall, -⟩) hb
      · rcases hb with ⟨x', ⟨hx', hseg'⟩, hnf⟩ | ⟨hv, -⟩
        · have := seg_unique hlin ⟨t, hft⟩ hseg hx' hseg'
          subst this; exact hnf hft
        · exact hnv hv
      · obtain ⟨u, hu⟩ := hx0
        exact hall x0 u hseg0 hu
  · have hv : Viol ds S α := (viol_iff hnd hsort hdig hlin hα).mpr hex
    constructor
    · intro hnb
      right
      refine ⟨fun x u hseg hfu => hex ⟨x, ⟨u, hfu⟩, hseg⟩, ?_⟩
      by_contra hc
      exact hnb (Or.inr ⟨hv, hc⟩)
    · rintro (⟨x, hseg, hft⟩ | ⟨-, hb⟩) hbe
      · exact hex ⟨x, ⟨t, hft⟩, hseg⟩
      · rcases hbe with ⟨x', ⟨hx', hseg'⟩, -⟩ | ⟨-, hnb⟩
        · exact hex ⟨x', hx', hseg'⟩
        · exact hnb hb

/-! ## The wide corridor -/

section Wide

variable [Language.wtile.Structure A]

variable (A) in
/-- The tile system of a wide-tile instance, read on its elements. -/
def tsysOf : TSys A where
  le := WTLe
  dig := WTDig
  tile := WTTile
  acc := WTAcc
  base := WTBase
  start := WTStart
  edgeL := WTEdgeL
  edgeR := WTEdgeR
  horiz := WTHoriz
  vert := WTVert
  first := WTFirst

/-- The position of cell `k`. -/
def posOf (ds : List A) (k : ℕ) : WPoint A := Sum.inl (posSet ds k)

variable (hnd : ds.Nodup) (hsort : SortedBy (WTLe (A := A)) ds) (hdig : ∀ y, WTDig y ↔ y ∈ ds)
include hnd hsort hdig

theorem posn_iff (p : WPoint A) :
    (wideTileData A).Posn p ↔ ∃ k < 2 ^ ds.length, p = posOf ds k := by
  constructor
  · intro hp
    rcases p with s | a
    · obtain ⟨k, hk, hks⟩ := exists_posSet ds hnd s fun x hx => (hdig x).mp (hp x hx)
      exact ⟨k, hk, by rw [posOf, hks]⟩
    · exact hp.elim
  · rintro ⟨k, -, rfl⟩ x hx
    exact (hdig x).mpr hx.1

theorem posn_posOf (k : ℕ) : (wideTileData A).Posn (posOf ds k) := fun x hx => (hdig x).mpr hx.1

theorem le_posOf {k k' : ℕ} (hk : k < 2 ^ ds.length) (hk' : k' < 2 ^ ds.length) :
    (wideTileData A).Le (posOf ds k) (posOf ds k') ↔ k ≤ k' :=
  wmSetLe_posSet _ hnd hsort hk hk'

theorem posOf_inj {k k' : ℕ} (hk : k < 2 ^ ds.length) (hk' : k' < 2 ^ ds.length)
    (h : posOf ds k = posOf ds k') : k = k' :=
  posSet_inj ds hnd hk hk' (Sum.inl_injective h)

theorem minPos_posOf {k : ℕ} (hk : k < 2 ^ ds.length) :
    MinPos (wideTileData A).Le (wideTileData A).Posn (posOf ds k) ↔ k = 0 := by
  constructor
  · rintro ⟨-, hmin⟩
    have := (le_posOf hnd hsort hdig hk (by positivity)).mp (hmin _ (posn_posOf hnd hsort hdig 0))
    omega
  · rintro rfl
    refine ⟨posn_posOf hnd hsort hdig 0, fun q hq => ?_⟩
    obtain ⟨k', hk', rfl⟩ := (posn_iff hnd hsort hdig q).mp hq
    exact (le_posOf hnd hsort hdig hk hk').mpr (Nat.zero_le _)

theorem maxPos_posOf {k : ℕ} (hk : k < 2 ^ ds.length) :
    MaxPos (wideTileData A).Le (wideTileData A).Posn (posOf ds k) ↔ k = 2 ^ ds.length - 1 := by
  have hW : 2 ^ ds.length - 1 < 2 ^ ds.length := by have := Nat.one_le_two_pow (n := ds.length); omega
  constructor
  · rintro ⟨-, hmax⟩
    have := (le_posOf hnd hsort hdig hW hk).mp (hmax _ (posn_posOf hnd hsort hdig _))
    omega
  · rintro rfl
    refine ⟨posn_posOf hnd hsort hdig _, fun q hq => ?_⟩
    obtain ⟨k', hk', rfl⟩ := (posn_iff hnd hsort hdig q).mp hq
    exact (le_posOf hnd hsort hdig hk' hk).mpr (by omega)

theorem succPos_posOf {k k' : ℕ} (hk : k < 2 ^ ds.length) (hk' : k' < 2 ^ ds.length) :
    SuccPos (wideTileData A).Le (wideTileData A).Posn (posOf ds k) (posOf ds k') ↔ k' = k + 1 := by
  constructor
  · rintro ⟨-, -, hle, hne, hbetw⟩
    have h1 := (le_posOf hnd hsort hdig hk hk').mp hle
    have h2 : k ≠ k' := fun h => hne (by rw [h])
    by_contra hc
    have hk1 : k + 1 < 2 ^ ds.length := by omega
    rcases hbetw _ (posn_posOf hnd hsort hdig (k + 1))
        ((le_posOf hnd hsort hdig hk hk1).mpr (by omega))
        ((le_posOf hnd hsort hdig hk1 hk').mpr (by omega)) with h | h
    · have := posOf_inj hnd hsort hdig hk1 hk h; omega
    · have := posOf_inj hnd hsort hdig hk1 hk' h; omega
  · rintro rfl
    refine ⟨posn_posOf hnd hsort hdig _, posn_posOf hnd hsort hdig _,
      (le_posOf hnd hsort hdig hk hk').mpr (by omega), fun h => ?_, fun r hr h1 h2 => ?_⟩
    · have := posOf_inj hnd hsort hdig hk hk' h; omega
    · obtain ⟨k'', hk'', rfl⟩ := (posn_iff hnd hsort hdig r).mp hr
      have := (le_posOf hnd hsort hdig hk hk'').mp h1
      have := (le_posOf hnd hsort hdig hk'' hk').mp h2
      rcases Nat.lt_or_ge k'' (k + 1) with h3 | h3
      · left; congr; omega
      · right; congr; omega

theorem firstTile_posOf (hlin : DescriptiveComplexity.IsLinOrd (WTLe (A := A))) {k : ℕ}
    (hk0 : 0 < k) (hk : k < 2 ^ ds.length) (t : A) :
    (wideTileData A).FirstTile (posOf ds k) (Sum.inr t) ↔ ¬BotErr ds (tsysOf A) (addr ds k) t := by
  have hα : ∃ e ∈ ds, addr ds k e = true := by
    by_contra hc
    push Not at hc
    have : AllZero ds (addr ds k) := fun d hd => by simpa using hc d hd
    rw [allZero_iff ds hnd hk] at this
    omega
  rw [botErr_iff (S := tsysOf A) hnd hsort hdig hlin hα t]
  have hseg : ∀ x, WMFileSeg WTLe WTHasFirst (posSet ds k) x ↔ SegAt (tsysOf A) ds (addr ds k) x :=
    fun x => Iff.rfl
  simp only [TileData.FirstTile, wideTileData, posOf, wtpFirst, hseg]
  constructor
  · rintro (⟨x, h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨x, h1, h2⟩
    · exact Or.inr ⟨fun x u hs hf => h1 (Sum.inr u) ⟨x, hs, hf⟩, h2⟩
  · rintro (⟨x, h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨x, h1, h2⟩
    · refine Or.inr ⟨fun u => ?_, h2⟩
      rcases u with u | u
      · exact id
      · rintro ⟨x, hs, hf⟩; exact h1 x u hs hf

omit hnd hsort hdig in
theorem wpMark_inr {R : A → Prop} {p : WPoint A} (h : wpMark R p) : ∃ a, p = Sum.inr a ∧ R a := by
  rcases p with s | a
  · exact h.elim
  · exact ⟨a, rfl, h⟩

open Classical in
/-- **Part C**: the wide corridor can be tiled iff the numeric corridor can. -/
theorem partC [Nonempty A] (hlin : DescriptiveComplexity.IsLinOrd (WTLe (A := A))) :
    (wideTileData A).CorridorTileable ↔ ∃ h τ, IsNumCorr ds (tsysOf A) h τ := by
  have hW1 : 2 ^ ds.length - 1 < 2 ^ ds.length := by
    have := Nat.one_le_two_pow (n := ds.length); omega
  constructor
  · rintro ⟨h, τ', htile, hfirst, hedgeL, hedgeR, hhoriz, hvert, hacc⟩
    let get : WPoint A → A := fun p => match p with
      | Sum.inr a => a
      | Sum.inl _ => Classical.arbitrary A
    have hget : ∀ r, r ≤ h → ∀ k, τ' r (posOf ds k) = Sum.inr (get (τ' r (posOf ds k))) ∧
        WTTile (get (τ' r (posOf ds k))) := by
      intro r hr k
      obtain ⟨a, ha, hta⟩ := wpMark_inr (htile r _ hr (posn_posOf hnd hsort hdig k))
      rw [ha]; exact ⟨rfl, hta⟩
    refine ⟨h, fun r k => get (τ' r (posOf ds k)), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro r hr k _; exact (hget r hr k).2
    · have := (hfirst _ (posn_posOf hnd hsort hdig 0)).1
        ((minPos_posOf hnd hsort hdig (by positivity)).mpr rfl)
      rw [(hget 0 (Nat.zero_le _) 0).1] at this
      exact this
    · intro k hk0 hk
      have := (hfirst _ (posn_posOf hnd hsort hdig k)).2
        (fun hm => by have := (minPos_posOf hnd hsort hdig hk).mp hm; omega)
      rw [(hget 0 (Nat.zero_le _) k).1] at this
      exact (firstTile_posOf hnd hsort hdig hlin hk0 hk _).mp this
    · intro r hr
      have := hedgeL r _ hr ((minPos_posOf hnd hsort hdig (by positivity)).mpr rfl)
      rw [(hget r hr 0).1] at this
      exact this
    · intro r hr
      have := hedgeR r _ hr ((maxPos_posOf hnd hsort hdig hW1).mpr rfl)
      rw [(hget r hr _).1] at this
      exact this
    · intro r hr k hk
      have := hhoriz r _ _ hr ((succPos_posOf hnd hsort hdig (by omega) hk).mpr rfl)
      rw [(hget r hr k).1, (hget r hr (k + 1)).1] at this
      exact this
    · intro r hr k hk
      have := hvert r _ hr (posn_posOf hnd hsort hdig k)
      rw [(hget r (by omega) k).1, (hget (r + 1) (by omega) k).1] at this
      exact this
    · obtain ⟨x, hx, hxa⟩ := hacc
      obtain ⟨k, hk, rfl⟩ := (posn_iff hnd hsort hdig x).mp hx
      refine ⟨k, hk, ?_⟩
      rw [(hget h le_rfl k).1] at hxa
      exact hxa
  · rintro ⟨h, τ, hT⟩
    let numOf : WPoint A → ℕ := fun p => Classical.epsilon fun k => k < 2 ^ ds.length ∧ p = posOf ds k
    have hnum : ∀ k, k < 2 ^ ds.length → numOf (posOf ds k) = k := by
      intro k hk
      have := Classical.epsilon_spec (p := fun k' => k' < 2 ^ ds.length ∧ posOf ds k = posOf ds k')
        ⟨k, hk, rfl⟩
      exact (posOf_inj hnd hsort hdig hk this.1 this.2).symm
    refine ⟨h, fun r p => Sum.inr (τ r (numOf p)), fun r x hr hx => ?_, fun x hx => ?_,
      fun r x hr hx => ?_, fun r x hr hx => ?_, fun r x x' hr hx => ?_, fun r x hr hx => ?_, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := (posn_iff hnd hsort hdig x).mp hx
      show WTTile _
      rw [hnum k hk]; exact hT.tile r hr k hk
    · obtain ⟨k, hk, rfl⟩ := (posn_iff hnd hsort hdig x).mp hx
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · obtain rfl := (minPos_posOf hnd hsort hdig hk).mp hm
        show WTStart _
        rw [hnum 0 hk]; exact hT.start
      · have hk0 : 0 < k := by
          rcases Nat.eq_zero_or_pos k with rfl | h0
          · exact absurd ((minPos_posOf hnd hsort hdig hk).mpr rfl) hm
          · exact h0
        simp only [hnum k hk]
        exact (firstTile_posOf hnd hsort hdig hlin hk0 hk _).mpr (hT.bot k hk0 hk)
    · obtain ⟨k, hk, rfl⟩ := (posn_iff hnd hsort hdig x).mp hx.1
      obtain rfl := (minPos_posOf hnd hsort hdig hk).mp hx
      show WTEdgeL _
      rw [hnum 0 hk]; exact hT.edgeL r hr
    · obtain ⟨k, hk, rfl⟩ := (posn_iff hnd hsort hdig x).mp hx.1
      obtain rfl := (maxPos_posOf hnd hsort hdig hk).mp hx
      show WTEdgeR _
      rw [hnum _ hk]; exact hT.edgeR r hr
    · obtain ⟨k, hk, rfl⟩ := (posn_iff hnd hsort hdig x).mp hx.1
      obtain ⟨k', hk', rfl⟩ := (posn_iff hnd hsort hdig x').mp hx.2.1
      obtain rfl := (succPos_posOf hnd hsort hdig hk hk').mp hx
      show WTHoriz _ _
      rw [hnum k hk, hnum (k + 1) hk']; exact hT.horiz r hr k hk'
    · obtain ⟨k, hk, rfl⟩ := (posn_iff hnd hsort hdig x).mp hx
      show WTVert _ _
      rw [hnum k hk]; exact hT.vert r hr k hk
    · obtain ⟨k, hk, hacc⟩ := hT.acc
      refine ⟨posOf ds k, posn_posOf hnd hsort hdig k, ?_⟩
      show WTAcc _
      rw [hnum k hk]; exact hacc

end Wide

end VM
