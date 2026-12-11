import Mathlib
import CslibFrontier.Computability.Complexity.Classes.Alternation.Game

/-!
# Counter-strategies of the quantifier game as sequences of blocks

The game `∃ x₀ ∀ y₀ ⋯ ∃ x_{n-1} ∀ y_{n-1}` with winning condition `P` (for the existential
player) on the word `x₀ y₀ x₁ y₁ ⋯` is lost by the existential player exactly when there is a
sequence of words `z₀, z₁, …` of length `2n` (the leaves of a universal strategy, in the
order of a binary counter on the `x`'s) such that:

* the first word has all `x`'s false, the last has all `x`'s true;
* consecutive words are related by `Step`: the `x`'s are incremented as a binary counter
  (with `x₀` the most significant bit), and `yᵢ` does not change when the increment leaves
  `x₀ … xᵢ` unchanged;
* no word satisfies `P`.
-/

namespace CRPQMin

open Cslib.Complexity

set_option linter.deprecated false

/-- The `i`-th existential bit of a play. -/
def xbit (z : List Bool) (i : ℕ) : Bool := z.getD (2 * i) false

/-- The `i`-th universal bit of a play. -/
def ybit (z : List Bool) (i : ℕ) : Bool := z.getD (2 * i + 1) false

open Classical in
/-- One step of the enumeration. -/
def Step (n : ℕ) (z z' : List Bool) : Prop :=
  ∀ i < n, xbit z' i = (if ∀ j, i < j → j < n → xbit z j = true then !xbit z i else xbit z i) ∧
    ((∃ j, i < j ∧ j < n ∧ xbit z j = false) → ybit z' i = ybit z i)

/-- A good sequence of plays: a winning strategy of the universal player. -/
def GoodZ (n : ℕ) (P : List Bool → Prop) (zs : List (List Bool)) : Prop :=
  zs ≠ [] ∧ (∀ z ∈ zs, z.length = 2 * n ∧ ¬ P z) ∧
  (∀ i < n, xbit (zs.getD 0 []) i = false) ∧
  (∀ i < n, xbit (zs.getD (zs.length - 1) []) i = true) ∧
  ∀ k, k + 1 < zs.length → Step n (zs.getD k []) (zs.getD (k + 1) [])

/-! ### Bits of a successor -/

theorem testBit_succ' (k q : ℕ) :
    (k + 1).testBit q = if (∀ r < q, k.testBit r = true) then !k.testBit q else k.testBit q := by
  induction q generalizing k with
  | zero =>
    simp only [Nat.testBit_zero, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, ite_true]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have : (k + 1) % 2 = 1 := by omega
      simp [h, this]
    · have : (k + 1) % 2 = 0 := by omega
      simp [h, this]
  | succ q ih =>
    rw [Nat.testBit_succ, Nat.testBit_succ]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have h1 : (k + 1) / 2 = k / 2 := by omega
      have h0 : k.testBit 0 = false := by simp [Nat.testBit_zero, h]
      have : ¬ ∀ r < q + 1, k.testBit r = true := fun H => by
        have := H 0 (by omega); rw [h0] at this; exact absurd this (by simp)
      rw [if_neg this, h1]
    · have h1 : (k + 1) / 2 = k / 2 + 1 := by omega
      have h0 : k.testBit 0 = true := by simp [Nat.testBit_zero, h]
      rw [h1, ih]
      have hiff : (∀ r < q + 1, k.testBit r = true) ↔ ∀ r < q, (k / 2).testBit r = true := by
        constructor
        · intro H r hr
          rw [Nat.testBit_div_two]; exact H (r + 1) (by omega)
        · intro H r hr
          rcases r with _ | r
          · exact h0
          · rw [← Nat.testBit_div_two]; exact H r (by omega)
      by_cases hc : ∀ r < q, (k / 2).testBit r = true
      · rw [if_pos hc, if_pos (hiff.2 hc)]
      · rw [if_neg hc, if_neg (fun H => hc (hiff.1 H))]

/-- If the `s` low bits of `l` are all set, the increment changes `l >>> s`. -/
theorem shiftRight_succ_of_low (l s : ℕ) (h : ∀ r < s, l.testBit r = true) :
    (l + 1) >>> s = (l >>> s) + 1 := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_shiftRight, testBit_succ', testBit_succ', Nat.testBit_shiftRight]
  have hiff : (∀ r < s + t, l.testBit r = true) ↔ ∀ r < t, (l >>> s).testBit r = true := by
    constructor
    · intro H r hr; rw [Nat.testBit_shiftRight]; exact H _ (by omega)
    · intro H r hr
      by_cases hrs : r < s
      · exact h r hrs
      · have := H (r - s) (by omega)
        rwa [Nat.testBit_shiftRight, show s + (r - s) = r by omega] at this
  by_cases hc : ∀ r < t, (l >>> s).testBit r = true
  · rw [if_pos (hiff.2 hc), if_pos hc]
  · rw [if_neg (fun H => hc (hiff.1 H)), if_neg hc]

/-- If the `s` low bits of `l` are not all set, the increment does not change `l >>> s`. -/
theorem shiftRight_succ_of_not_low (l s : ℕ) (h : ∃ r < s, l.testBit r = false) :
    (l + 1) >>> s = l >>> s := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_shiftRight, testBit_succ', Nat.testBit_shiftRight]
  obtain ⟨r, hr, hb⟩ := h
  have : ¬ ∀ r' < s + t, l.testBit r' = true := fun H => by
    have := H r (by omega); rw [hb] at this; exact absurd this (by simp)
  rw [if_neg this]

theorem prefix_iff_shift {n i k k' : ℕ} (hi : i < n) (hk : k < 2 ^ n) (hk' : k' < 2 ^ n) :
    (∀ i' ≤ i, k.testBit (n - 1 - i') = k'.testBit (n - 1 - i')) ↔
      k >>> (n - 1 - i) = k' >>> (n - 1 - i) := by
  constructor
  · intro H
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    by_cases ht : n - 1 - i + t < n
    · have := H (i - t) (by omega)
      rwa [show n - 1 - (i - t) = n - 1 - i + t by omega] at this
    · have h2 : 2 ^ n ≤ 2 ^ (n - 1 - i + t) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  · intro H i' hi'
    have := congrArg (fun x => x.testBit (i - i')) H
    simp only [Nat.testBit_shiftRight] at this
    rwa [show n - 1 - i + (i - i') = n - 1 - i' by omega] at this

/-! ### From a good sequence to a lost game -/

section Good

variable {n : ℕ} {P : List Bool → Prop} {zs : List (List Bool)}

theorem GoodZ.xbit_eq (hG : GoodZ n P zs) :
    ∀ k < zs.length, ∀ i < n, xbit (zs.getD k []) i = k.testBit (n - 1 - i) := by
  obtain ⟨_, _, hfirst, _, hstep⟩ := hG
  intro k
  induction k with
  | zero =>
    intro _ i hi
    rw [hfirst i hi, Nat.zero_testBit]
  | succ k ih =>
    intro hk i hi
    rw [((hstep k hk) i hi).1, testBit_succ', ih (by omega) i hi]
    have hiff : (∀ j, i < j → j < n → xbit (zs.getD k []) j = true) ↔
        ∀ r < n - 1 - i, k.testBit r = true := by
      constructor
      · intro H r hr
        have := H (n - 1 - r) (by omega) (by omega)
        rwa [ih (by omega) _ (by omega), show n - 1 - (n - 1 - r) = r by omega] at this
      · intro H j hij hjn
        rw [ih (by omega) _ hjn]; exact H _ (by omega)
    by_cases hc : ∀ r < n - 1 - i, k.testBit r = true
    · rw [if_pos (hiff.2 hc), if_pos hc]
    · rw [if_neg (fun H => hc (hiff.1 H)), if_neg hc]

theorem GoodZ.two_pow_le (hG : GoodZ n P zs) : 2 ^ n ≤ zs.length := by
  have hx := hG.xbit_eq
  obtain ⟨hne, _, _, hlast, _⟩ := hG
  have hlen : 0 < zs.length := List.length_pos_iff.mpr hne
  have hbits : ∀ r < n, (zs.length - 1).testBit r = true := by
    intro r hr
    have := hlast (n - 1 - r) (by omega)
    rwa [hx _ (by omega) _ (by omega), show n - 1 - (n - 1 - r) = r by omega] at this
  have hmod : (zs.length - 1) % 2 ^ n = 2 ^ n - 1 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < n
    · simp [hr, hbits r hr]
    · simp [hr]
  have := Nat.mod_le (zs.length - 1) (2 ^ n)
  have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

theorem GoodZ.ybit_eq_of_le (hG : GoodZ n P zs) {i : ℕ} (hi : i < n) :
    ∀ k k', k ≤ k' → k' < 2 ^ n → k >>> (n - 1 - i) = k' >>> (n - 1 - i) →
      ybit (zs.getD k []) i = ybit (zs.getD k' []) i := by
  have hx := hG.xbit_eq
  have hN := hG.two_pow_le
  have hstep := hG.2.2.2.2
  intro k k' hkk' hk'
  induction k', hkk' using Nat.le_induction with
  | base => intro _; rfl
  | succ l hkl ih =>
    intro hsh
    have hmono1 : k >>> (n - 1 - i) ≤ l >>> (n - 1 - i) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right hkl
    have hmono2 : l >>> (n - 1 - i) ≤ (l + 1) >>> (n - 1 - i) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_div_right (by omega)
    have hl : l >>> (n - 1 - i) = (l + 1) >>> (n - 1 - i) := by omega
    rw [ih (by omega) (by omega)]
    -- some later bit of `l` is clear
    have hex : ∃ j, i < j ∧ j < n ∧ xbit (zs.getD l []) j = false := by
      by_contra H
      push_neg at H
      have hlow : ∀ r < n - 1 - i, l.testBit r = true := by
        intro r hr
        have := H (n - 1 - r) (by omega) (by omega)
        rw [hx l (by omega) _ (by omega), show n - 1 - (n - 1 - r) = r by omega] at this
        simpa using this
      rw [shiftRight_succ_of_low l _ hlow] at hl
      omega
    exact (((hstep l (by omega)) i hi).2 hex).symm

theorem GoodZ.ybit_eq (hG : GoodZ n P zs) {i : ℕ} (hi : i < n) {k k' : ℕ}
    (hk : k < 2 ^ n) (hk' : k' < 2 ^ n)
    (h : ∀ i' ≤ i, k.testBit (n - 1 - i') = k'.testBit (n - 1 - i')) :
    ybit (zs.getD k []) i = ybit (zs.getD k' []) i := by
  rw [prefix_iff_shift hi hk hk'] at h
  rcases le_total k k' with hkk | hkk
  · exact hG.ybit_eq_of_le hi k k' hkk hk' h
  · exact (hG.ybit_eq_of_le hi k' k hkk hk h.symm).symm

theorem getD_eq_xbit_ybit (z : List Bool) (q : ℕ) :
    z.getD q false = if q % 2 = 0 then xbit z (q / 2) else ybit z (q / 2) := by
  unfold xbit ybit
  split_ifs with h
  · rw [show 2 * (q / 2) = q by omega]
  · rw [show 2 * (q / 2) + 1 = q by omega]

theorem take_eq_of_getD {l l' : List Bool} {t : ℕ} (hl : t ≤ l.length) (hl' : t ≤ l'.length)
    (h : ∀ q < t, l.getD q false = l'.getD q false) : l.take t = l'.take t := by
  apply List.ext_getElem
  · simp; omega
  · intro q h1 h2
    simp only [List.getElem_take]
    have := h q (by simp at h1; omega)
    rwa [List.getD_eq_getElem _ _ (by simp at h1; omega),
      List.getD_eq_getElem _ _ (by simp at h1; omega)] at this

theorem take_append_pair_eq {z z' : List Bool} {i : ℕ} {x y : Bool} (hz : 2 * i ≤ z.length)
    (hz' : 2 * i + 2 ≤ z'.length) (hpre : ∀ q < 2 * i, z.getD q false = z'.getD q false)
    (hx : z'.getD (2 * i) false = x) (hy : z'.getD (2 * i + 1) false = y) :
    z.take (2 * i) ++ [x, y] = z'.take (2 * i + 2) := by
  apply List.ext_getElem
  · simp; omega
  · intro q h1 h2
    simp only [List.length_append, List.length_take, List.length_cons, List.length_nil] at h1
    rw [List.getElem_take]
    by_cases hq : q < 2 * i
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
      have := hpre q hq
      rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
    · rw [List.getElem_append_right (by simp; omega)]
      have : q = 2 * i ∨ q = 2 * i + 1 := by omega
      rcases this with rfl | rfl
      · simp only [List.length_take, show min (2 * i) z.length = 2 * i by omega, Nat.sub_self,
          List.getElem_cons_zero]
        rw [← hx, List.getD_eq_getElem _ _ (by omega)]
      · simp only [List.length_take, show min (2 * i) z.length = 2 * i by omega,
          show 2 * i + 1 - 2 * i = 1 by omega, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [← hy, List.getD_eq_getElem _ _ (by omega)]

theorem GoodZ.not_alternation (hG : GoodZ n P zs) :
    ¬ Alternation true (List.replicate (2 * n) 1) P := by
  have hx := hG.xbit_eq
  have hN := hG.two_pow_le
  have hlen : ∀ k < zs.length, (zs.getD k []).length = 2 * n := fun k hk => by
    rw [List.getD_eq_getElem _ _ hk]; exact (hG.2.1 _ (List.getElem_mem hk)).1
  have hnP : ∀ k < zs.length, ¬ P (zs.getD k []) := fun k hk => by
    rw [List.getD_eq_getElem _ _ hk]; exact (hG.2.1 _ (List.getElem_mem hk)).2
  -- the claim, by induction on the number of remaining rounds
  have claim : ∀ d ≤ n, ∀ k < 2 ^ n, ¬ Alternation true (List.replicate (2 * d) 1)
      (fun v => P ((zs.getD k []).take (2 * (n - d)) ++ v)) := by
    intro d
    induction d with
    | zero =>
      intro _ k hk
      simp only [Nat.mul_zero, List.replicate_zero, alternation_nil, List.append_nil,
        Nat.sub_zero]
      rw [List.take_of_length_le (by rw [hlen k (by omega)])]
      exact hnP k (by omega)
    | succ d ih =>
      intro hd k hk
      rw [alternation_replicate_succ]
      push_neg
      intro x
      set i := n - (d + 1) with hi_def
      have hi : i < n := by omega
      -- the number whose bits are those of `k` above `i`, then `x`, then zeros
      let f : Fin n → Bool := fun r =>
        if n - 1 - r.val < i then k.testBit r.val else if n - 1 - r.val = i then x else false
      let k' := Nat.ofBits f
      have hk' : k' < 2 ^ n := Nat.ofBits_lt_two_pow f
      have hbit : ∀ i' < n, k'.testBit (n - 1 - i') =
          if i' < i then k.testBit (n - 1 - i') else if i' = i then x else false := by
        intro i' hi'
        rw [Nat.testBit_ofBits, dif_pos (by omega)]
        simp only [f, show n - 1 - (n - 1 - i') = i' by omega]
      refine ⟨ybit (zs.getD k' []) i, ?_⟩
      have key : (zs.getD k [] ).take (2 * (n - (d + 1))) ++
          [x, ybit (zs.getD k' []) i] = (zs.getD k' []).take (2 * (n - d)) := by
        rw [← hi_def, show n - d = i + 1 by omega, show 2 * (i + 1) = 2 * i + 2 by ring]
        apply take_append_pair_eq (by rw [hlen k (by omega)]; omega)
          (by rw [hlen k' (by omega)]; omega)
        · intro q hq
          rw [getD_eq_xbit_ybit, getD_eq_xbit_ybit]
          have hq2 : q / 2 < i := by omega
          split_ifs
          · rw [hx k (by omega) _ (by omega), hx k' (by omega) _ (by omega),
              hbit _ (by omega), if_pos hq2]
          · refine (hG.ybit_eq (by omega) (by omega) hk' fun i' hi' => ?_)
            rw [hbit _ (by omega), if_pos (by omega)]
        · change xbit _ i = x
          rw [hx k' (by omega) _ hi, hbit _ hi, if_neg (by omega), if_pos rfl]
        · rfl
      have := ih (by omega) k' hk'
      simpa only [← key, List.append_assoc, List.cons_append, List.nil_append] using this
  have := claim n le_rfl 0 (Nat.two_pow_pos n)
  simpa using this

end Good

/-! ### From a lost game to a good sequence -/

open Classical in
/-- The universal player's answer to `x` with `m` rounds left after it. -/
noncomputable def stratY (P : List Bool → Prop) (x : Bool) (m : ℕ) : Bool :=
  if h : ∃ y : Bool, ¬ Alternation true (List.replicate (2 * m) 1) (fun v => P (x :: y :: v))
  then h.choose else false

theorem stratY_spec (P : List Bool → Prop) (x : Bool) (m : ℕ)
    (h : ∃ y : Bool, ¬ Alternation true (List.replicate (2 * m) 1) (fun v => P (x :: y :: v))) :
    ¬ Alternation true (List.replicate (2 * m) 1) (fun v => P (x :: stratY P x m :: v)) := by
  unfold stratY
  rw [dif_pos h]
  exact h.choose_spec

/-- The universal player's answers along the existential moves `a`. -/
noncomputable def strat : (List Bool → Prop) → List Bool → List Bool
  | _, [] => []
  | P, x :: a => x :: stratY P x a.length :: strat (fun v => P (x :: stratY P x a.length :: v)) a

theorem length_strat : ∀ (P : List Bool → Prop) (a : List Bool),
    (strat P a).length = 2 * a.length
  | _, [] => rfl
  | P, x :: a => by
    simp only [strat, List.length_cons, length_strat _ a]; ring

theorem xbit_cons_cons (x y : Bool) (r : List Bool) (i : ℕ) :
    xbit (x :: y :: r) (i + 1) = xbit r i := by
  simp only [xbit, show 2 * (i + 1) = 2 * i + 1 + 1 by ring, List.getD_cons_succ]

theorem xbit_strat : ∀ (P : List Bool → Prop) (a : List Bool) (i : ℕ),
    xbit (strat P a) i = a.getD i false
  | _, [], i => by simp [strat, xbit]
  | P, x :: a, 0 => by simp [strat, xbit]
  | P, x :: a, i + 1 => by
    simp only [strat]
    rw [xbit_cons_cons, xbit_strat, List.getD_cons_succ]

theorem not_strat : ∀ (P : List Bool → Prop) (a : List Bool),
    ¬ Alternation true (List.replicate (2 * a.length) 1) P → ¬ P (strat P a)
  | P, [], h => by simpa [strat] using h
  | P, x :: a, h => by
    rw [List.length_cons, alternation_replicate_succ] at h
    push_neg at h
    have hy := h x
    simp only [strat]
    exact not_strat _ a (stratY_spec P x _ hy)

theorem take_strat : ∀ (P : List Bool → Prop) (a a' : List Bool) (t : ℕ),
    a.take t = a'.take t → a.length = a'.length →
      (strat P a).take (2 * t) = (strat P a').take (2 * t)
  | _, _, _, 0, _, _ => by simp
  | _, [], [], _ + 1, _, _ => rfl
  | _, [], _ :: _, _ + 1, h, _ => by simp at h
  | _, _ :: _, [], _ + 1, h, _ => by simp at h
  | P, x :: a, x' :: a', t + 1, h, hl => by
    simp only [List.take_succ_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [strat, hl]
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, List.take_succ_cons, List.take_succ_cons,
      take_strat _ a a' t h hl]
    rfl

/-- The existential moves numbered `k`, most significant first. -/
def bin (n k : ℕ) : List Bool := (List.range n).map fun i => k.testBit (n - 1 - i)

theorem getD_bin {n k i : ℕ} (hi : i < n) : (bin n k).getD i false = k.testBit (n - 1 - i) := by
  simp [bin, List.getD_eq_getElem?_getD, hi]

theorem length_bin (n k : ℕ) : (bin n k).length = n := by simp [bin]

theorem exists_goodZ {n : ℕ} {P : List Bool → Prop}
    (h : ¬ Alternation true (List.replicate (2 * n) 1) P) :
    ∃ zs, GoodZ n P zs := by
  let zs := (List.range (2 ^ n)).map fun k => strat P (bin n k)
  have hlen : zs.length = 2 ^ n := by simp [zs]
  have hget : ∀ k < 2 ^ n, zs.getD k [] = strat P (bin n k) := by
    intro k hk; simp [zs, List.getD_eq_getElem?_getD, hk]
  have hxb : ∀ k < 2 ^ n, ∀ i < n, xbit (zs.getD k []) i = k.testBit (n - 1 - i) := by
    intro k hk i hi; rw [hget k hk, xbit_strat, getD_bin hi]
  refine ⟨zs, ?_, ?_, ?_, ?_, ?_⟩
  · simp [zs]
  · intro z hz
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hz
    refine ⟨by rw [length_strat, length_bin], not_strat _ _ ?_⟩
    rwa [length_bin]
  · intro i hi; rw [hxb 0 (Nat.two_pow_pos n) i hi]; simp
  · intro i hi
    rw [hlen, hxb _ (by have := Nat.two_pow_pos n; omega) i hi, Nat.testBit_two_pow_sub_one]
    simp; omega
  · intro k hk i hi
    rw [hlen] at hk
    refine ⟨?_, fun ⟨j, hij, hjn, hj⟩ => ?_⟩
    · rw [hxb _ hk i hi, hxb _ (by omega) i hi, testBit_succ']
      have hiff : (∀ j, i < j → j < n → xbit (zs.getD k []) j = true) ↔
          ∀ r < n - 1 - i, k.testBit r = true := by
        constructor
        · intro H r hr
          have := H (n - 1 - r) (by omega) (by omega)
          rwa [hxb k (by omega) _ (by omega), show n - 1 - (n - 1 - r) = r by omega] at this
        · intro H j hij hjn
          rw [hxb k (by omega) _ hjn]; exact H _ (by omega)
      by_cases hc : ∀ r < n - 1 - i, k.testBit r = true
      · rw [if_pos (hiff.2 hc), if_pos hc]
      · rw [if_neg (fun H => hc (hiff.1 H)), if_neg hc]
    · rw [hxb k (by omega) j hjn] at hj
      have hsh : (k + 1) >>> (n - 1 - i) = k >>> (n - 1 - i) :=
        shiftRight_succ_of_not_low k _ ⟨n - 1 - j, by omega, hj⟩
      have hpre : (bin n (k + 1)).take (i + 1) = (bin n k).take (i + 1) := by
        have := (prefix_iff_shift hi (by omega) (by omega)).2 hsh
        apply List.ext_getElem
        · simp [length_bin]
        · intro q h1 h2
          simp only [List.length_take, length_bin] at h1
          simp only [List.getElem_take]
          rw [← List.getD_eq_getElem (d := false), ← List.getD_eq_getElem (d := false),
            getD_bin (by omega), getD_bin (by omega)]
          exact this q (by omega)
      have := take_strat P _ _ _ hpre (by rw [length_bin, length_bin])
      unfold ybit
      rw [hget _ hk, hget k (by omega)]
      have h1 : (strat P (bin n (k + 1))).getD (2 * i + 1) false =
          ((strat P (bin n (k + 1))).take (2 * (i + 1))).getD (2 * i + 1) false := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
          if_pos (by omega)]
      have h2 : (strat P (bin n k)).getD (2 * i + 1) false =
          ((strat P (bin n k)).take (2 * (i + 1))).getD (2 * i + 1) false := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
          if_pos (by omega)]
      rw [h1, h2, this]

/-- **The game is lost exactly when there is a good sequence.** -/
theorem exists_goodZ_iff {n : ℕ} {P : List Bool → Prop} :
    (∃ zs, GoodZ n P zs) ↔ ¬ Alternation true (List.replicate (2 * n) 1) P :=
  ⟨fun ⟨_, h⟩ => h.not_alternation, exists_goodZ⟩

end CRPQMin
