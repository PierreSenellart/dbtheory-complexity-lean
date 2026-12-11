import Proof.Assemble

/-!
# Bit length of the queried values

For an instance whose bags have at most `K` elements, all integers of absolute value at most
`V`, the Shapley value `q` satisfies `q · (n! · (2 · K!)) ∈ ℤ` and `|q| ≤ 2^n · 2V`
(`shapley_bound`), hence `encodeRat q < 2 ^ (4 (n + K + size V + 4)^2)` (`encodeRat_lt`).
-/

namespace Problem

open Finset

/-- `x` is an integer. -/
def IsInt (x : ℚ) : Prop := ∃ z : ℤ, x = z

namespace IsInt

theorem intCast (z : ℤ) : IsInt z := ⟨z, rfl⟩
theorem natCast (n : ℕ) : IsInt n := ⟨n, by simp⟩
theorem zero : IsInt 0 := ⟨0, by simp⟩
theorem add {x y : ℚ} : IsInt x → IsInt y → IsInt (x + y)
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b, by rw [ha, hb]; push_cast; ring⟩
theorem sub {x y : ℚ} : IsInt x → IsInt y → IsInt (x - y)
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a - b, by rw [ha, hb]; push_cast; ring⟩
theorem mul {x y : ℚ} : IsInt x → IsInt y → IsInt (x * y)
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a * b, by rw [ha, hb]; push_cast; ring⟩
theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℚ} (h : ∀ i ∈ s, IsInt (f i)) :
    IsInt (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem multiset_sum {B : Multiset ℚ} (h : ∀ b ∈ B, IsInt b) : IsInt B.sum := by
  induction B using Multiset.induction_on with
  | empty => simpa using zero
  | cons a B ih =>
    rw [Multiset.sum_cons]
    exact add (h a (Multiset.mem_cons_self _ _)) (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

theorem den_le {x : ℚ} {D : ℕ} (hD : 0 < D) (h : IsInt (x * D)) : x.den ≤ D := by
  obtain ⟨z, hz⟩ := h
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hx : x = Rat.divInt z D := by
    rw [Rat.divInt_eq_div]
    push_cast
    field_simp
    linarith
  have hdvd := Rat.den_dvd z D
  rw [← hx] at hdvd
  exact_mod_cast Int.le_of_dvd (by exact_mod_cast hD) hdvd

end IsInt

/-! ### Aggregates of bags of bounded integers -/

theorem mem_of_getD_sort {B : Multiset ℚ} {i : ℕ} (h : i < (B.sort (· ≤ ·)).length) :
    (B.sort (· ≤ ·)).getD i 0 ∈ B := by
  rw [List.getD_eq_getElem _ _ h, ← Multiset.mem_sort (r := (· ≤ ·))]
  exact List.getElem_mem h

theorem getD_sort_prop {B : Multiset ℚ} (Pr : ℚ → Prop) (h0 : Pr 0) (hB : ∀ b ∈ B, Pr b) (i : ℕ) :
    Pr ((B.sort (· ≤ ·)).getD i 0) := by
  by_cases hi : i < (B.sort (· ≤ ·)).length
  · exact hB _ (mem_of_getD_sort hi)
  · rw [List.getD_eq_default _ _ (not_lt.1 hi)]; exact h0

theorem Agg.eval_bound (α : Agg) (B : Multiset ℚ) (K V : ℕ) (hK : B.card ≤ K)
    (hB : ∀ b ∈ B, IsInt b ∧ |b| ≤ V) :
    IsInt (α.eval B * (2 * K.factorial : ℕ)) ∧ |α.eval B| ≤ V := by
  have hPr : ∀ (i : ℕ), IsInt ((B.sort (· ≤ ·)).getD i 0) ∧ |(B.sort (· ≤ ·)).getD i 0| ≤ V :=
    getD_sort_prop (fun x => IsInt x ∧ |x| ≤ V) ⟨IsInt.zero, by simp⟩ hB
  have hV : (0 : ℚ) ≤ V := by positivity
  have hmem : ∀ o : Option ℚ, (∀ a, o = some a → a ∈ B) →
      IsInt (o.getD 0) ∧ |o.getD 0| ≤ V := by
    intro o ho
    cases o with
    | none => exact ⟨IsInt.zero, by simpa using hV⟩
    | some a => exact hB a (ho a rfl)
  cases α with
  | min =>
    have := hmem ((B.sort (· ≤ ·)).head?) (fun a ha => by
      rw [← Multiset.mem_sort (r := (· ≤ ·))]; exact List.mem_of_mem_head? ha)
    exact ⟨IsInt.mul this.1 (IsInt.natCast _), this.2⟩
  | max =>
    have := hmem ((B.sort (· ≤ ·)).getLast?) (fun a ha => by
      rw [← Multiset.mem_sort (r := (· ≤ ·))]; exact List.mem_of_getLast? ha)
    exact ⟨IsInt.mul this.1 (IsInt.natCast _), this.2⟩
  | avg =>
    simp only [Agg.eval]
    split_ifs with hc
    · exact ⟨by simpa using IsInt.zero, by simpa using hV⟩
    · have hpos : 0 < B.card := Nat.pos_of_ne_zero hc
      have hdvd : B.card ∣ K.factorial := Nat.dvd_factorial hpos hK
      obtain ⟨m, hm⟩ := hdvd
      have hcq : (B.card : ℚ) ≠ 0 := by exact_mod_cast hc
      refine ⟨?_, ?_⟩
      · have : B.sum / (B.card : ℚ) * ((2 * K.factorial : ℕ) : ℚ) = B.sum * (2 * m : ℕ) := by
          rw [hm]; push_cast; field_simp
        rw [this]
        exact IsInt.mul (IsInt.multiset_sum fun b hb => (hB b hb).1) (IsInt.natCast _)
      · rw [abs_div, div_le_iff₀ (by positivity)]
        have hs : |B.sum| ≤ B.card * (V : ℚ) := by
          have := Multiset.abs_sum_le_sum_abs (s := B)
          refine this.trans ?_
          have h2 : (B.map fun b => |b|).sum ≤ (B.map fun _ => (V : ℚ)).sum :=
            Multiset.sum_map_le_sum_map _ _ fun b hb => (hB b hb).2
          simpa [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] using h2
        simpa [mul_comm] using hs
  | qnt q =>
    simp only [Agg.eval]
    split_ifs with hc
    · exact ⟨by simpa using IsInt.zero, by simpa using hV⟩
    · obtain ⟨h1, h1'⟩ := hPr (⌈q * B.card⌉₊ - 1)
      obtain ⟨h2, h2'⟩ := hPr (⌊q * B.card + 1⌋₊ - 1)
      refine ⟨?_, ?_⟩
      · have : ((B.sort (· ≤ ·)).getD (⌈q * B.card⌉₊ - 1) 0 +
            (B.sort (· ≤ ·)).getD (⌊q * B.card + 1⌋₊ - 1) 0) / 2 * ((2 * K.factorial : ℕ) : ℚ) =
            ((B.sort (· ≤ ·)).getD (⌈q * B.card⌉₊ - 1) 0 +
            (B.sort (· ≤ ·)).getD (⌊q * B.card + 1⌋₊ - 1) 0) * (K.factorial : ℕ) := by
          push_cast; ring
        rw [this]
        exact IsInt.mul (IsInt.add h1 h2) (IsInt.natCast _)
      · rw [abs_div, abs_two, div_le_iff₀ (by norm_num)]
        calc _ ≤ _ := abs_add_le _ _
          _ ≤ (V : ℚ) + V := add_le_add h1' h2'
          _ = V * 2 := by ring

/-! ### The Shapley value -/

theorem wt_mul_factorial (n k : ℕ) : wt n k * (n.factorial : ℚ) = (k.factorial * (n - k - 1).factorial : ℕ) := by
  unfold wt
  have : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

theorem wt_nonneg (n k : ℕ) : 0 ≤ wt n k := by unfold wt; positivity

theorem wt_le_one {n k : ℕ} (hk : k < n) : wt n k ≤ 1 := by
  unfold wt
  rw [div_le_one (by exact_mod_cast Nat.factorial_pos n)]
  have h1 : k.factorial * (n - k - 1).factorial ∣ (k + (n - k - 1)).factorial :=
    Nat.factorial_mul_factorial_dvd_factorial_add _ _
  have h2 : k + (n - k - 1) = n - 1 := by omega
  rw [h2] at h1
  have h3 := Nat.le_of_dvd (Nat.factorial_pos _) h1
  have h4 : (n - 1).factorial ≤ n.factorial := Nat.factorial_le (Nat.sub_le n 1)
  exact_mod_cast h3.trans h4

theorem card_lt_of_mem_powerset_erase {Dn C : Finset Fact} {f : Fact} (hf : f ∈ Dn)
    (hC : C ∈ (Dn.erase f).powerset) : C.card < Dn.card := by
  have := Finset.card_le_card (Finset.mem_powerset.1 hC)
  rw [Finset.card_erase_of_mem hf] at this
  have : 0 < Dn.card := Finset.card_pos.2 ⟨f, hf⟩
  omega

theorem abs_sum_powerset_le {Dn : Finset Fact} {f : Fact} (hf : f ∈ Dn) (F : Finset Fact → ℚ)
    (c : ℚ) (hF : ∀ C ∈ (Dn.erase f).powerset, |F C| ≤ c) :
    |∑ C ∈ (Dn.erase f).powerset, F C| ≤ 2 ^ Dn.card * c := by
  have hc : 0 ≤ c := by
    have := hF ∅ (Finset.empty_mem_powerset _)
    exact (abs_nonneg _).trans this
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum hF).trans ?_
  rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
  have : ((2 : ℚ) ^ (Dn.erase f).card) ≤ 2 ^ Dn.card := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Finset.card_erase_le)
  push_cast
  exact mul_le_mul_of_nonneg_right this hc

theorem shapley_bound (P : Param) (Dn Dx : Finset Fact) {f : Fact} (hf : f ∈ Dn) (K V : ℕ)
    (hbag : ∀ E ⊆ Dn ∪ Dx, (P.bag E).card ≤ K ∧ ∀ b ∈ P.bag E, IsInt b ∧ |b| ≤ V) :
    IsInt (P.shapley Dn Dx f * (Dn.card.factorial * (2 * K.factorial) : ℕ)) ∧
      |P.shapley Dn Dx f| ≤ 2 ^ Dn.card * (2 * V) := by
  have hev : ∀ E ⊆ Dn ∪ Dx, IsInt (P.eval E * (2 * K.factorial : ℕ)) ∧ |P.eval E| ≤ V :=
    fun E hE => Agg.eval_bound P.agg _ K V (hbag E hE).1 (hbag E hE).2
  have hsub : ∀ C ∈ (Dn.erase f).powerset, insert f C ∪ Dx ⊆ Dn ∪ Dx ∧ C ∪ Dx ⊆ Dn ∪ Dx := by
    intro C hC
    have hC' := Finset.mem_powerset.1 hC
    refine ⟨Finset.union_subset_union (Finset.insert_subset hf
      (hC'.trans (Finset.erase_subset _ _))) le_rfl,
      Finset.union_subset_union (hC'.trans (Finset.erase_subset _ _)) le_rfl⟩
  rw [Param.shapley_eq]
  constructor
  · rw [Finset.sum_mul]
    refine IsInt.sum _ fun C hC => ?_
    obtain ⟨h1, -⟩ := hev _ (hsub C hC).1
    obtain ⟨h2, -⟩ := hev _ (hsub C hC).2
    have : wt Dn.card C.card * (P.eval (insert f C ∪ Dx) - P.eval (C ∪ Dx)) *
        ((Dn.card.factorial * (2 * K.factorial) : ℕ) : ℚ) =
        (wt Dn.card C.card * (Dn.card.factorial : ℚ)) *
          (P.eval (insert f C ∪ Dx) * (2 * K.factorial : ℕ) -
            P.eval (C ∪ Dx) * (2 * K.factorial : ℕ)) := by push_cast; ring
    rw [this, wt_mul_factorial]
    exact IsInt.mul (IsInt.natCast _) (IsInt.sub h1 h2)
  · refine abs_sum_powerset_le hf _ _ fun C hC => ?_
    obtain ⟨-, h1⟩ := hev _ (hsub C hC).1
    obtain ⟨-, h2⟩ := hev _ (hsub C hC).2
    rw [abs_mul, abs_of_nonneg (wt_nonneg _ _)]
    have hw := wt_le_one (card_lt_of_mem_powerset_erase hf hC)
    have : |P.eval (insert f C ∪ Dx) - P.eval (C ∪ Dx)| ≤ 2 * V := by
      calc _ ≤ |P.eval (insert f C ∪ Dx)| + |P.eval (C ∪ Dx)| := abs_sub _ _
        _ ≤ 2 * V := by linarith
    calc wt Dn.card C.card * |P.eval (insert f C ∪ Dx) - P.eval (C ∪ Dx)|
        ≤ 1 * (2 * V) := mul_le_mul hw this (abs_nonneg _) zero_le_one
      _ = 2 * V := one_mul _

theorem qb_mem (P : Param) (E : Finset Fact) : P.qb E = 0 ∨ P.qb E = 1 := by
  unfold Param.qb; split_ifs <;> simp

theorem boolShapley_bound (P : Param) (Dn Dx : Finset Fact) {f : Fact} (hf : f ∈ Dn) :
    IsInt (P.boolShapley Dn Dx f * (Dn.card.factorial : ℕ)) ∧
      |P.boolShapley Dn Dx f| ≤ 2 ^ Dn.card * 1 := by
  have hq : ∀ E E', IsInt (P.qb E - P.qb E') ∧ |P.qb E - P.qb E'| ≤ 1 := by
    intro E E'
    rcases qb_mem P E with h | h <;> rcases qb_mem P E' with h' | h' <;> rw [h, h']
    · exact ⟨⟨0, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨-1, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨1, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨0, by norm_num⟩, by norm_num⟩
  rw [Param.boolShapley]
  constructor
  · rw [Finset.sum_mul]
    refine IsInt.sum _ fun C hC => ?_
    have : wt Dn.card C.card * (P.qb (insert f C ∪ Dx) - P.qb (C ∪ Dx)) *
        ((Dn.card.factorial : ℕ) : ℚ) =
        (wt Dn.card C.card * (Dn.card.factorial : ℚ)) *
          (P.qb (insert f C ∪ Dx) - P.qb (C ∪ Dx)) := by ring
    rw [this, wt_mul_factorial]
    exact IsInt.mul (IsInt.natCast _) (hq _ _).1
  · refine abs_sum_powerset_le hf _ _ fun C hC => ?_
    rw [abs_mul, abs_of_nonneg (wt_nonneg _ _)]
    exact mul_le_one₀ (wt_le_one (card_lt_of_mem_powerset_erase hf hC)) (abs_nonneg _) (hq _ _).2

/-! ### From the bounds to the bit length -/

theorem factorial_le_two_pow_sq (n : ℕ) : n.factorial ≤ 2 ^ (n * n) := by
  calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le n
    _ = 2 ^ (n * n) := by rw [← pow_mul]

theorem pair_lt (a b E : ℕ) (ha : a < 2 ^ E) (hb : b < 2 ^ E) : Nat.pair a b < 2 ^ (2 * E + 2) := by
  have h : Nat.pair a b < (a + b + 1) ^ 2 := by
    unfold Nat.pair
    split_ifs <;> nlinarith
  have h2 : a + b + 1 ≤ 2 ^ (E + 1) := by rw [pow_succ]; omega
  calc Nat.pair a b < (a + b + 1) ^ 2 := h
    _ ≤ (2 ^ (E + 1)) ^ 2 := Nat.pow_le_pow_left h2 2
    _ = 2 ^ (2 * E + 2) := by rw [← pow_mul]; ring_nf

/-- The exponent of the bit-length bound. -/
def bitBound (n K s : ℕ) : ℕ := 4 * (n + K + s + 4) ^ 2

theorem encodeRat_lt (q : ℚ) (n K W : ℕ)
    (hint : IsInt (q * (n.factorial * (2 * K.factorial) : ℕ))) (habs : |q| ≤ 2 ^ n * (2 * W)) :
    encodeRat q < 2 ^ bitBound n K W.size := by
  set D := n.factorial * (2 * K.factorial) with hD
  have hDpos : 0 < D := by positivity
  have hden : q.den ≤ D := IsInt.den_le hDpos hint
  set E := n * n + K * K + n + W.size + 3 with hE
  have hDle : D ≤ 2 ^ (n * n + 1 + K * K) := by
    rw [hD, pow_add, pow_add, pow_one]
    have := factorial_le_two_pow_sq n
    have := factorial_le_two_pow_sq K
    nlinarith [Nat.zero_le (2 ^ (n * n)), Nat.zero_le (2 ^ (K * K))]
  have hW : (W : ℚ) < 2 ^ W.size := by exact_mod_cast Nat.lt_size_self W
  have hnum : (q.num.natAbs : ℚ) ≤ 2 ^ n * (2 * W) * D := by
    have h1 : (q.num.natAbs : ℚ) = |q| * q.den := by
      rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
    rw [h1]
    exact mul_le_mul habs (by exact_mod_cast hden) (by positivity) (by positivity)
  have hnum' : q.num.natAbs < 2 ^ (E - 1) := by
    have : (2 : ℚ) ^ n * (2 * W) * D < 2 ^ (E - 1) := by
      have hEe : E - 1 = n + 1 + W.size + (n * n + 1 + K * K) := by omega
      rw [hEe, pow_add, pow_add, pow_add, pow_one]
      have hDq : (D : ℚ) ≤ 2 ^ (n * n + 1 + K * K) := by exact_mod_cast hDle
      have hp : (0 : ℚ) < 2 ^ n := by positivity
      have hp2 : (0 : ℚ) < 2 ^ (n * n + 1 + K * K) := by positivity
      have hD0 : (0 : ℚ) ≤ D := by positivity
      by_cases hW0 : W = 0
      · subst hW0; simp
      · have hWpos : (0 : ℚ) < W := by exact_mod_cast Nat.pos_of_ne_zero hW0
        calc (2 : ℚ) ^ n * (2 * W) * D ≤ 2 ^ n * (2 * W) * 2 ^ (n * n + 1 + K * K) := by
              gcongr
          _ < 2 ^ n * (2 * 2 ^ W.size) * 2 ^ (n * n + 1 + K * K) := by gcongr
          _ = _ := by ring
    exact_mod_cast lt_of_le_of_lt hnum this
  have ha : encodeInt q.num < 2 ^ E := by
    unfold encodeInt
    have h2 : 2 ^ E = 2 * 2 ^ (E - 1) := by
      rw [← pow_succ']; congr 1
    split_ifs <;> omega
  have hb : q.den < 2 ^ E := by
    calc q.den ≤ D := hden
      _ ≤ 2 ^ (n * n + 1 + K * K) := hDle
      _ < 2 ^ E := Nat.pow_lt_pow_right (by norm_num) (by omega)
  calc encodeRat q = Nat.pair (encodeInt q.num) q.den := rfl
    _ < 2 ^ (2 * E + 2) := pair_lt _ _ _ ha hb
    _ ≤ 2 ^ bitBound n K W.size := Nat.pow_le_pow_right (by norm_num) (by
        unfold bitBound; nlinarith)

theorem bitBound_mono {n K s n' K' s' : ℕ} (hn : n ≤ n') (hK : K ≤ K') (hs : s ≤ s') :
    bitBound n K s ≤ bitBound n' K' s' := by
  unfold bitBound
  have : n + K + s + 4 ≤ n' + K' + s' + 4 := by omega
  have := Nat.pow_le_pow_left this 2
  omega

end Problem
