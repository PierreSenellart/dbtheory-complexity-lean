import Problem

/-!
# An aggregate operator whose bounded descending chain needs huge `mᵢ`

This file supports `REPORT.md`. It defines an aggregate operator `Fadv` that has a
bounded descending chain (with `s = 1`, `t = 0`), so it is a legitimate fixed part
`Problem.Param` of Lemma 7.3. It then shows that for this operator **every** number
`m` that can serve as the bound `mᵢ` of Definition 7.1 for the index `i` satisfies
`2 ^ (2 ^ i) ≤ m`. Its numerator therefore has at least `2 ^ i` bits.

The proof of Lemma 7.3 (Appendix K) puts `T(v, v, m_e)` with `e = 2|E|` into `db_G`.
For `Fadv`, and with the chain `s = 1`, `t = 0` used in the paper's proof, `db_G` then
contains a number with at least `2 ^ (2|E|)` bits, so the reduction is not polynomial.
Replacing `g` below by any faster-growing (even non-computable) function gives the same
conclusion with any bound.

The final theorem, `gap_any_chain`, shows the same for every chain `s, t` that `Fadv` has,
not only `s = 1`, `t = 0`.
-/

open Problem

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace GapWitness

/-- The growth threshold: `g i = 2 ^ (2 ^ i)`. -/
noncomputable def g (i : ℕ) : ℚ≥0 := 2 ^ (2 ^ i)

theorem two_le_g (i : ℕ) : 2 ≤ g i := by
  unfold g
  calc (2 : ℚ≥0) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (2 ^ i) := pow_le_pow_right₀ (by norm_num) (Nat.one_le_two_pow)

theorem g_mono {a b : ℕ} (h : a ≤ b) : g a ≤ g b :=
  pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

/-- The chain-shaped multisets `{{1, k#0}}`. -/
def IsChain (X : Multiset ℚ≥0) : Prop := ∃ k : ℕ, X = (1 : ℚ≥0) ::ₘ rep k 0

open Classical in
/-- The adversarial operator:
* `F({{1, k#0}}) = 1 / (k + 2)`;
* otherwise `F(X) = 1` if `X` has an element `≥ g(#0 in X)`, and `F(X) = 0` if not. -/
noncomputable def Fadv (X : Multiset ℚ≥0) : ℚ :=
  if IsChain X then 1 / ((Multiset.count 0 X : ℚ) + 2)
  else if ∃ x ∈ X, g (Multiset.count 0 X) ≤ x then 1 else 0

theorem count_chain (k : ℕ) : Multiset.count (0 : ℚ≥0) ((1 : ℚ≥0) ::ₘ rep k 0) = k := by
  simp [rep, Multiset.count_cons, Multiset.count_replicate]

theorem Fadv_chain (k : ℕ) : Fadv ((1 : ℚ≥0) ::ₘ rep k 0) = 1 / ((k : ℚ) + 2) := by
  unfold Fadv
  rw [if_pos ⟨k, rfl⟩, count_chain]

theorem Fadv_nonneg (X : Multiset ℚ≥0) : 0 ≤ Fadv X := by
  unfold Fadv
  split_ifs <;> positivity

/-- `Fadv` as an aggregate operator. -/
noncomputable def aggAdv : AggregateOperator where
  F := Fadv
  nonneg := fun X _ => Fadv_nonneg X

theorem desc : IsDescendingChain Fadv 1 0 := by
  intro i
  rw [Fadv_chain, Fadv_chain]
  push_cast
  apply one_div_lt_one_div_of_lt <;> [positivity; linarith]

/-- A multiset `rep j m + {{1, k#0}}` with `j > 0` and `m ∉ {0, 1}` is not chain-shaped. -/
theorem not_chain {j : ℕ} (hj : 0 < j) {m : ℚ≥0} (h0 : m ≠ 0) (h1 : m ≠ 1) (k : ℕ) :
    ¬ IsChain (rep j m + ((1 : ℚ≥0) ::ₘ rep k 0)) := by
  rintro ⟨k'', hk⟩
  have hm : m ∈ rep j m + ((1 : ℚ≥0) ::ₘ rep k 0) :=
    Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
  rw [hk] at hm
  simp [rep, Multiset.mem_replicate] at hm
  tauto

theorem mem_pad {x m : ℚ≥0} {j k : ℕ} (h : x ∈ rep j m + ((1 : ℚ≥0) ::ₘ rep k 0)) :
    x = m ∨ x = 1 ∨ x = 0 := by
  rcases Multiset.mem_add.mp h with h | h
  · exact Or.inl (Multiset.eq_of_mem_replicate h)
  rcases Multiset.mem_cons.mp h with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Multiset.eq_of_mem_replicate h))

theorem count_pad {j : ℕ} {m : ℚ≥0} (h0 : m ≠ 0) (k : ℕ) :
    Multiset.count 0 (rep j m + ((1 : ℚ≥0) ::ₘ rep k 0)) = k := by
  rw [Multiset.count_add, count_chain]
  simp [rep, Multiset.count_replicate, h0]

theorem bounded : IsBoundedChain Fadv 1 0 := by
  intro i
  refine ⟨g i, fun j hj k' k hkk hki => ?_⟩
  have h0 : g i ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (two_le_g i))
  have h1 : g i ≠ 1 := ne_of_gt (lt_of_lt_of_le (by norm_num) (two_le_g i))
  rw [Fadv_chain]
  unfold Fadv
  rw [if_neg (not_chain hj h0 h1 k), count_pad h0, if_pos]
  · have : (0 : ℚ) ≤ k' := Nat.cast_nonneg _
    rw [div_lt_one (by positivity)]
    linarith
  · exact ⟨g i, Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)),
      g_mono hki⟩

/-- `Fadv` has a bounded descending chain. -/
theorem hasBDC : HasBoundedDescendingChain Fadv := ⟨1, 0, desc, bounded⟩

/-- A legitimate fixed part of Lemma 7.3 (any constants `c₁`, `c₂`). -/
noncomputable def paramAdv (c₁ c₂ : ℕ) : Param := ⟨aggAdv, hasBDC, c₁, c₂⟩

/-- **Every** admissible `mᵢ` for the chain `s = 1`, `t = 0` of `Fadv` is at least
`2 ^ (2 ^ i)`. Only the instance `j = 1`, `k' = k = i` of Definition 7.1 is used. -/
theorem m_large (i : ℕ) (m : ℚ≥0)
    (h : ∀ j : ℕ, 0 < j → ∀ k' k : ℕ, k' ≤ k → k ≤ i →
      Fadv ((1 : ℚ≥0) ::ₘ rep k' 0) < Fadv (rep j m + ((1 : ℚ≥0) ::ₘ rep k 0))) :
    g i ≤ m := by
  have hi := h 1 one_pos i i le_rfl le_rfl
  rw [Fadv_chain] at hi
  have hpos : (0 : ℚ) < 1 / ((i : ℚ) + 2) := by positivity
  by_cases h0 : m = 0
  · subst h0
    have : rep 1 (0 : ℚ≥0) + ((1 : ℚ≥0) ::ₘ rep i 0) = (1 : ℚ≥0) ::ₘ rep (i + 1) 0 := by
      simp only [rep, Multiset.replicate_one, Multiset.singleton_add]
      rw [Multiset.replicate_succ, Multiset.cons_swap]
    rw [this, Fadv_chain] at hi
    push_cast at hi
    have : 1 / ((i : ℚ) + 1 + 2) < 1 / ((i : ℚ) + 2) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  by_cases h1 : m = 1
  · -- two copies of `1`: not chain-shaped, and no element reaches `g i ≥ 2`
    subst h1
    have hnc : ¬ IsChain (rep 1 (1 : ℚ≥0) + ((1 : ℚ≥0) ::ₘ rep i 0)) := by
      rintro ⟨k'', hk⟩
      have := congrArg (Multiset.count (1 : ℚ≥0)) hk
      simp [rep, Multiset.count_cons, Multiset.count_replicate] at this
    unfold Fadv at hi
    rw [if_neg hnc, count_pad one_ne_zero, if_neg] at hi
    · linarith
    · rintro ⟨x, hx, hgx⟩
      have := two_le_g i
      rcases mem_pad hx with rfl | rfl | rfl
      · exact absurd (this.trans hgx) (by norm_num)
      · exact absurd (this.trans hgx) (by norm_num)
      · exact absurd (this.trans hgx) (by norm_num)
  · unfold Fadv at hi
    rw [if_neg (not_chain one_pos h0 h1 i), count_pad h0] at hi
    split_ifs at hi with hx
    · obtain ⟨x, hx, hgx⟩ := hx
      have := two_le_g i
      rcases mem_pad hx with rfl | rfl | rfl
      · exact hgx
      · exact absurd (this.trans hgx) (by norm_num)
      · exact absurd (this.trans hgx) (by norm_num)
    · linarith

/-- Consequently the numerator of every admissible `mᵢ` has at least `2 ^ i + 1` bits
(`Problem.natBits` counts `⌊log₂ n⌋ + 1` bits), and so `Problem.ratBits mᵢ > 2 ^ i`. -/
theorem m_bits (i : ℕ) (m : ℚ≥0)
    (h : ∀ j : ℕ, 0 < j → ∀ k' k : ℕ, k' ≤ k → k ≤ i →
      Fadv ((1 : ℚ≥0) ::ₘ rep k' 0) < Fadv (rep j m + ((1 : ℚ≥0) ::ₘ rep k 0))) :
    2 ^ i < ratBits (m : ℚ) := by
  have hm := m_large i m h
  -- `2 ^ (2 ^ i) ≤ m ≤ num m`
  have hq : ((2 : ℚ) ^ (2 ^ i)) ≤ (m : ℚ) := by
    unfold g at hm
    exact_mod_cast hm
  have hnum : (m : ℚ) ≤ ((m : ℚ).num.natAbs : ℚ) := by
    have hnn : (0 : ℚ) ≤ m := m.2
    have hn0 : 0 ≤ (m : ℚ).num := Rat.num_nonneg.mpr hnn
    rw [Nat.cast_natAbs, abs_of_nonneg hn0]
    have := Rat.num_div_den (m : ℚ)
    have hd : (1 : ℚ) ≤ (m : ℚ).den := by exact_mod_cast (m : ℚ).den_pos
    calc (m : ℚ) = (m : ℚ).num / (m : ℚ).den := this.symm
      _ ≤ (m : ℚ).num / 1 := by
          apply div_le_div_of_nonneg_left (by exact_mod_cast hn0) one_pos hd
      _ = (m : ℚ).num := by simp
  have hN : 2 ^ (2 ^ i) ≤ (m : ℚ).num.natAbs := by
    have : ((2 ^ (2 ^ i) : ℕ) : ℚ) ≤ ((m : ℚ).num.natAbs : ℚ) := by
      push_cast; linarith
    exact_mod_cast this
  have hlog : 2 ^ i ≤ Nat.log2 (m : ℚ).num.natAbs := by
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by norm_num) hN
  unfold ratBits natBits
  omega

/-- The same holds for *every* bounded descending chain `s, t` of `Fadv`. Such a chain
has `s = 1`, `t = 0` (`chain_shape`), so `m_bits` applies to it. -/
theorem chain_shape (s t : ℚ≥0) (h : IsDescendingChain Fadv s t) : s = 1 ∧ t = 0 := by
  -- the values `F({{s, i#t}})` are pairwise distinct, while every non-chain value is `0` or
  -- `1`; so some `{{s, i#t}}` is chain-shaped, and two of them are, hence `s = 1`, `t = 0`.
  have hval : ∀ X, ¬ IsChain X → Fadv X = 0 ∨ Fadv X = 1 := by
    intro X hX
    unfold Fadv
    rw [if_neg hX]
    split_ifs <;> simp
  have hanti : StrictAnti (fun i : ℕ => Fadv (s ::ₘ rep i t)) := strictAnti_nat_of_succ_lt h
  -- among the indices 0, 1, 2, at most two values are in {0, 1}
  have hchain : ∃ i, IsChain (s ::ₘ rep (i + 1) t) := by
    by_contra hne
    simp only [not_exists] at hne
    have a := hval _ (hne 0)
    have b := hval _ (hne 1)
    have c := hval _ (hne 2)
    have hab := hanti (show (1 : ℕ) < 2 by norm_num)
    have hbc := hanti (show (2 : ℕ) < 3 by norm_num)
    simp only [] at hab hbc
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
      simp only [zero_add] at a b c <;> linarith
  obtain ⟨i, k, hk⟩ := hchain
  -- `s ::ₘ (t ::ₘ rep i t) = 1 ::ₘ rep k 0`
  have hs : s ∈ (1 : ℚ≥0) ::ₘ rep k 0 := hk ▸ Multiset.mem_cons_self _ _
  have ht : t ∈ (1 : ℚ≥0) ::ₘ rep k 0 :=
    hk ▸ Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
  have hc1 := congrArg (Multiset.count (1 : ℚ≥0)) hk
  simp only [rep, Multiset.mem_cons, Multiset.mem_replicate] at hs ht
  simp only [rep, Multiset.count_cons, Multiset.count_replicate] at hc1
  rcases hs with rfl | ⟨-, rfl⟩ <;> rcases ht with rfl | ⟨-, rfl⟩
  · simp at hc1
  · exact ⟨rfl, rfl⟩
  · -- `s = 0`, `t = 1`: the count of `1` is `i + 1` on the left and `1` on the right,
    -- so `i = 0`; then the left has no `0` but the right contains `0`s only if `k > 0`
    simp at hc1
    have hc0 := congrArg (Multiset.count (0 : ℚ≥0)) hk
    simp [rep, Multiset.count_cons, Multiset.count_replicate] at hc0
    subst hc1
    -- now the chain is `{{0, 1}}`, and `F({{0}}) > F({{0, 1}}) > F({{0, 1, 1}})`
    -- where `{{0}}` and `{{0,1,1}}` are not chain-shaped (they have no or two `1`s)
    have hn0 : ¬ IsChain ((0 : ℚ≥0) ::ₘ rep 0 1) := by
      rintro ⟨k', hk'⟩
      have := congrArg (Multiset.count (1 : ℚ≥0)) hk'
      simp [rep, Multiset.count_cons, Multiset.count_replicate] at this
    have hn2 : ¬ IsChain ((0 : ℚ≥0) ::ₘ rep 2 1) := by
      rintro ⟨k', hk'⟩
      have := congrArg (Multiset.count (1 : ℚ≥0)) hk'
      simp [rep, Multiset.count_cons, Multiset.count_replicate] at this
    have e0 : Fadv ((0 : ℚ≥0) ::ₘ rep 0 1) = 0 := by
      unfold Fadv
      rw [if_neg hn0, if_neg]
      rintro ⟨x, hx, hgx⟩
      simp [rep] at hx
      subst hx
      exact absurd (lt_of_lt_of_le (by norm_num) ((two_le_g _).trans hgx)) (lt_irrefl _)
    have := h 0
    rw [e0] at this
    have := Fadv_nonneg ((0 : ℚ≥0) ::ₘ rep (0 + 1) 1)
    linarith
  · -- `s = t = 0`: no `1` on the left
    simp at hc1

/-- The conclusion for every chain of `Fadv`: whatever bounded descending chain
`s, t` of `Fadv` is used, every admissible `mᵢ` has more than `2 ^ i` bits. -/
theorem gap_any_chain (s t : ℚ≥0) (hd : IsDescendingChain Fadv s t) (i : ℕ) (m : ℚ≥0)
    (h : ∀ j : ℕ, 0 < j → ∀ k' k : ℕ, k' ≤ k → k ≤ i →
      Fadv (s ::ₘ rep k' t) < Fadv (rep j m + (s ::ₘ rep k t))) :
    2 ^ i < ratBits (m : ℚ) := by
  obtain ⟨rfl, rfl⟩ := chain_shape s t hd
  exact m_bits i m h

end GapWitness

#print axioms GapWitness.hasBDC
#print axioms GapWitness.gap_any_chain
