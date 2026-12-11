import Proof.WalkFacts

/-!
# Reading a digit of a sum of powers, and bounding the number of simple walks
-/

namespace Proof

open Problem

/-- **Digit extraction.** If fewer than `2 ^ m` terms are summed, the digit of weight `2 ^ (m K)`
in base `2 ^ m` of `∑ 2 ^ (m W x)` is the number of terms with `W x = K`. -/
theorem digit_sum {ι : Type} (S : Finset ι) (W : ι → ℕ) (m K : ℕ) (hS : S.card < 2 ^ m) :
    ((∑ x ∈ S, 2 ^ (m * W x)) / 2 ^ (m * K)) % 2 ^ m = (S.filter fun x => W x = K).card := by
  classical
  set lo := S.filter fun x => W x < K
  set eq := S.filter fun x => W x = K
  set hi := S.filter fun x => K < W x
  have hsplit : ∑ x ∈ S, 2 ^ (m * W x) =
      ∑ x ∈ lo, 2 ^ (m * W x) + ∑ x ∈ eq, 2 ^ (m * W x) + ∑ x ∈ hi, 2 ^ (m * W x) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun x => W x < K)]
    rw [← Finset.sum_filter_add_sum_filter_not (S.filter fun x => ¬ W x < K) (fun x => W x = K)]
    simp only [Finset.filter_filter, lo, eq, hi]
    rw [add_assoc]
    congr 2
    · exact congrArg (fun t => ∑ x ∈ t, 2 ^ (m * W x))
        (Finset.filter_congr fun x _ => by omega)
    · exact congrArg (fun t => ∑ x ∈ t, 2 ^ (m * W x))
        (Finset.filter_congr fun x _ => by omega)
  have heq : ∑ x ∈ eq, 2 ^ (m * W x) = eq.card * 2 ^ (m * K) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx => by
      rw [(Finset.mem_filter.1 hx).2, one_mul]
  have hhi : ∑ x ∈ hi, 2 ^ (m * W x) = 2 ^ (m * K) * (2 ^ m * ∑ x ∈ hi, 2 ^ (m * (W x - K - 1))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := (Finset.mem_filter.1 hx).2
    rw [← pow_add, ← pow_add]
    congr 1
    have : W x = K + 1 + (W x - K - 1) := by omega
    conv_lhs => rw [this]
    ring
  have hlo : ∑ x ∈ lo, 2 ^ (m * W x) < 2 ^ (m * K) := by
    by_cases hK : K = 0
    · have : lo = ∅ := by
        ext x; simp [lo, hK]
      rw [this, Finset.sum_empty]; positivity
    · have hle : ∑ x ∈ lo, 2 ^ (m * W x) ≤ lo.card * 2 ^ (m * (K - 1)) := by
        rw [Finset.card_eq_sum_ones, Finset.sum_mul]
        refine Finset.sum_le_sum fun x hx => ?_
        rw [one_mul]
        exact Nat.pow_le_pow_right (by norm_num)
          (Nat.mul_le_mul_left _ (by have := (Finset.mem_filter.1 hx).2; omega))
      have hcard : lo.card < 2 ^ m := (Finset.card_filter_le _ _).trans_lt hS
      calc ∑ x ∈ lo, 2 ^ (m * W x) ≤ lo.card * 2 ^ (m * (K - 1)) := hle
        _ < 2 ^ m * 2 ^ (m * (K - 1)) := Nat.mul_lt_mul_of_pos_right hcard (by positivity)
        _ = 2 ^ (m * K) := by
          rw [← pow_add]; congr 1
          have : K = K - 1 + 1 := by omega
          conv_rhs => rw [this]
          ring
  rw [hsplit, heq, hhi]
  have : ∑ x ∈ lo, 2 ^ (m * W x) + eq.card * 2 ^ (m * K) +
      2 ^ (m * K) * (2 ^ m * ∑ x ∈ hi, 2 ^ (m * (W x - K - 1))) =
      ∑ x ∈ lo, 2 ^ (m * W x) +
        2 ^ (m * K) * (eq.card + 2 ^ m * ∑ x ∈ hi, 2 ^ (m * (W x - K - 1))) := by ring
  rw [this, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo, zero_add,
    Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt ((Finset.card_filter_le _ _).trans_lt hS)

/-! ### Bounding the number of simple walks -/

/-- The lists of length at most `N` of elements of `X`. -/
noncomputable def allL (X : Finset Fact) : ℕ → Finset (List Fact)
  | 0 => {[]}
  | N + 1 => insert [] ((X ×ˢ allL X N).image fun p => p.1 :: p.2)

lemma card_allL (X : Finset Fact) : ∀ N, (allL X N).card ≤ (X.card + 1) ^ N
  | 0 => by simp [allL]
  | N + 1 => by
    classical
    rw [allL]
    refine (Finset.card_insert_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := X ×ˢ allL X N) (f := fun p => p.1 :: p.2)
    rw [Finset.card_product] at h1
    have h2 := card_allL X N
    have h3 : 1 ≤ (X.card + 1) ^ N := Nat.one_le_pow _ _ (by omega)
    calc _ ≤ X.card * (allL X N).card + 1 := by omega
      _ ≤ X.card * (X.card + 1) ^ N + (X.card + 1) ^ N := by
        have := Nat.mul_le_mul_left X.card h2; omega
      _ = (X.card + 1) ^ (N + 1) := by ring

lemma mem_allL (X : Finset Fact) : ∀ (l : List Fact) (N : ℕ), l.length ≤ N →
    (∀ x ∈ l, x ∈ X) → l ∈ allL X N
  | [], 0, _, _ => by simp [allL]
  | [], N + 1, _, _ => by simp [allL]
  | x :: l, 0, h, _ => by simp at h
  | x :: l, N + 1, h, hX => by
    classical
    rw [allL, Finset.mem_insert, Finset.mem_image]
    right
    exact ⟨(x, l), Finset.mem_product.2 ⟨hX x (by simp),
      mem_allL X l N (by simp at h; omega) fun y hy => hX y (by simp [hy])⟩, rfl⟩

theorem card_swFin_le (X : Finset Fact) (a b : ℕ) :
    (swFin X a b).card ≤ (X.card + 1) ^ X.card := by
  refine le_trans (Finset.card_le_card ?_) (card_allL X X.card)
  intro fs hfs
  rw [mem_swFin] at hfs
  refine mem_allL X fs X.card ?_ hfs.2
  classical
  rw [← List.toFinset_card_of_nodup hfs.1.nodup]
  exact Finset.card_le_card fun x hx => hfs.2 x (List.mem_toFinset.1 hx)

lemma pow_lt_two_pow {E E0 : ℕ} (h : E ≤ E0) : (E + 1) ^ E < 2 ^ ((E0 + 1) ^ 2) := by
  have h1 : E + 1 ≤ 2 ^ E := Nat.lt_two_pow_self
  calc (E + 1) ^ E ≤ (2 ^ E) ^ E := Nat.pow_le_pow_left h1 _
    _ = 2 ^ (E * E) := by rw [← pow_mul]
    _ < 2 ^ ((E0 + 1) ^ 2) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

end Proof
