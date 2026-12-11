import Problem

/-!
# An aggregate operator with a bounded descending chain whose bounds `mᵢ` are huge

Checked with `lake env lean report/Counterexample.lean` from the project root.

`F X = 2` if some element `q ∈ X` satisfies `q ≥ g (count 0 X)` where `g i = 2 ^ 2 ^ i`,
and `F X = 1 / (1 + count 0 X)` otherwise.

* `F` is a positive aggregate operator (`agg`).
* `F` has a bounded descending chain (`hasBDC`, with `s = 1`, `t = 0`, `mᵢ = 2 ^ 2 ^ i`).
* For *every* descending chain `(s, t)` of `F`, every number `m` that may serve as `mᵢ`
  in Definition 7.1 satisfies `2 ^ 2 ^ i ≤ m` (`bound_forces_huge`), so it has at least
  `2 ^ i` bits.
-/

namespace Counterexample

open Problem Classical

noncomputable section

def g (i : ℕ) : ℚ≥0 := 2 ^ (2 ^ i)

def F (X : Multiset ℚ≥0) : ℚ :=
  if ∃ q ∈ X, g (X.count 0) ≤ q then 2 else 1 / (1 + (X.count 0 : ℚ))

def agg : AggregateOperator :=
  ⟨F, fun X _ => by unfold F; split_ifs <;> positivity⟩

theorem g_ge_two (i : ℕ) : 2 ≤ g i := by
  unfold g
  calc (2 : ℚ≥0) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (2 ^ i) := pow_le_pow_right₀ (by norm_num) Nat.one_le_two_pow

theorem g_mono {a b : ℕ} (h : a ≤ b) : g a ≤ g b := by
  unfold g
  exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem F_le_two (X : Multiset ℚ≥0) : F X ≤ 2 := by
  unfold F
  split_ifs
  · exact le_rfl
  · have : (1 : ℚ) ≤ 1 + (X.count 0 : ℚ) := by simp
    calc 1 / (1 + (X.count 0 : ℚ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact this
      _ ≤ 2 := by norm_num

theorem F_small (X : Multiset ℚ≥0) (h : ¬ ∃ q ∈ X, g (X.count 0) ≤ q) :
    F X = 1 / (1 + (X.count 0 : ℚ)) := by
  unfold F; simp only [h, if_false]

theorem F_big (X : Multiset ℚ≥0) (h : ∃ q ∈ X, g (X.count 0) ≤ q) : F X = 2 := by
  unfold F; simp only [h, if_true]

theorem count_chain (k : ℕ) : (1 ::ₘ rep k (0 : ℚ≥0)).count 0 = k := by
  simp [rep, Multiset.count_cons, Multiset.count_replicate]

theorem F_chain (k : ℕ) : F (1 ::ₘ rep k 0) = 1 / (1 + (k : ℚ)) := by
  rw [F_small, count_chain]
  rintro ⟨q, hq, hle⟩
  rw [count_chain] at hle
  have h2 := g_ge_two k
  simp only [rep, Multiset.mem_cons, Multiset.mem_replicate] at hq
  rcases hq with rfl | ⟨_, rfl⟩
  · have : (2 : ℚ≥0) ≤ 1 := h2.trans hle
    norm_num at this
  · have : (2 : ℚ≥0) ≤ 0 := h2.trans hle
    norm_num at this

theorem descending : IsDescendingChain F 1 0 := by
  intro i
  rw [F_chain, F_chain]
  apply one_div_lt_one_div_of_lt (by positivity)
  push_cast; linarith

theorem bounded : IsBoundedChain F 1 0 := by
  intro i
  refine ⟨g i, fun j hj k' k hk'k hki => ?_⟩
  have hcount : (rep j (g i) + (1 ::ₘ rep k 0)).count 0 = k := by
    have : g i ≠ 0 := (lt_of_lt_of_le (by norm_num) (g_ge_two i)).ne'
    simp [rep, Multiset.count_cons, Multiset.count_replicate, this]
  rw [F_chain, F_big (rep j (g i) + (1 ::ₘ rep k 0))]
  · have : (0 : ℚ) < 1 + (k' : ℚ) := by positivity
    calc 1 / (1 + (k' : ℚ)) ≤ 1 := by rw [div_le_one this]; simp
      _ < 2 := by norm_num
  · refine ⟨g i, ?_, ?_⟩
    · simp only [rep, Multiset.mem_add, Multiset.mem_replicate]
      left; exact ⟨hj.ne', trivial⟩
    · rw [hcount]; exact g_mono hki

theorem hasBDC : HasBoundedDescendingChain F := ⟨1, 0, descending, bounded⟩

/-- A fixed part of the problem with this operator (the constants are arbitrary). -/
def param : Param := ⟨agg, hasBDC, 0, 0⟩

/-- Every descending chain of `F` has `t = 0`. -/
theorem chain_t_eq_zero (s t : ℚ≥0) (h : IsDescendingChain F s t) : t = 0 := by
  by_contra ht
  have hc : ∀ k, (s ::ₘ rep k t).count 0 = (s ::ₘ (0 : Multiset ℚ≥0)).count 0 := by
    intro k
    simp only [rep, Multiset.count_cons, Multiset.count_replicate, ht, ite_false,
      Multiset.count_zero]
  have hv : ∀ k, F (s ::ₘ rep k t) = 2 ∨
      F (s ::ₘ rep k t) = 1 / (1 + ((s ::ₘ (0 : Multiset ℚ≥0)).count 0 : ℚ)) := by
    intro k
    unfold F
    split_ifs
    · left; rfl
    · right; rw [hc]
  have h0 := h 0
  have h1 := h 1
  rcases hv 0 with e0 | e0 <;> rcases hv 1 with e1 | e1 <;> rcases hv 2 with e2 | e2 <;>
    simp only [zero_add, Nat.reduceAdd] at h0 h1 <;> rw [e0, e1] at h0 <;>
    rw [e1, e2] at h1 <;> linarith

/-- Every admissible `mᵢ` (Definition 7.1) for any bounded descending chain of `F` is at least
`2 ^ 2 ^ i`. Only the instance `j = 1`, `k' = k = i` of the boundedness condition is used. -/
theorem bound_forces_huge (s t : ℚ≥0) (hdesc : IsDescendingChain F s t) (i : ℕ) (m : ℚ≥0)
    (hm : ∀ j : ℕ, 0 < j → ∀ k' k : ℕ, k' ≤ k → k ≤ i →
      F (s ::ₘ rep k' t) < F (rep j m + (s ::ₘ rep k t))) :
    g i ≤ m := by
  obtain rfl := chain_t_eq_zero s t hdesc
  have h := hm 1 one_pos i i le_rfl le_rfl
  set Y := s ::ₘ rep i (0 : ℚ≥0) with hY
  have hrep : rep 1 m + Y = m ::ₘ Y := by simp [rep]
  rw [hrep] at h
  have hYc : i ≤ Y.count 0 := by
    simp [hY, rep, Multiset.count_cons, Multiset.count_replicate]
  -- the left-hand side is not `2`
  have hsmall : ¬ ∃ q ∈ Y, g (Y.count 0) ≤ q := by
    intro hb
    rw [F_big Y hb] at h
    exact absurd (F_le_two _) (not_le.mpr h)
  rw [F_small Y hsmall] at h
  by_cases hm0 : m = 0
  · subst hm0
    have hc : (0 ::ₘ Y).count 0 = Y.count 0 + 1 := Multiset.count_cons_self _ _
    by_cases hb : ∃ q ∈ (0 : ℚ≥0) ::ₘ Y, g ((0 ::ₘ Y).count 0) ≤ q
    · exfalso
      obtain ⟨q, hq, hle⟩ := hb
      rw [Multiset.mem_cons] at hq
      rcases hq with rfl | hq
      · have := (g_ge_two _).trans hle; norm_num at this
      · rw [hc] at hle
        exact hsmall ⟨q, hq, (g_mono (Nat.le_succ _)).trans hle⟩
    · rw [F_small _ hb, hc] at h
      exfalso
      have : 1 / (1 + ((Y.count 0 + 1 : ℕ) : ℚ)) < 1 / (1 + (Y.count 0 : ℚ)) := by
        apply one_div_lt_one_div_of_lt (by positivity); push_cast; linarith
      linarith
  · have hc : (m ::ₘ Y).count 0 = Y.count 0 := Multiset.count_cons_of_ne (Ne.symm hm0) _
    by_cases hb : ∃ q ∈ m ::ₘ Y, g ((m ::ₘ Y).count 0) ≤ q
    · obtain ⟨q, hq, hle⟩ := hb
      rw [hc] at hle
      rw [Multiset.mem_cons] at hq
      rcases hq with rfl | hq
      · exact (g_mono hYc).trans hle
      · exact absurd ⟨q, hq, hle⟩ hsmall
    · rw [F_small _ hb, hc] at h
      exact absurd h (lt_irrefl _)

end

end Counterexample

#print axioms Counterexample.hasBDC
#print axioms Counterexample.bound_forces_huge
