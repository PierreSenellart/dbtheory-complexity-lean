import Proof.Order

/-! The value of the effect function on the query matrix. -/

namespace Thm16

open Problem

section

variable (A : List (List Bool))

/-- The row `i` under the weight vector `w`. -/
def Gw (w : Fin (WW A.length) → Bool) (i : ℕ) : Fin (WW A.length) → Bool :=
  fun c => entry A i c && w c

/-- The rows of the query matrix under `w`. -/
def Rw (w : Fin (WW A.length) → Bool) (i : Fin (query A).length) : List ℚ := brow (Gw A w i)

theorem effect_query (r : Param) (w : Fin (WW A.length) → Bool) :
    effect r (query A) w = maxDisplacement (rank r (Rw A fun _ => true)) (rank r (Rw A w)) := by
  unfold effect
  rw [replicate_eq]
  congr 2 <;> funext i <;> exact weightedRows_query A _ i

theorem Gw_true (i : ℕ) : Gw A (fun _ => true) i = rowF A i := by
  funext c; simp [Gw, rowF]

theorem isZ_G1_iff (i : ℕ) : IsZ (Gw A (fun _ => true) i) ↔ ¬isTest A.length i := by
  rw [Gw_true]
  constructor
  · intro h ht
    obtain ⟨c, hc, he⟩ := test_nonzero A ht
    have := h ⟨c, hc⟩; simp [rowF, he] at this
  · intro h c; simp [rowF, entry_nontest A h]

theorem isZ_Gw_of_nontest (w : Fin (WW A.length) → Bool) {i : ℕ} (h : ¬isTest A.length i) :
    IsZ (Gw A w i) := fun c => by simp [Gw, entry_nontest A h]

theorem tier (r : Param) (hr : Asc r) (w : Fin (WW A.length) → Bool) :
    Tier r (Rw A w) (fun i => IsZ (Gw A w i)) :=
  ⟨fun _ _ hi hj => ahead_zz r hi hj, fun _ _ hi hj => ahead_zn r hr hi hj,
    fun _ _ hi hj => ahead_nz r hr hi hj⟩

theorem len_eq : (query A).length = 6 * A.length + 3 * pp A.length + 1 := by
  rw [query_length, NN_eq]

theorem card_nontest_fin :
    (Finset.univ.filter fun j : Fin (query A).length => ¬isTest A.length j).card =
      2 * MM A.length + 1 := by
  rw [card_fin_filter (P := fun j => ¬isTest A.length j), card_nontest, query_length, ntf_NN]

theorem card_test_fin :
    (Finset.univ.filter fun j : Fin (query A).length => isTest A.length j).card = MM A.length := by
  have h1 := card_Z_add (N := (query A).length) (fun j => isTest A.length j)
  have h2 := card_nontest_fin A
  have h3 := len_eq A
  unfold MM at h2 ⊢
  omega

/-- The rank in the original order of a non-test row. -/
theorem rank0_nontest (r : Param) (hr : Asc r) (i : Fin (query A).length)
    (h : ¬isTest A.length i) : rank r (Rw A fun _ => true) i = ntf A.length i + 1 := by
  rw [rank_of_Z (tier A r hr _) ((isZ_G1_iff A i).2 h)]
  congr 1
  rw [← card_nontest, ← card_fin_filter_lt _ _ i.2.le]
  congr 1; ext j; simp [isZ_G1_iff]

/-- The number of test rows before a test row in the original order. -/
def key (r : Param) (i : ℕ) : ℕ := if r = .maxAsc then i - ntf A.length i else keySL A i

theorem keySL_inj {i j : ℕ} (hi : isTest A.length i) (hj : isTest A.length j)
    (h : keySL A i = keySL A j) : i = j := by
  unfold isTest at hi hj; unfold keySL at h
  split_ifs at h <;> omega

theorem card_keySL {i : ℕ} (hi : isTest A.length i) (hiN : i < (query A).length) :
    (Finset.univ.filter fun j : Fin (query A).length =>
      isTest A.length j ∧ keySL A j < keySL A i).card = keySL A i := by
  rw [card_fin_filter (P := fun j => isTest A.length j ∧ keySL A j < keySL A i)]
  have hN := len_eq A
  refine Eq.trans ?_ (Finset.card_range (keySL A i))
  apply Finset.card_bij (fun j _ => keySL A j)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact hj.2.2
  · intro a ha b hb h
    simp only [Finset.mem_filter] at ha hb
    exact keySL_inj A ha.2.1 hb.2.1 h
  · intro s hs
    simp only [Finset.mem_range] at hs
    have hki : keySL A i ≤ pp A.length + 2 * A.length := by
      unfold isTest at hi; unfold keySL; split_ifs <;> omega
    by_cases hsp : s < pp A.length
    · refine ⟨4 * A.length + 1 + 2 * s, ?_, keySL_Y A s⟩
      simp only [Finset.mem_filter, Finset.mem_range, keySL_Y]
      exact ⟨by omega, isTest_Y A hsp, hs⟩
    · refine ⟨2 * (s - pp A.length), ?_, ?_⟩
      · have ha : s - pp A.length < 2 * A.length := by omega
        simp only [Finset.mem_filter, Finset.mem_range, keySL_C A ha]
        exact ⟨by omega, isTest_C A ha, by omega⟩
      · rw [keySL_C A (by omega)]; omega

theorem precedes_max_test {i j : Fin (query A).length} (hi : isTest A.length i)
    (hj : isTest A.length j) :
    precedes .maxAsc (Rw A fun _ => true) j i = decide (j < i) := by
  have hnz : ¬IsZ (Gw A (fun _ => true) i) := fun hz => (isZ_G1_iff A i).1 hz hi
  have hnzj : ¬IsZ (Gw A (fun _ => true) j) := fun hz => (isZ_G1_iff A j).1 hz hj
  unfold precedes
  rw [show Rw A (fun _ => true) j = brow (Gw A (fun _ => true) j) from rfl,
    show Rw A (fun _ => true) i = brow (Gw A (fun _ => true) i) from rfl,
    ahead_max_nn hnzj hnz, ahead_max_nn hnz hnzj]
  simp

theorem precedes_SL_test (r : Param) (hr : r = .sum ∨ r = .lex) {i j : Fin (query A).length}
    (hi : isTest A.length i) (hj : isTest A.length j) :
    precedes r (Rw A fun _ => true) j i = true ↔ keySL A j < keySL A i := by
  by_cases hji : j = i
  · subst hji; simp [precedes_self]
  · have hne : (j : ℕ) ≠ i := fun h' => hji (Fin.ext h')
    have := precedes_SL A r hr hi hj hne
    unfold precedes
    rw [show Rw A (fun _ => true) j = brow (rowF A j) by rw [Rw, Gw_true],
      show Rw A (fun _ => true) i = brow (rowF A i) by rw [Rw, Gw_true]]
    rw [← this]
    exact Iff.rfl

theorem key_count (r : Param) (hr : r = .maxAsc ∨ r = .sum ∨ r = .lex)
    (i : Fin (query A).length) (h : isTest A.length i) :
    (Finset.univ.filter fun j : Fin (query A).length =>
      ¬IsZ (Gw A (fun _ => true) j) ∧ precedes r (Rw A fun _ => true) j i = true).card =
      key A r i := by
  unfold key
  rcases hr with rfl | hr
  · rw [if_pos rfl]
    have : (Finset.univ.filter fun j : Fin (query A).length =>
        ¬IsZ (Gw A (fun _ => true) j) ∧ precedes .maxAsc (Rw A fun _ => true) j i = true) =
        Finset.univ.filter fun j : Fin (query A).length => isTest A.length j ∧ (j : ℕ) < i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isZ_G1_iff, not_not]
      refine and_congr_right fun hj => ?_
      rw [precedes_max_test A h hj, decide_eq_true_eq]
      exact Fin.lt_def
    rw [this, card_fin_filter_lt _ _ i.2.le, card_test]
  · have hne : r ≠ .maxAsc := by rcases hr with rfl | rfl <;> decide
    rw [if_neg hne, ← card_keySL A h i.2]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isZ_G1_iff, not_not]
    exact and_congr_right fun hj => precedes_SL_test A r hr h hj

/-- The rank in the original order of a test row. -/
theorem rank0_test (r : Param) (hr : r = .maxAsc ∨ r = .sum ∨ r = .lex) (i : Fin (query A).length)
    (h : isTest A.length i) :
    rank r (Rw A fun _ => true) i = 2 * MM A.length + 1 + key A r i + 1 := by
  have hAsc : Asc r := by rcases hr with rfl | rfl | rfl <;> simp [Asc]
  have hnz : ¬IsZ (Gw A (fun _ => true) i) := fun hz => (isZ_G1_iff A i).1 hz h
  rw [rank_of_not_Z (tier A r hAsc _) hnz, key_count A r hr i h]
  have h1 : (Finset.univ.filter fun j : Fin (query A).length =>
      IsZ (Gw A (fun _ => true) j)).card = 2 * MM A.length + 1 := by
    rw [← card_nontest_fin]; congr 1; ext j; simp [isZ_G1_iff]
  rw [h1]

end

end Thm16
