import Spec
import Proof.Construction
import Proof.Count
import Proof.Digits

namespace Thm9

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

theorem ecount_nums (φ : CNF ℕ) (hφ : ∀ c ∈ φ, c.length ≤ 3) :
    ecount (nums φ) (tgt φ) = φ.modelCount := by
  rw [nums_eq, ecount_map_eq_card _ _ (nodup_items φ), items_toFinset, modelCount_eq,
    card_good φ hφ]
  congr 1
  apply Finset.filter_congr
  intro F hF
  rw [Finset.mem_powerset] at hF
  rw [← sum_eq_tgt_iff φ hφ hF]
  exact_mod_cast Iff.rfl

theorem ecount_gNums (φ : CNF ℕ) : ecount (gNums φ) (gTgt φ) = SharpThreeSAT φ := by
  unfold gNums gTgt SharpThreeSAT
  by_cases h : guard φ = true
  · have h' : (φ.all fun c => decide (c.length ≤ 3)) = true := h
    simp only [h, h', ↓reduceIte, SharpSAT]
    exact ecount_nums φ (by simpa using h')
  · have h' : ¬ (φ.all fun c => decide (c.length ≤ 3)) = true := h
    simp only [h, h', ↓reduceIte, Bool.false_eq_true]
    simp [ecount]

theorem val_pos (φ : CNF ℕ) (x : Item) : 0 < val φ x := by
  rcases x with ⟨i, b⟩ | ⟨j, c⟩
  · simp only [val, Sum.elim_inl, ThreeSAT.octal, ThreeSAT.literalDigits, List.map_cons,
      List.sum_cons]
    positivity
  · simp only [val, Sum.elim_inr, sd]
    split_ifs <;> positivity

theorem gNums_pos (φ : CNF ℕ) : ∀ v ∈ gNums φ, 0 < v := by
  unfold gNums
  split_ifs
  · rw [nums_eq]
    intro v hv
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
    exact val_pos φ x
  · simp

theorem count_red (φ : CNF ℕ) :
    Problem.count (red φ) = 1 + SharpThreeSAT φ +
      2 ^ K φ * ncount ((gNums φ).map (Nat.cast : ℕ → ℚ)) (((gTgt φ - 1 : ℤ)) : ℚ) := by
  rw [count_eq_ncount, ← ecount_gNums, ← ncount_shape _ (gNums_pos φ)]
  congr 1
  simp [red, List.map_replicate, Function.comp_def]

theorem post_red (φ : CNF ℕ) : SharpThreeSAT φ = post (φ, Problem.count (red φ)) := by
  rw [post, count_red]
  have hE : SharpThreeSAT φ ≤ 2 ^ (gNums φ).length := by
    rw [← ecount_gNums]; exact ecount_le _ _
  have hK : 1 + SharpThreeSAT φ < 2 ^ K φ := by
    unfold K
    rw [pow_add]
    have := Nat.one_le_two_pow (n := (gNums φ).length)
    omega
  simp only
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hK]
  omega

end Thm9

open Thm9 Cslib.Complexity in
theorem main : MainStatement :=
  SharpThreeSAT_sharpPComplete.2.sharpPMetricHard.trans
    ⟨red, post, poly_red, poly_post, post_red⟩
