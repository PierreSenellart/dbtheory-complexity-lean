import Proof.WFKind

/-!
# Well-formed words have no structural or counter errors
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PartB

open Turing Chains Ltr

variable {k : ℕ} {Q : Type} {N : ℕ} (E : Enc k Q)

local notation "f" => wfSym N E

theorem content_at {p : ℕ} (h : IsContent (f p)) : ∃ t v, v < S N ∧ p = cpos N t v :=
  (isContent_wfSym E p).mp h

theorem bit_at_bpos {t v o : ℕ} (hv : v < S N) (ho : o < N) :
    f (cpos N t v + 1 + o) = .bit (v.testBit o) := wfSym_bpos N E t v o hv ho

/-- After a content and its `N` bits comes a content or a header. -/
theorem after_block {t v : ℕ} (hv : v < S N) :
    (v + 1 < S N ∧ f (cpos N t v + N + 1) = .content (E.cont t (v + 1))) ∨
    (v + 1 = S N ∧ f (cpos N t v + N + 1) = .header (E.hdr t)) := by
  by_cases h : v + 1 < S N
  · left; refine ⟨h, ?_⟩; rw [cpos_add_succ, wfSym_cpos N E t (v + 1) h]
  · right
    have hv' : v = S N - 1 := by omega
    refine ⟨by omega, ?_⟩
    subst hv'
    rw [cpos_last, wfSym_hpos]

theorem not_fS1 (p : ℕ) : ¬ MatchF f p [IsDelim, fun s => ¬ IsContent s] := by
  rw [matchF_cons, matchF_singleton]
  rintro ⟨h1, h2⟩
  obtain ⟨t, ht⟩ := delim_succ ((isDelim_wfSym E p).mp h1)
  apply h2
  rw [ht, wfSym_cpos N E t 0 (S_pos N)]
  trivial

theorem not_fS2 {i : ℕ} (hi : i < N) (p : ℕ) :
    ¬ MatchF f p ([IsContent] ++ List.replicate i IsBit ++ [fun s => ¬ IsBit s]) := by
  simp only [matchF_append, matchF_singleton, List.length_append, List.length_singleton,
    List.length_replicate]
  rintro ⟨⟨h1, -⟩, h3⟩
  obtain ⟨t, v, hv, rfl⟩ := content_at E h1
  apply h3
  rw [show cpos N t v + (1 + i) = cpos N t v + 1 + i by omega, bit_at_bpos E hv hi]
  trivial

theorem not_fS3 (p : ℕ) :
    ¬ MatchF f p ([IsContent] ++ List.replicate N IsBit ++ [fun s => IsBit s ∨ IsStart s]) := by
  simp only [matchF_append, matchF_singleton, List.length_append, List.length_singleton,
    List.length_replicate]
  rintro ⟨⟨h1, -⟩, h3⟩
  obtain ⟨t, v, hv, rfl⟩ := content_at E h1
  rw [show cpos N t v + (1 + N) = cpos N t v + N + 1 by omega] at h3
  rcases after_block E hv with ⟨-, he⟩ | ⟨-, he⟩ <;> rw [he] at h3 <;>
    rcases h3 with h | h <;> exact h.elim

theorem not_fC1 {i : ℕ} (hi : i < N) (p : ℕ) :
    ¬ MatchF f p ([IsDelim, IsContent] ++ List.replicate i IsBit ++
      [fun s => s = .bit true]) := by
  simp only [matchF_append, matchF_cons, matchF_singleton, List.length_append, List.length_cons,
    List.length_nil, List.length_replicate]
  rintro ⟨⟨⟨h1, -⟩, -⟩, h3⟩
  obtain ⟨t, ht⟩ := delim_succ ((isDelim_wfSym E p).mp h1)
  rw [show p + (0 + 1 + 1 + i) = cpos N t 0 + 1 + i by omega, bit_at_bpos E (S_pos N) hi] at h3
  simp at h3

theorem not_fC2 {i : ℕ} (hi : i < N) (p : ℕ) :
    ¬ MatchF f p ([IsContent] ++ List.replicate i IsBit ++ [fun s => s = .bit false] ++
      List.replicate (N - 1 - i) IsBit ++ [IsHeader]) := by
  simp only [matchF_append, matchF_singleton, List.length_append, List.length_singleton,
    List.length_replicate]
  rintro ⟨⟨⟨⟨h1, -⟩, h2⟩, -⟩, h4⟩
  obtain ⟨t, v, hv, rfl⟩ := content_at E h1
  rw [show cpos N t v + (1 + i) = cpos N t v + 1 + i by omega, bit_at_bpos E hv hi] at h2
  simp only [Ltr.bit.injEq] at h2
  rw [show cpos N t v + (1 + i + 1 + (N - 1 - i)) = cpos N t v + N + 1 by omega] at h4
  rcases after_block E hv with ⟨-, he⟩ | ⟨hS, -⟩
  · rw [he] at h4; exact h4.elim
  · have : v = 2 ^ N - 1 := by unfold S at hS; omega
    rw [this, testBit_two_pow_sub_one_lt hi] at h2
    cases h2

theorem not_fOv (p : ℕ) :
    ¬ MatchF f p ([IsContent] ++ List.replicate N (fun s => s = .bit true) ++ [IsContent]) := by
  simp only [matchF_append, matchF_singleton, List.length_append, List.length_singleton,
    List.length_replicate, matchF_replicate]
  rintro ⟨⟨h1, h2⟩, h3⟩
  obtain ⟨t, v, hv, rfl⟩ := content_at E h1
  have hall : ∀ o < N, v.testBit o = true := by
    intro o ho
    have := h2 o ho
    rw [show cpos N t v + 1 + o = cpos N t v + 1 + o from rfl, bit_at_bpos E hv ho] at this
    simpa using this
  have hv' := eq_two_pow_sub_one hv hall
  rw [show cpos N t v + (1 + N) = cpos N t v + N + 1 by omega] at h3
  rcases after_block E hv with ⟨hS, -⟩ | ⟨-, he⟩
  · unfold S at hS; omega
  · rw [he] at h3; exact h3.elim

/-- Common analysis of increment errors: the first block is `v` with lowest zero bit `i`, and the
second block is the next cell `v + 1`. -/
theorem inc_common {i p : ℕ} (hi : i < N)
    (h1 : IsContent (f p)) (h2 : ∀ o < i, f (p + 1 + o) = .bit true)
    (h3 : f (p + 1 + i) = .bit false) (h5 : IsContent (f (p + N + 1))) :
    ∃ t v, v + 1 < S N ∧ p = cpos N t v ∧ (∀ o < i, v.testBit o = true) ∧
      v.testBit i = false ∧ p + N + 1 = cpos N t (v + 1) := by
  obtain ⟨t, v, hv, rfl⟩ := content_at E h1
  refine ⟨t, v, ?_, rfl, fun o ho => ?_, ?_, cpos_add_succ t v⟩
  · rcases after_block E hv with ⟨hS, -⟩ | ⟨-, he⟩
    · exact hS
    · rw [he] at h5; exact h5.elim
  · have := h2 o ho
    rw [bit_at_bpos E hv (by omega)] at this
    simpa using this
  · rw [bit_at_bpos E hv hi] at h3
    simpa using h3

theorem not_fIncA {i j : ℕ} (hi : i < N) (hj : j < i) (p : ℕ) :
    ¬ MatchF f p ([IsContent] ++ List.replicate i (fun s => s = .bit true) ++
      [fun s => s = .bit false] ++ List.replicate (N - 1 - i) IsBit ++ [IsContent] ++
      List.replicate j IsBit ++ [fun s => s = .bit true]) := by
  simp only [matchF_append, matchF_singleton, List.length_append, List.length_singleton,
    List.length_replicate, matchF_replicate]
  rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, h5⟩, -⟩, h7⟩
  rw [show p + (1 + i + 1 + (N - 1 - i)) = p + N + 1 by omega] at h5
  obtain ⟨t, v, hv1, rfl, hlow, hzero, hnext⟩ := inc_common E hi h1
    (fun o ho => by simpa [Nat.add_assoc] using h2 o ho)
    (by simpa [Nat.add_assoc] using h3) h5
  rw [show cpos N t v + (1 + i + 1 + (N - 1 - i) + 1 + j) = cpos N t (v + 1) + 1 + j by
    rw [← hnext]; omega, bit_at_bpos E hv1 (by omega)] at h7
  simp only [Ltr.bit.injEq] at h7
  rw [testBit_succ_of_lowest_zero hlow hzero, if_pos hj] at h7
  cases h7

theorem not_fIncB {i : ℕ} (hi : i < N) (p : ℕ) :
    ¬ MatchF f p ([IsContent] ++ List.replicate i (fun s => s = .bit true) ++
      [fun s => s = .bit false] ++ List.replicate (N - 1 - i) IsBit ++ [IsContent] ++
      List.replicate i IsBit ++ [fun s => s = .bit false]) := by
  simp only [matchF_append, matchF_singleton, List.length_append, List.length_singleton,
    List.length_replicate, matchF_replicate]
  rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, h5⟩, -⟩, h7⟩
  rw [show p + (1 + i + 1 + (N - 1 - i)) = p + N + 1 by omega] at h5
  obtain ⟨t, v, hv1, rfl, hlow, hzero, hnext⟩ := inc_common E hi h1
    (fun o ho => by simpa [Nat.add_assoc] using h2 o ho)
    (by simpa [Nat.add_assoc] using h3) h5
  rw [show cpos N t v + (1 + i + 1 + (N - 1 - i) + 1 + i) = cpos N t (v + 1) + 1 + i by
    rw [← hnext]; omega, bit_at_bpos E hv1 hi] at h7
  simp only [Ltr.bit.injEq] at h7
  rw [testBit_succ_of_lowest_zero hlow hzero, if_neg (by omega), if_pos rfl] at h7
  cases h7

theorem not_fIncC {i j : ℕ} (hij : i < j) (hj : j < N) (β : Bool) (p : ℕ) :
    ¬ MatchF f p ([IsContent] ++ List.replicate i (fun s => s = .bit true) ++
      [fun s => s = .bit false] ++ List.replicate (j - i - 1) IsBit ++ [fun s => s = .bit β] ++
      List.replicate (N - 1 - j) IsBit ++ [IsContent] ++ List.replicate j IsBit ++
      [fun s => s = .bit (!β)]) := by
  simp only [matchF_append, matchF_singleton, List.length_append, List.length_singleton,
    List.length_replicate, matchF_replicate]
  rintro ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, h5⟩, -⟩, h7⟩, -⟩, h9⟩
  rw [show p + (1 + i + 1 + (j - i - 1) + 1 + (N - 1 - j)) = p + N + 1 by omega] at h7
  obtain ⟨t, v, hv1, rfl, hlow, hzero, hnext⟩ := inc_common E (by omega : i < N) h1
    (fun o ho => by simpa [Nat.add_assoc] using h2 o ho)
    (by simpa [Nat.add_assoc] using h3) h7
  have hv : v < S N := by omega
  rw [show cpos N t v + (1 + i + 1 + (j - i - 1)) = cpos N t v + 1 + j by omega,
    bit_at_bpos E hv hj] at h5
  simp only [Ltr.bit.injEq] at h5
  rw [show cpos N t v + (1 + i + 1 + (j - i - 1) + 1 + (N - 1 - j) + 1 + j) =
    cpos N t (v + 1) + 1 + j by rw [← hnext]; omega, bit_at_bpos E hv1 hj] at h9
  simp only [Ltr.bit.injEq] at h9
  rw [testBit_succ_of_lowest_zero hlow hzero, if_neg (by omega), if_neg (by omega), ← h5] at h9
  cases β <;> simp at h9

end PartB
