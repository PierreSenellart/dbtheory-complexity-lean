import Proof.Parse

/-!
# Matching concrete patterns position by position
-/

namespace Red

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

theorem mt_iff_getD {w : List Ltr} {P : List (List ℕ)} :
    Mt w P ↔ w.length = P.length ∧ ∀ i (h : i < w.length), (w[i]).val ∈ P.getD i [] := by
  rw [← mem_chain_iff_mt, mem_chain]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i h => ?_⟩
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact h2 i h (by omega)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i h h' => ?_⟩
    have := h2 i h
    rwa [List.getD_eq_getElem _ _ h'] at this

theorem getD_rep_append (j : ℕ) (S : List ℕ) (Q : List (List ℕ)) (i : ℕ) :
    (List.replicate j S ++ Q).getD i [] = if i < j then S else Q.getD (i - j) [] := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simpa using h)]
    simp
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp

theorem getD_cons' (S : List ℕ) (Q : List (List ℕ)) (i : ℕ) :
    (S :: Q).getD i [] = if i = 0 then S else Q.getD (i - 1) [] := by
  rcases i with _ | i <;> simp

theorem getD_rep (j : ℕ) (S : List ℕ) (i : ℕ) :
    (List.replicate j S).getD i [] = if i < j then S else [] := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem mem_bitS_of_bits {N : ℕ} {cw : List Ltr} (h : IsBits N cw) {i : ℕ} (hi : i < cw.length) :
    (cw[i]).val ∈ bitS :=
  (mt_replicate.1 h).2 _ (List.getElem_mem hi)

theorem bits_getElem {N : ℕ} {cw : List Ltr} (h : IsBits N cw) {i : ℕ} (hi : i < cw.length) :
    cw[i] = b0 ∨ cw[i] = b1 := mem_bitS.1 (mem_bitS_of_bits h hi)

theorem isBits_ctr (N c : ℕ) : IsBits N (ctr N c) := mt_ctr N c

theorem isBits_iff_getElem {N : ℕ} {cw : List Ltr} :
    IsBits N cw ↔ cw.length = N ∧ ∀ i (h : i < cw.length), cw[i] = b0 ∨ cw[i] = b1 := by
  constructor
  · intro h; exact ⟨h.length, fun i hi => bits_getElem h hi⟩
  · rintro ⟨h1, h2⟩
    refine mt_replicate.2 ⟨h1, fun a ha => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact mem_bitS.2 (h2 i hi)

/-- A bit that is not `b0` is `b1`. -/
theorem bit_eq_b1 {a : Ltr} (h : a = b0 ∨ a = b1) (h' : a ≠ b0) : a = b1 := h.resolve_left h'

theorem bitL_val (b : Bool) : (bitL b).val = if b then 1 else 0 := by
  cases b <;> rfl

theorem eq_bitL_not {x : Bool} {a : Ltr} (h : a = b0 ∨ a = b1) (h' : a ≠ bitL x) :
    a = bitL (!x) := by
  cases x <;> rcases h with rfl | rfl <;> simp_all [bitL] <;> decide

end Red
