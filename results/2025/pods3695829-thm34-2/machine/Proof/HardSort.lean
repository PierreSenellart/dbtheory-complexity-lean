import Proof.HardProg

/-!
# The writer emits the facts in the canonical (sorted) order
-/

namespace WM.Hard
open Problem Turing.MultiTapeTM Cslib.Complexity

theorem append_lt_append_left (p : List Bool) {x y : List Bool} (h : x < y) : p ++ x < p ++ y := by
  induction p with
  | nil => simpa
  | cons a p ih => exact List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, ih⟩)

theorem false_lt_true (x y : List Bool) : false :: x < true :: y :=
  List.cons_lt_cons_iff.mpr (Or.inl (by decide))

theorem flatMap_rep (a : ℕ) :
    (List.replicate a true).flatMap (fun b => [true, b]) = List.replicate (2 * a) true := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, show 2 * (a + 1) = 2 * a + 1 + 1 by ring]
    simp [List.replicate_succ]

theorem frame_rep (a : ℕ) : frame (List.replicate a true) = List.replicate (2 * a) true ++ [false] := by
  unfold frame
  rw [flatMap_rep]

theorem frame_rep_lt {a b : ℕ} (h : a < b) (x y : List Bool) :
    frame (List.replicate a true) ++ x < frame (List.replicate b true) ++ y := by
  rw [frame_rep, frame_rep]
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d + 1 := ⟨b - a - 1, by omega⟩
  rw [show 2 * (a + d + 1) = 2 * a + (2 * d + 2) by ring, List.replicate_add, List.append_assoc,
    List.append_assoc, List.append_assoc]
  apply append_lt_append_left
  simp only [List.cons_append, List.nil_append, show 2 * d + 2 = (2 * d + 1) + 1 by ring,
    List.replicate_succ]
  exact false_lt_true _ _

/-- The code of a fact whose arguments are `ones` of naturals. -/
theorem code_eq (P : Pred) (args : List ℕ) :
    Spec.encFact ⟨P, args.map ones⟩ =
      preOf P ++ args.flatMap fun a => frame (List.replicate a true) := by
  rw [encFact_eq]
  simp only [List.flatMap_map, encNat_ones]

/-- Lexicographic comparison of two pairs of leading arguments. -/
theorem args_lt {a b a' b' : ℕ} (h : a < a' ∨ (a = a' ∧ b < b')) (r r' : List ℕ) :
    ((a :: b :: r).flatMap fun a => frame (List.replicate a true)) <
      ((a' :: b' :: r').flatMap fun a => frame (List.replicate a true)) := by
  simp only [List.flatMap_cons]
  rcases h with h | ⟨rfl, h⟩
  · exact frame_rep_lt h _ _
  · exact append_lt_append_left _ (frame_rep_lt h _ _)

theorem divmod_lt {n k k' : ℕ} (hn : 0 < n) (h : k < k') :
    k / n < k' / n ∨ (k / n = k' / n ∧ k % n < k' % n) := by
  rcases Nat.lt_or_ge (k / n) (k' / n) with h1 | h1
  · exact Or.inl h1
  · have h2 : k / n = k' / n := le_antisymm (Nat.div_le_div_right h.le) h1
    refine Or.inr ⟨h2, ?_⟩
    have := Nat.div_add_mod k n; have := Nat.div_add_mod k' n
    rw [h2] at *
    omega

variable (I : STCONInstance)

theorem matF_eq' (k : ℕ) : matF I k =
    ⟨pMat, [k / I.n, k % I.n, (adjB I (k / I.n) (k % I.n)).toNat].map ones⟩ := rfl
theorem nxtF_eq' (p : ℕ) : nxtF I p =
    ⟨pNxt, [p / I.n, p % I.n, (p + 1) / I.n, (p + 1) % I.n].map ones⟩ := rfl
theorem infoF_eq' : infoF I = ⟨pInfo, [(I.s : ℕ), (I.t : ℕ), 0, I.n - 1, 1].map ones⟩ := rfl

/-- **The codes of the facts increase with their index.** -/
theorem code_lt {k k' : ℕ} (h : k < k') (hk' : k' < 2 * (I.n * I.n)) :
    Spec.encFact (factOf I k) < Spec.encFact (factOf I k') := by
  have hn := I.n_pos
  unfold factOf
  by_cases h1 : k < I.n * I.n
  · rw [if_pos h1]
    by_cases h1' : k' < I.n * I.n
    · rw [if_pos h1', matF_eq', matF_eq', code_eq, code_eq]
      exact append_lt_append_left _ (args_lt (divmod_lt hn h) _ _)
    · rw [if_neg h1', matF_eq', code_eq, preOf_mat]
      split_ifs
      · rw [nxtF_eq', code_eq, preOf_nxt]; exact false_lt_true _ _
      · rw [infoF_eq', code_eq, preOf_info]; exact false_lt_true _ _
  · have h2 : k < 2 * (I.n * I.n) - 1 := by omega
    rw [if_neg h1, if_neg (show ¬ k' < I.n * I.n by omega), if_pos h2]
    by_cases h2' : k' < 2 * (I.n * I.n) - 1
    · rw [if_pos h2', nxtF_eq', nxtF_eq', code_eq, code_eq]
      exact append_lt_append_left _ (args_lt (divmod_lt hn (by omega)) _ _)
    · rw [if_neg h2', nxtF_eq', infoF_eq', code_eq, code_eq, preOf_nxt, preOf_info]
      exact append_lt_append_left [true, true] (false_lt_true _ _)

def codeList : List (List Bool) := (factList I).map Spec.encFact

theorem codeList_pairwise : (codeList I).Pairwise (· < ·) := by
  unfold codeList factList
  rw [List.map_map, List.pairwise_map]
  refine List.pairwise_lt_range.imp_of_mem fun ha hb hab => ?_
  exact code_lt I hab (List.mem_range.mp hb)

theorem factList_nodup : (factList I).Nodup := by
  have := (codeList_pairwise I).imp (fun h => ne_of_lt h)
  exact List.Nodup.of_map _ this

theorem factCodes_DS : Spec.factCodes (DS I) = codeList I := by
  unfold Spec.factCodes DS
  rw [List.toFinset_val, (factList_nodup I).dedup, Multiset.map_coe, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ ((codeList_pairwise I).imp le_of_lt)

/-- **The writer emits the encoding of the database.** -/
theorem G_eq : G I = Spec.encFactSet (DS I) := by
  change _ = encList encBits (Spec.factCodes (DS I))
  rw [factCodes_DS]
  change _ = List.flatMap (frame ∘ encBits) (List.map Spec.encFact (factList I))
  rw [factList, List.map_map, List.flatMap_map]
  rfl

end WM.Hard
