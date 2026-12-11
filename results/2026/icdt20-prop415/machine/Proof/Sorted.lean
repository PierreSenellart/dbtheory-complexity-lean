import Spec
import Proof.Database

/-!
# The fact lists are sorted

The list `factList` is strictly increasing for the order `Spec.factOrder` used by `Spec.enc`, so
the encoding of the instance is the encoding of `factList` itself (`enc_inst`). The constants
`c k = 2 ^ k - 1` are encoded by `k` ones, so lexicographic order on them is the order of `k`.
-/

open Turing.MultiTapeTM Problem

namespace Reduction

attribute [local instance] Spec.factOrder

theorem bits_cst (k : ℕ) : (cst k).bits = List.replicate k true := by
  induction k with
  | zero => simp [cst]
  | succ k ih =>
    have h : cst (k + 1) = Nat.bit true (cst k) := by
      unfold cst; simp [Nat.bit, pow_succ]; have := Nat.one_le_two_pow (n := k); omega
    rw [h, Nat.bits_append_bit _ _ (by simp), ih]
    rfl

theorem encFact_R (i : ℕ) : Spec.encFact (Fact.R (cst i)) = false :: List.replicate i true := by
  simp [Spec.encFact, Spec.factSum, bits_cst]

theorem encFact_T (i : ℕ) :
    Spec.encFact (Fact.T (cst i)) = true :: true :: List.replicate i true := by
  simp [Spec.encFact, Spec.factSum, bits_cst]

theorem frame_rep (i : ℕ) :
    frame (List.replicate i true) = List.replicate (2 * i) true ++ [false] := by
  unfold frame
  congr 1
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih,
      show 2 * (i + 1) = (2 * i + 1) + 1 by ring, List.replicate_succ, List.replicate_succ]
    simp

theorem encFact_S (i t : ℕ) : Spec.encFact (Fact.S (cst i) (cst t)) =
    true :: false :: (List.replicate (2 * i) true ++ false :: List.replicate t true) := by
  simp [Spec.encFact, Spec.factSum, bits_cst, frame_rep]

theorem lex_rep {i i' : ℕ} (h : i < i') :
    List.Lex (· < ·) (List.replicate i true) (List.replicate i' true) := by
  induction i generalizing i' with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ k, i' = k + 1 := ⟨i' - 1, by omega⟩
    simp [List.replicate_succ]
  | succ i ih =>
    obtain ⟨k, rfl⟩ : ∃ k, i' = k + 1 := ⟨i' - 1, by omega⟩
    rw [List.replicate_succ, List.replicate_succ]
    exact List.Lex.cons (ih (by omega))

theorem lex_append_left (p : List Bool) {x y : List Bool} (h : List.Lex (· < ·) x y) :
    List.Lex (· < ·) (p ++ x) (p ++ y) := by
  induction p with
  | nil => exact h
  | cons a p ih => exact List.Lex.cons ih

theorem lt_R_R {i i' : ℕ} (h : i < i') : Fact.R (cst i) < Fact.R (cst i') := by
  show List.Lex _ _ _
  rw [encFact_R, encFact_R]
  exact List.Lex.cons (lex_rep h)

theorem lt_T_T {i i' : ℕ} (h : i < i') : Fact.T (cst i) < Fact.T (cst i') := by
  show List.Lex _ _ _
  rw [encFact_T, encFact_T]
  exact List.Lex.cons (List.Lex.cons (lex_rep h))

theorem lt_R_S (i a b : ℕ) : Fact.R (cst i) < Fact.S (cst a) (cst b) := by
  show List.Lex _ _ _
  rw [encFact_R, encFact_S]
  exact List.Lex.rel (by decide)

theorem lt_R_T (i a : ℕ) : Fact.R (cst i) < Fact.T (cst a) := by
  show List.Lex _ _ _
  rw [encFact_R, encFact_T]
  exact List.Lex.rel (by decide)

theorem lt_S_T (a b i : ℕ) : Fact.S (cst a) (cst b) < Fact.T (cst i) := by
  show List.Lex _ _ _
  rw [encFact_S, encFact_T]
  exact List.Lex.cons (List.Lex.rel (by decide))

theorem lt_S_S_snd (i : ℕ) {t t' : ℕ} (h : t < t') :
    Fact.S (cst i) (cst t) < Fact.S (cst i) (cst t') := by
  show List.Lex _ _ _
  rw [encFact_S, encFact_S]
  refine List.Lex.cons (List.Lex.cons ?_)
  rw [← List.singleton_append (l := List.replicate t true),
    ← List.singleton_append (l := List.replicate t' true), ← List.append_assoc,
    ← List.append_assoc]
  exact lex_append_left _ (lex_rep h)

theorem lt_S_S_fst {i i' : ℕ} (h : i < i') (t t' : ℕ) :
    Fact.S (cst i) (cst t) < Fact.S (cst i') (cst t') := by
  show List.Lex _ _ _
  rw [encFact_S, encFact_S]
  refine List.Lex.cons (List.Lex.cons ?_)
  obtain ⟨k, rfl⟩ : ∃ k, i' = i + 1 + k := ⟨i' - i - 1, by omega⟩
  rw [show 2 * (i + 1 + k) = 2 * i + (k * 2 + 2) by ring, List.replicate_add, List.append_assoc]
  refine lex_append_left _ ?_
  rw [List.replicate_succ]
  exact List.Lex.rel (by decide)

variable {nU nW j : ℕ} {adj : ℕ → ℕ → Bool}

theorem factList_pairwise : (factList nU nW j adj).Pairwise (· < ·) := by
  unfold factList
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => lt_R_R h
  · rw [List.pairwise_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · unfold sRow
      rw [List.pairwise_map]
      exact (List.pairwise_lt_range.filter _).imp fun h => lt_S_S_snd i h
    · refine List.pairwise_lt_range.imp fun h => ?_
      intro x hx y hy
      unfold sRow at hx hy
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨t', -, rfl⟩ := List.mem_map.1 hy
      exact lt_S_S_fst h t t'
  · intro x hx y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a, -, hy'⟩ := List.mem_flatMap.1 hy
    unfold sRow at hy'
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hy'
    exact lt_R_S _ _ _
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => lt_T_T h
  · intro x hx y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      exact lt_R_T _ _
    · obtain ⟨a, -, hx'⟩ := List.mem_flatMap.1 hx
      unfold sRow at hx'
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx'
      exact lt_S_T _ _ _

theorem factList_nodup : (factList nU nW j adj).Nodup :=
  factList_pairwise.imp ne_of_lt

theorem card_db : (db nU nW j adj).card = (factList nU nW j adj).length :=
  List.toFinset_card_of_nodup factList_nodup

theorem dbList_db : Spec.dbList (db nU nW j adj) = factList nU nW j adj := by
  unfold Spec.dbList db
  exact (List.toFinset_sort _ factList_nodup).2 (factList_pairwise.imp le_of_lt)

/-- **The encoding of the instance** is the encoding of the fact list. -/
theorem enc_inst : Spec.enc ⟨db nU nW j adj, alpha⟩ =
    encPair (encList Spec.encFact) Spec.encFact (factList nU nW j adj, alpha) := by
  rw [Spec.enc_apply]
  simp only
  rw [dbList_db]

end Reduction
