import Spec

/-!
# Enumerating a finite linear order and its tuples
-/

namespace Proof

variable {A : Type} [LinearOrder A] [Fintype A]

/-- The elements of `A`, in increasing order. -/
def sortedA (A : Type) [LinearOrder A] [Fintype A] : List A := (Finset.univ : Finset A).sort (· ≤ ·)

theorem mem_sortedA (a : A) : a ∈ sortedA A := by simp [sortedA]

theorem sortedA_lt : (sortedA A).Pairwise (· < ·) := Finset.sortedLT_sort _ |>.pairwise

theorem sortedA_nodup : (sortedA A).Nodup := Finset.sort_nodup _ _

/-- The rank of `a`: the number of elements below it. -/
def rank (a : A) : ℕ := ((sortedA A).filter (· < a)).length

theorem length_filter_sortedA (p : A → Prop) [DecidablePred p] :
    ((sortedA A).filter p).length = (Finset.univ.filter p).card := by
  have hnd : ((sortedA A).filter (fun a => decide (p a))).Nodup := sortedA_nodup.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext a
  simp [mem_sortedA]

theorem rank_eq_card (a : A) : rank a = (Finset.univ.filter (· < a)).card :=
  length_filter_sortedA _

theorem rank_lt_rank {a b : A} (h : a < b) : rank a < rank b := by
  rw [rank_eq_card, rank_eq_card]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨a, by simp [h], by simp⟩
  · intro x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact fun hx => hx.trans h

theorem rank_injective : Function.Injective (rank : A → ℕ) := by
  intro a b h
  rcases lt_trichotomy a b with h' | h' | h'
  · exact absurd h (rank_lt_rank h').ne
  · exact h'
  · exact absurd h (rank_lt_rank h').ne'

theorem rank_lt_card (a : A) : rank a < Fintype.card A := by
  rw [rank_eq_card]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
  exact ⟨a, Finset.mem_univ _, by simp⟩

/-- All `k`-tuples, in lexicographic order (first coordinate most significant). -/
def tuplesL (A : Type) [LinearOrder A] [Fintype A] : (k : ℕ) → List (Fin k → A)
  | 0 => [Fin.elim0]
  | k + 1 => (sortedA A).flatMap fun a => (tuplesL A k).map (Fin.cons a)

theorem mem_tuplesL : ∀ {k : ℕ} (x : Fin k → A), x ∈ tuplesL A k
  | 0, x => by simp only [tuplesL, List.mem_singleton]; funext i; exact i.elim0
  | k + 1, x => by
    simp only [tuplesL, List.mem_flatMap, List.mem_map]
    exact ⟨x 0, mem_sortedA _, Fin.tail x, mem_tuplesL _, Fin.cons_self_tail x⟩

/-- Strict lexicographic order on functions `Fin d → A`. -/
def LexLt {d : ℕ} (x y : Fin d → A) : Prop :=
  ∃ i : Fin d, (∀ j : Fin d, j < i → x j = y j) ∧ x i < y i

theorem LexLt.irrefl {d : ℕ} (x : Fin d → A) : ¬ LexLt x x := fun ⟨_, _, h⟩ => lt_irrefl _ h

theorem LexLt.asymm {d : ℕ} {x y : Fin d → A} (h : LexLt x y) : ¬ LexLt y x := by
  obtain ⟨i, hi, hlt⟩ := h
  rintro ⟨j, hj, hlt'⟩
  rcases lt_trichotomy i j with h | rfl | h
  · rw [hj i h] at hlt; exact lt_irrefl _ hlt
  · exact lt_asymm hlt hlt'
  · rw [hi j h] at hlt'; exact lt_irrefl _ hlt'

theorem lexLt_cons {d : ℕ} (a b : A) (x y : Fin d → A) :
    LexLt (Fin.cons a x : Fin (d + 1) → A) (Fin.cons b y) ↔ a < b ∨ (a = b ∧ LexLt x y) := by
  constructor
  · rintro ⟨i, hi, hlt⟩
    cases i using Fin.cases with
    | zero => left; simpa using hlt
    | succ i =>
      right
      refine ⟨by simpa using hi 0 (Fin.succ_pos _), i, fun j hj => ?_, by simpa using hlt⟩
      simpa using hi j.succ (Fin.succ_lt_succ_iff.mpr hj)
  · rintro (h | ⟨rfl, i, hi, hlt⟩)
    · exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero _), by simpa using h⟩
    · refine ⟨i.succ, fun j hj => ?_, by simpa using hlt⟩
      cases j using Fin.cases with
      | zero => rfl
      | succ j => simpa using hi j (Fin.succ_lt_succ_iff.mp hj)

theorem tuplesL_lex : ∀ k : ℕ, (tuplesL A k).Pairwise LexLt
  | 0 => by simp [tuplesL]
  | k + 1 => by
    simp only [tuplesL]
    rw [List.pairwise_flatMap]
    refine ⟨fun a _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (tuplesL_lex k).imp fun h => (lexLt_cons _ _ _ _).mpr (Or.inr ⟨rfl, h⟩)
    · refine sortedA_lt.imp fun {a b} hab => ?_
      intro x hx y hy
      obtain ⟨x', -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨y', -, rfl⟩ := List.mem_map.mp hy
      exact (lexLt_cons _ _ _ _).mpr (Or.inl hab)

end Proof
