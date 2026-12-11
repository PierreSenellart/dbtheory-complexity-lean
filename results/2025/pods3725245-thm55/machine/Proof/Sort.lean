import Spec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic

/-!
# Sorting facts in polynomial time

`sortDedup3` sorts a list of facts lexicographically and removes duplicates by repeated
insertion. It computes `Spec.sortedFacts` of the set of its elements, in polynomial time.
-/

namespace Proof

open Turing.MultiTapeTM ComputableInPolyTime

/-- Strict lexicographic comparison of facts. -/
def factLt (f g : ℕ × ℕ × ℕ) : Bool :=
  decide (f.1 < g.1) || (decide (f.1 = g.1) &&
    (decide (f.2.1 < g.2.1) || (decide (f.2.1 = g.2.1) && decide (f.2.2 < g.2.2))))

theorem factLt_iff (f g : ℕ × ℕ × ℕ) : factLt f g = true ↔ Spec.factKey f < Spec.factKey g := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨a', b', c'⟩ := g
  simp only [factLt, Spec.factKey, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Prod.Lex.toLex_lt_toLex]

/-- Insert a fact into a strictly sorted list of facts, omitting duplicates. -/
def insertSorted3 (m : List (ℕ × ℕ × ℕ)) (v : ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ) :=
  m.filter (fun u => factLt u v) ++ [v] ++ m.filter (fun u => factLt v u)

/-- Sort and deduplicate a list of facts. -/
def sortDedup3 (l : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) := l.foldl insertSorted3 []

/-- Strictly sorted lists of facts. -/
def StrictSorted (m : List (ℕ × ℕ × ℕ)) : Prop := m.Pairwise (fun a b => factLt a b = true)

theorem mem_insertSorted3 {m : List (ℕ × ℕ × ℕ)} {v u : ℕ × ℕ × ℕ} :
    u ∈ insertSorted3 m v ↔ u ∈ m ∨ u = v := by
  simp only [insertSorted3, List.append_assoc, List.mem_append, List.mem_filter,
    List.mem_cons, List.not_mem_nil, or_false, factLt_iff]
  rcases lt_trichotomy (Spec.factKey u) (Spec.factKey v) with hlt | heq | hgt
  · constructor
    · rintro (h | rfl | h)
      · exact Or.inl h.1
      · exact Or.inr rfl
      · exact Or.inl h.1
    · rintro (h | rfl)
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr (Or.inl rfl)
  · have := Spec.factKey_injective heq
    subst this
    simp
  · constructor
    · rintro (h | rfl | h)
      · exact Or.inl h.1
      · exact Or.inr rfl
      · exact Or.inl h.1
    · rintro (h | rfl)
      · exact Or.inr (Or.inr ⟨h, hgt⟩)
      · exact Or.inr (Or.inl rfl)

theorem strictSorted_insertSorted3 {m : List (ℕ × ℕ × ℕ)} (hm : StrictSorted m)
    (v : ℕ × ℕ × ℕ) : StrictSorted (insertSorted3 m v) := by
  unfold StrictSorted insertSorted3
  rw [List.pairwise_append]
  refine ⟨List.pairwise_append.mpr ⟨hm.filter _, List.pairwise_singleton _ _,
    fun a ha b hb => ?_⟩, hm.filter _, fun a ha b hb => ?_⟩
  · rw [List.mem_singleton.mp hb]
    exact (List.mem_filter.mp ha).2
  · have hb' := (factLt_iff _ _).mp (List.mem_filter.mp hb).2
    rw [factLt_iff]
    rcases List.mem_append.mp ha with ha1 | ha2
    · exact lt_trans ((factLt_iff _ _).mp (List.mem_filter.mp ha1).2) hb'
    · rw [List.mem_singleton.mp ha2]; exact hb'

theorem sortDedup3_props (l acc : List (ℕ × ℕ × ℕ)) (hacc : StrictSorted acc) :
    StrictSorted (l.foldl insertSorted3 acc) ∧
      ∀ u, u ∈ l.foldl insertSorted3 acc ↔ u ∈ acc ∨ u ∈ l := by
  induction l generalizing acc with
  | nil => exact ⟨hacc, fun _ => by simp⟩
  | cons v l ih =>
    obtain ⟨h1, h2⟩ := ih (insertSorted3 acc v) (strictSorted_insertSorted3 hacc v)
    exact ⟨h1, fun u => by simp only [List.foldl_cons, h2, mem_insertSorted3, List.mem_cons]; tauto⟩

theorem strictSorted_sortDedup3 (l : List (ℕ × ℕ × ℕ)) : StrictSorted (sortDedup3 l) :=
  (sortDedup3_props l [] List.Pairwise.nil).1

theorem mem_sortDedup3 {l : List (ℕ × ℕ × ℕ)} {u : ℕ × ℕ × ℕ} :
    u ∈ sortDedup3 l ↔ u ∈ l := by
  simpa [sortDedup3] using (sortDedup3_props l [] List.Pairwise.nil).2 u

theorem nodup_of_strictSorted {m : List (ℕ × ℕ × ℕ)} (h : StrictSorted m) : m.Nodup :=
  h.imp fun {a b} hab => by
    rintro rfl
    exact lt_irrefl _ ((factLt_iff a a).mp hab)

/-- `sortDedup3` computes the canonical sorted list of the facts. -/
theorem sortedFacts_toFinset (l : List (ℕ × ℕ × ℕ)) :
    Spec.sortedFacts l.toFinset = sortDedup3 l := by
  unfold Spec.sortedFacts
  apply List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _)
  · exact (strictSorted_sortDedup3 l).imp fun {a b} h => le_of_lt ((factLt_iff a b).mp h)
  · refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      (nodup_of_strictSorted (strictSorted_sortDedup3 l))).mpr fun u => ?_
    rw [Finset.mem_sort, List.mem_toFinset, mem_sortDedup3]

/-! ### Polynomial time -/

theorem polyTime_insertSorted3 :
    ComputableInPolyTime (fun p : List (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => insertSorted3 p.1 p.2)
      (encPair (encList encNat3) encNat3) (encList encNat3) := by
  unfold insertSorted3 factLt
  fun_prop

theorem length_encList_eq {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun a => 2 * (e a).length + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [length_frame, ih]

theorem length_encList_sortDedup3_le (l : List (ℕ × ℕ × ℕ)) :
    (encList encNat3 (sortDedup3 l)).length ≤ (encList encNat3 l).length := by
  rw [length_encList_eq, length_encList_eq]
  have hsub : List.Subperm (sortDedup3 l) l :=
    (nodup_of_strictSorted (strictSorted_sortDedup3 l)).subperm fun u hu =>
      mem_sortDedup3.mp hu
  obtain ⟨l', hperm, hsubl⟩ := hsub
  rw [← (hperm.map (fun a => 2 * (encNat3 a).length + 1)).sum_eq]
  exact (hsubl.map _).sum_le_sum (fun _ _ => Nat.zero_le _)

theorem polyTime_sortDedup3 :
    ComputableInPolyTime sortDedup3 (encList encNat3) (encList encNat3) := by
  have h := foldl' (encA := encNat3) (encL := encList encNat3) (encB := encList encNat3)
    (list := fun l => l) (init := fun _ => []) (step := insertSorted3)
    id' (const []) polyTime_insertSorted3
    (B := fun l => (encList encNat3 l).length) PolyBounded.self
    (fun l i _ => (length_encList_sortDedup3_le (l.take i)).trans
      (by
        rw [length_encList_eq, length_encList_eq]
        exact ((List.take_sublist i l).map _).sum_le_sum (fun _ _ => Nat.zero_le _)))
  exact h

end Proof
