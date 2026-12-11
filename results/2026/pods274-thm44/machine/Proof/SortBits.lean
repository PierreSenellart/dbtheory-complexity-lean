import Spec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.ComponentBounds

/-!
# Sorting and deduplicating lists of bit strings

`sortDedupBits l` is the strictly increasing (lexicographic) list of the distinct words of `l`;
it equals `l.toFinset.sort (· ≤ ·)`, the canonical form used by `Spec.encFinsetBy`, and it is
computable in polynomial time.
-/

open Turing.MultiTapeTM ComputableInPolyTime

namespace Proof

/-- Insert `w` into a strictly increasing list of words, omitting duplicates. -/
def insertSortedBits (m : List (List Bool)) (w : List Bool) : List (List Bool) :=
  m.filter (fun u => !decide (w ≤ u)) ++ [w] ++ m.filter (fun u => !decide (u ≤ w))

/-- Sort and deduplicate a list of words. -/
def sortDedupBits (l : List (List Bool)) : List (List Bool) := l.foldl insertSortedBits []

theorem mem_insertSortedBits {m : List (List Bool)} {w u : List Bool} :
    u ∈ insertSortedBits m w ↔ u ∈ m ∨ u = w := by
  simp only [insertSortedBits, List.append_assoc, List.mem_append, List.mem_filter,
    List.mem_cons, List.not_mem_nil, or_false, Bool.not_eq_true', decide_eq_false_iff_not,
    not_le]
  rcases lt_trichotomy u w with h | rfl | h
  · constructor
    · rintro (⟨hu, -⟩ | rfl | ⟨hu, -⟩) <;> simp_all
    · rintro (hu | rfl)
      · exact Or.inl ⟨hu, h⟩
      · exact absurd h (lt_irrefl _)
  · simp
  · constructor
    · rintro (⟨hu, -⟩ | rfl | ⟨hu, -⟩) <;> simp_all
    · rintro (hu | rfl)
      · exact Or.inr (Or.inr ⟨hu, h⟩)
      · exact absurd h (lt_irrefl _)

theorem pairwise_insertSortedBits {m : List (List Bool)} (hm : m.Pairwise (· < ·))
    (w : List Bool) : (insertSortedBits m w).Pairwise (· < ·) := by
  unfold insertSortedBits
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨hm.filter _, List.pairwise_singleton _ _, ?_⟩, hm.filter _, ?_⟩
  · intro a ha b hb
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at ha
    simp only [List.mem_singleton] at hb
    exact hb ▸ ha.2
  · intro a ha b hb
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hb
    simp only [List.mem_append, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
      not_le, List.mem_singleton] at ha
    rcases ha with ⟨_, ha⟩ | rfl
    · exact ha.trans hb.2
    · exact hb.2

theorem sortDedupBits_props (l : List (List Bool)) :
    ∀ acc : List (List Bool), acc.Pairwise (· < ·) →
      (l.foldl insertSortedBits acc).Pairwise (· < ·) ∧
        ∀ u, u ∈ l.foldl insertSortedBits acc ↔ u ∈ acc ∨ u ∈ l := by
  induction l with
  | nil => intro acc h; simp [h]
  | cons a l ih =>
    intro acc h
    obtain ⟨h1, h2⟩ := ih (insertSortedBits acc a) (pairwise_insertSortedBits h a)
    refine ⟨h1, fun u => ?_⟩
    rw [List.foldl_cons, h2, mem_insertSortedBits, List.mem_cons]
    tauto

theorem pairwise_sortDedupBits (l : List (List Bool)) :
    (sortDedupBits l).Pairwise (· < ·) :=
  (sortDedupBits_props l [] List.Pairwise.nil).1

@[simp] theorem mem_sortDedupBits {l : List (List Bool)} {u : List Bool} :
    u ∈ sortDedupBits l ↔ u ∈ l := by
  have := (sortDedupBits_props l [] List.Pairwise.nil).2 u
  simpa [sortDedupBits] using this

theorem nodup_sortDedupBits (l : List (List Bool)) : (sortDedupBits l).Nodup :=
  (pairwise_sortDedupBits l).imp (fun h => ne_of_lt h)

theorem toFinset_sortDedupBits (l : List (List Bool)) :
    (sortDedupBits l).toFinset = l.toFinset := by
  ext u; simp

/-- `sortDedupBits` computes the canonical sorted list of the finite set of words. -/
theorem sortDedupBits_eq_sort (l : List (List Bool)) :
    sortDedupBits l = l.toFinset.sort (· ≤ ·) := by
  rw [← toFinset_sortDedupBits]
  exact ((List.toFinset_sort (· ≤ ·) (nodup_sortDedupBits l)).2
    ((pairwise_sortDedupBits l).imp le_of_lt)).symm

theorem length_sortDedupBits_le (l : List (List Bool)) :
    (sortDedupBits l).length ≤ l.length := by
  rw [← List.toFinset_card_of_nodup (nodup_sortDedupBits l), toFinset_sortDedupBits]
  exact List.toFinset_card_le l

/-- The encoding of a finite set given as the elements of a list. -/
theorem encFinsetBy_toFinset {α : Type} [DecidableEq α] (e : α ↪ List Bool) (l : List α) :
    Spec.encFinsetBy e l.toFinset = encList encBits (sortDedupBits (l.map e)) := by
  rw [sortDedupBits_eq_sort]
  change encList encBits ((l.toFinset.map e).sort (· ≤ ·)) = _
  congr 2
  ext u
  simp

/-! ### Polynomial time -/

theorem computableInPolyTime_insertSortedBits :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool => insertSortedBits p.1 p.2)
      (encPair (encList encBits) encBits) (encList encBits) := by
  unfold insertSortedBits
  have h1 : ComputableInPolyTime (fun p : List (List Bool) × List Bool =>
      p.1.filter (fun u => !decide (p.2 ≤ u))) (encPair (encList encBits) encBits)
      (encList encBits) :=
    filterWithInput (fst _ _)
      (bool_not.comp (bits_lex_le.comp ((snd _ _).comp (fst _ _) |>.prod (snd _ _))))
  have h2 : ComputableInPolyTime (fun p : List (List Bool) × List Bool =>
      p.1.filter (fun u => !decide (u ≤ p.2))) (encPair (encList encBits) encBits)
      (encList encBits) :=
    filterWithInput (fst _ _)
      (bool_not.comp (bits_lex_le.comp ((snd _ _).prod ((snd _ _).comp (fst _ _)))))
  exact listAppend' (listAppend' h1 (cons' (snd _ _) (const _))) h2

theorem length_encList_sortDedupBits_le (l : List (List Bool)) :
    (encList encBits (sortDedupBits l)).length ≤
      l.length * (2 * (encList encBits l).length + 1) :=
  (length_encList_le encBits (sortDedupBits l) fun u hu =>
    by simp only [enc_component, mem_sortDedupBits.mp hu]).trans
      (Nat.mul_le_mul_right _ (length_sortDedupBits_le l))

theorem computableInPolyTime_sortDedupBits :
    ComputableInPolyTime sortDedupBits (encList encBits) (encList encBits) := by
  let eM := encList encBits
  exact foldl' (encA := encBits) (encL := eM) (encB := eM)
    (list := fun x => x) (init := fun _ => []) (step := insertSortedBits)
    id' (const []) computableInPolyTime_insertSortedBits
    (B := fun vs => (eM vs).length * (2 * (eM vs).length + 1))
    (PolyBounded.self.mul (((PolyBounded.const 2).mul .self).add (.const 1)))
    (fun vs i _ => by
      change (eM (sortDedupBits (vs.take i))).length ≤ _
      have htake := length_encList_sublist encBits (List.take_sublist i vs)
      have hlen := (List.length_take_le' i vs).trans
        (SizedListEncoding.length_le (encA := encBits) (encL := eM) vs)
      exact (length_encList_sortDedupBits_le (vs.take i)).trans
        (Nat.mul_le_mul hlen (Nat.add_le_add_right (Nat.mul_le_mul_left 2 htake) 1)))

end Proof
