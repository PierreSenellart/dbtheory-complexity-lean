import Proof.Reduction
import Proof.PTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Sorting finite sets of bit strings in polynomial time

`Spec.encFinset` writes a finite set as the sorted list of the encodings of its elements. We
compute that list by insertion sort with deduplication (`sortDedup`), which is polynomial-time,
and we express the encodings of the automata of the reduction through it.
-/

namespace Proof

open Turing.MultiTapeTM

/-- Insert a bit string in a sorted list, unless it is already there. -/
def insSD (l : List (List Bool)) (x : List Bool) : List (List Bool) :=
  if x ∈ l then l
  else l.takeWhile (fun b => !decide (x ≤ b)) ++ x :: l.dropWhile (fun b => !decide (x ≤ b))

/-- Insertion sort with deduplication. -/
def sortDedup (l : List (List Bool)) : List (List Bool) := l.foldl insSD []

theorem insSD_eq (l : List (List Bool)) (x : List Bool) (hx : x ∉ l) :
    insSD l x = l.orderedInsert (· ≤ ·) x := by
  rw [insSD, if_neg hx, List.orderedInsert_eq_take_drop]
  simp only [decide_not]

theorem insSD_spec (l : List (List Bool)) (x : List Bool) (hs : l.Pairwise (· ≤ ·))
    (hn : l.Nodup) : (insSD l x).Pairwise (· ≤ ·) ∧ (insSD l x).Nodup ∧
      ∀ y, y ∈ insSD l x ↔ y = x ∨ y ∈ l := by
  by_cases hx : x ∈ l
  · rw [insSD, if_pos hx]
    refine ⟨hs, hn, fun y => ⟨Or.inr, ?_⟩⟩
    rintro (rfl | h)
    · exact hx
    · exact h
  · rw [insSD_eq l x hx]
    have hp := List.perm_orderedInsert (· ≤ ·) x l
    refine ⟨hs.orderedInsert x l, hp.nodup_iff.2 (List.nodup_cons.2 ⟨hx, hn⟩), fun y => ?_⟩
    rw [hp.mem_iff, List.mem_cons]

theorem sortDedup_spec (l : List (List Bool)) : (sortDedup l).Pairwise (· ≤ ·) ∧
    (sortDedup l).Nodup ∧ ∀ y, y ∈ sortDedup l ↔ y ∈ l := by
  have key : ∀ (l acc : List (List Bool)), acc.Pairwise (· ≤ ·) → acc.Nodup →
      (l.foldl insSD acc).Pairwise (· ≤ ·) ∧ (l.foldl insSD acc).Nodup ∧
        ∀ y, y ∈ l.foldl insSD acc ↔ y ∈ l ∨ y ∈ acc := by
    intro l
    induction l with
    | nil => intro acc hs hn; simp [hs, hn]
    | cons x l ih =>
      intro acc hs hn
      obtain ⟨h1, h2, h3⟩ := insSD_spec acc x hs hn
      obtain ⟨h4, h5, h6⟩ := ih _ h1 h2
      refine ⟨h4, h5, fun y => ?_⟩
      rw [List.foldl_cons, h6, h3, List.mem_cons]
      tauto
  obtain ⟨h1, h2, h3⟩ := key l [] List.Pairwise.nil List.nodup_nil
  refine ⟨h1, h2, fun y => ?_⟩
  have := h3 y
  simp only [List.not_mem_nil, or_false] at this
  exact this

theorem sort_eq_sortDedup (s : Finset (List Bool)) (l : List (List Bool))
    (h : ∀ x, x ∈ s ↔ x ∈ l) : s.sort (· ≤ ·) = sortDedup l := by
  obtain ⟨h1, h2, h3⟩ := sortDedup_spec l
  apply List.Perm.eq_of_pairwise' (Finset.pairwise_sort s _) h1
  apply (List.perm_ext_iff_of_nodup (Finset.sort_nodup s _) h2).2
  intro y
  rw [Finset.mem_sort, h, h3]

theorem insSD_length_le (l : List (List Bool)) (x : List Bool) :
    (encList encBits (insSD l x)).length ≤ (encList encBits l).length + 2 * x.length + 1 := by
  by_cases hx : x ∈ l
  · rw [insSD, if_pos hx]; omega
  · rw [insSD, if_neg hx]
    have : (l.takeWhile (fun b => !decide (x ≤ b)) ++ l.dropWhile (fun b => !decide (x ≤ b))) = l :=
      List.takeWhile_append_dropWhile
    have hl := congrArg (fun l => (encList encBits l).length) this
    simp only [length_encList, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] at hl ⊢
    simp only [encBits_apply] at hl ⊢
    omega

theorem insSD_polyTime : ComputableInPolyTime (fun p : List (List Bool) × List Bool => insSD p.1 p.2)
    (encPair (encList encBits) encBits) (encList encBits) := by
  unfold insSD
  have hle : ComputableInPolyTime
      (fun q : (List (List Bool) × List Bool) × List Bool => !decide (q.1.2 ≤ q.2))
      (encPair (encPair (encList encBits) encBits) encBits) encBool :=
    ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bits_lex_le.comp
      ((ComputableInPolyTime.snd _ _ |>.comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _)))
  have ht := ComputableInPolyTime.takeWhileWithInput
    (pred := fun (p : List (List Bool) × List Bool) b => !decide (p.2 ≤ b))
    (ComputableInPolyTime.fst _ _) hle
  have hd := ComputableInPolyTime.dropWhileWithInput
    (pred := fun (p : List (List Bool) × List Bool) b => !decide (p.2 ≤ b))
    (ComputableInPolyTime.fst _ _) hle
  have hm := ComputableInPolyTime.decide_mem (ComputableInPolyTime.fst (encList encBits) encBits)
    (ComputableInPolyTime.snd (encList encBits) encBits)
  simpa using ComputableInPolyTime.ite' hm (ComputableInPolyTime.fst _ _)
    (ComputableInPolyTime.listAppend' ht (ComputableInPolyTime.cons' (ComputableInPolyTime.snd _ _) hd))

theorem length_le_of_mem (l : List (List Bool)) (v : List Bool) (hv : v ∈ l) :
    2 * v.length + 1 ≤ (encList encBits l).length := by
  rw [length_encList]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a => 2 * (encBits a).length + 1) hv)
  simpa using this

theorem sortDedup_polyTime : ComputableInPolyTime sortDedup (encList encBits) (encList encBits) := by
  have h := ComputableInPolyTime.foldlWith_of_bounded_growth (encP := encList encBits)
    (encL := encList encBits) (encA := encBits) (encB := encList encBits)
    (par := fun l : List (List Bool) => l) (list := fun l => l) (init := fun _ => [])
    (step := fun _ s v => insSD s v) ComputableInPolyTime.id' ComputableInPolyTime.id'
    (ComputableInPolyTime.const [])
    (insSD_polyTime.comp (((ComputableInPolyTime.fst _ _).snd').prod (ComputableInPolyTime.snd _ _)))
    (growth := fun l => 2 * (encList encBits l).length + 1)
    (PolyBounded.of_forall_le 3 1 fun l => by simp; omega)
    (fun l st v hv => by
      have := insSD_length_le st v
      have := length_le_of_mem l v hv
      omega)
  exact h

end Proof
