import Spec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Sorting a list of bit strings (with duplicates removed) in polynomial time
-/

namespace Proof

open Turing.MultiTapeTM ComputableInPolyTime

/-- Insert a word in a sorted list of words, unless it is already there. -/
def insWord (acc : List (List Bool)) (w : List Bool) : List (List Bool) :=
  if decide (w ∈ acc) then acc
  else acc.takeWhile (fun b => decide (b < w)) ++ w :: acc.dropWhile (fun b => decide (b < w))

/-- Sort a list of words and remove duplicates (insertion sort). -/
def sortWords (l : List (List Bool)) : List (List Bool) := l.foldl insWord []

theorem insWord_eq (acc : List (List Bool)) (w : List Bool) :
    insWord acc w = if w ∈ acc then acc else acc.orderedInsert (· ≤ ·) w := by
  unfold insWord
  simp only [decide_eq_true_eq]
  split_ifs
  · rfl
  · rw [List.orderedInsert_eq_take_drop]
    simp [not_le]

theorem insWord_spec (acc : List (List Bool)) (w : List Bool)
    (hs : acc.Pairwise (· ≤ ·)) (hn : acc.Nodup) :
    (insWord acc w).Pairwise (· ≤ ·) ∧ (insWord acc w).Nodup ∧
      ∀ b, b ∈ insWord acc w ↔ b = w ∨ b ∈ acc := by
  rw [insWord_eq]
  split_ifs with h
  · refine ⟨hs, hn, fun b => ⟨Or.inr, ?_⟩⟩
    rintro (rfl | hb)
    · exact h
    · exact hb
  · refine ⟨hs.orderedInsert _ _, ?_, fun b => ?_⟩
    · exact (List.perm_orderedInsert _ _ _).nodup_iff.2 (List.nodup_cons.2 ⟨h, hn⟩)
    · rw [(List.perm_orderedInsert _ _ _).mem_iff, List.mem_cons]

theorem foldl_insWord_spec (l acc : List (List Bool))
    (hs : acc.Pairwise (· ≤ ·)) (hn : acc.Nodup) :
    (l.foldl insWord acc).Pairwise (· ≤ ·) ∧ (l.foldl insWord acc).Nodup ∧
      ∀ b, b ∈ l.foldl insWord acc ↔ b ∈ l ∨ b ∈ acc := by
  induction l generalizing acc with
  | nil => simp [hs, hn]
  | cons a l ih =>
    obtain ⟨h1, h2, h3⟩ := insWord_spec acc a hs hn
    obtain ⟨k1, k2, k3⟩ := ih _ h1 h2
    refine ⟨k1, k2, fun b => ?_⟩
    rw [List.foldl_cons, k3, h3, List.mem_cons]
    tauto

theorem sortWords_eq_sort (l : List (List Bool)) :
    sortWords l = (l.toFinset).sort (· ≤ ·) := by
  obtain ⟨h1, h2, h3⟩ := foldl_insWord_spec l [] List.Pairwise.nil List.nodup_nil
  apply List.Perm.eq_of_pairwise' h1 (Finset.pairwise_sort _ _)
  rw [List.perm_ext_iff_of_nodup h2 (Finset.sort_nodup _ _)]
  intro b
  rw [Finset.mem_sort, List.mem_toFinset]
  simpa using h3 b

theorem length_encList_insWord (acc : List (List Bool)) (w : List Bool) :
    (encList encBits (insWord acc w)).length ≤
      (encList encBits acc).length + (2 * w.length + 1) := by
  rw [insWord_eq]
  split_ifs
  · omega
  · have hp := (List.perm_orderedInsert (· ≤ ·) w acc)
    have : (encList encBits (acc.orderedInsert (· ≤ ·) w)).length =
        (encList encBits (w :: acc)).length := by
      exact (hp.flatMap_right (frame ∘ encBits)).length_eq
    rw [this, encList_cons, List.length_append, length_frame]
    simp only [encBits_apply]
    omega

/-- Sorting (with duplicate removal) a computed list of words is polynomial-time. -/
theorem sortWords_polyTime {γ : Type} {encIn : γ ↪ List Bool} {words : γ → List (List Bool)}
    (hw : ComputableInPolyTime words encIn (encList encBits)) :
    ComputableInPolyTime (fun x => sortWords (words x)) encIn (encList encBits) := by
  have hle : ComputableInPolyTime
      (fun p : ((γ × List (List Bool)) × List Bool) × List Bool => decide (p.1.2 ≤ p.2))
      (encPair (encPair (encPair encIn (encList encBits)) encBits) encBits) encBool :=
    bits_lex_le.comp ((snd _ _).comp (fst _ _) |>.prod (snd _ _))
  have hpred : ComputableInPolyTime
      (fun p : ((γ × List (List Bool)) × List Bool) × List Bool => decide (p.2 < p.1.2))
      (encPair (encPair (encPair encIn (encList encBits)) encBits) encBits) encBool :=
    (bool_not.comp hle).of_enc_eq (fun p => by simp only [Function.comp_apply, ← _root_.decide_not, not_le])
  have hacc : ComputableInPolyTime (fun p : (γ × List (List Bool)) × List Bool => p.1.2)
      (encPair (encPair encIn (encList encBits)) encBits) (encList encBits) :=
    (snd _ _).comp (fst _ _)
  have hval : ComputableInPolyTime (fun p : (γ × List (List Bool)) × List Bool => p.2)
      (encPair (encPair encIn (encList encBits)) encBits) encBits := snd _ _
  have ht := takeWhileWithInput (pred := fun p b => decide (b < p.2)) hacc hpred
  have hd := dropWhileWithInput (pred := fun p b => decide (b < p.2)) hacc hpred
  have hstep : ComputableInPolyTime
      (fun p : (γ × List (List Bool)) × List Bool => insWord p.1.2 p.2)
      (encPair (encPair encIn (encList encBits)) encBits) (encList encBits) := by
    unfold insWord
    exact ite' (decide_mem hacc hval) hacc (listAppend' ht (cons' hval hd))
  have hfold := foldlWithInput_of_bounded_growth (encIn := encIn) (encA := encBits)
    (encB := encList encBits) (list := words) (init := fun _ => [])
    (step := fun _ acc w => insWord acc w)
    (const _) ⟨hw, hstep, inferInstance, inferInstance⟩
    (growth := fun x => 2 * (encList encBits (words x)).length + 1)
    ⟨((PolyBounded.const 2).mul hw.polyBounded_length).add (.const 1),
      fun x acc w hw' => by
        have := SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits) _ w hw'
        have h2 := length_encList_insWord acc w
        simp only [encBits_apply] at this
        omega⟩
  exact hfold

end Proof
