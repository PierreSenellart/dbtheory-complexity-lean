import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-! # Sorting bit strings in polynomial time, and the set code of `Spec` -/

namespace Proof

open Turing.MultiTapeTM ComputableInPolyTime

/-- Insert a word into a strictly increasing list of words, omitting duplicates. -/
def insertBits (m : List (List Bool)) (w : List Bool) : List (List Bool) :=
  m.filter (fun u => decide (u < w)) ++ [w] ++ m.filter (fun u => decide (w < u))

/-- Sort and deduplicate a list of words. -/
def sortBits (L : List (List Bool)) : List (List Bool) := L.foldl insertBits []

theorem mem_insertBits {m : List (List Bool)} {w u : List Bool} :
    u ∈ insertBits m w ↔ u ∈ m ∨ u = w := by
  simp only [insertBits, List.append_assoc, List.mem_append, List.mem_filter,
    List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
  rcases lt_trichotomy u w with h | rfl | h
  · constructor
    · rintro (h1 | h2 | h3)
      · exact Or.inl h1.1
      · exact Or.inr h2
      · exact Or.inl h3.1
    · rintro (h1 | h2)
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr (Or.inl h2)
  · simp
  · constructor
    · rintro (h1 | h2 | h3)
      · exact Or.inl h1.1
      · exact Or.inr h2
      · exact Or.inl h3.1
    · rintro (h1 | h2)
      · exact Or.inr (Or.inr ⟨h1, h⟩)
      · exact Or.inr (Or.inl h2)

theorem pairwise_insertBits {m : List (List Bool)} (hm : m.Pairwise (· < ·)) (w : List Bool) :
    (insertBits m w).Pairwise (· < ·) := by
  unfold insertBits
  rw [List.pairwise_append]
  refine ⟨List.pairwise_append.mpr ⟨hm.filter _, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩,
    hm.filter _, fun a ha b hb => ?_⟩
  · exact List.mem_singleton.mp hb ▸ of_decide_eq_true (List.mem_filter.mp ha).2
  · have hb' : w < b := of_decide_eq_true (List.mem_filter.mp hb).2
    exact (List.mem_append.mp ha).elim
      (fun ha1 => lt_trans (of_decide_eq_true (List.mem_filter.mp ha1).2) hb')
      fun ha2 => List.mem_singleton.mp ha2 ▸ hb'

theorem foldl_insertBits_props (L acc : List (List Bool)) (hacc : acc.Pairwise (· < ·)) :
    (L.foldl insertBits acc).Pairwise (· < ·) ∧
      ∀ u, u ∈ L.foldl insertBits acc ↔ u ∈ acc ∨ u ∈ L := by
  induction L generalizing acc with
  | nil => exact ⟨hacc, fun _ => by simp⟩
  | cons v vs ih =>
    obtain ⟨hcan, hmem⟩ := ih (insertBits acc v) (pairwise_insertBits hacc v)
    exact ⟨hcan, fun u => by
      simp only [List.foldl_cons, hmem, mem_insertBits, List.mem_cons]; tauto⟩

theorem pairwise_sortBits (L : List (List Bool)) : (sortBits L).Pairwise (· < ·) :=
  (foldl_insertBits_props L [] List.Pairwise.nil).1

theorem mem_sortBits {L : List (List Bool)} {u : List Bool} : u ∈ sortBits L ↔ u ∈ L := by
  have := (foldl_insertBits_props L [] List.Pairwise.nil).2 u
  simpa [sortBits] using this

theorem nodup_sortBits (L : List (List Bool)) : (sortBits L).Nodup :=
  (pairwise_sortBits L).imp ne_of_lt

theorem sort_toFinset_eq_sortBits (L : List (List Bool)) :
    L.toFinset.sort (· ≤ ·) = sortBits L := by
  have h1 : (sortBits L).toFinset = L.toFinset := by
    ext u; simp [mem_sortBits]
  rw [← h1]
  exact (List.toFinset_sort (· ≤ ·) (nodup_sortBits L)).mpr
    ((pairwise_sortBits L).imp le_of_lt)

/-- The set code of `Spec` of a list of facts. -/
theorem setCode_toFinset (l : List Problem.Fact) :
    Spec.setCode l.toFinset = Spec.listCode Spec.bitsCode (sortBits (l.map Spec.factCode)) := by
  rw [Spec.setCode, ← sort_toFinset_eq_sortBits]
  congr 2
  ext u; simp

/-! ## Polynomial time -/

theorem computableInPolyTime_bits_lt :
    ComputableInPolyTime (fun p : List Bool × List Bool => decide (p.1 < p.2))
      (encPair encBits encBits) encBool := by
  have h := ComputableInPolyTime.bits_lex_le.comp
    ((ComputableInPolyTime.snd encBits encBits).prod (ComputableInPolyTime.fst encBits encBits))
  have h2 := (of_finite (fun b : Bool => !b) (encIn := encBool) (encOut := encBool)).comp h
  have heq : (fun p : List Bool × List Bool => decide (p.1 < p.2)) =
      (fun p => (fun b : Bool => !b) ((fun p : List Bool × List Bool => decide (p.1 ≤ p.2))
        (p.2, p.1))) := funext fun p => by
    simp only [← _root_.decide_not, not_le]
  rw [heq]; exact h2

theorem sum_map_le_of_nodup_subset {β : Type} (w : β → ℕ) {l₁ l₂ : List β} (hd : l₁.Nodup)
    (hs : l₁ ⊆ l₂) : (l₁.map w).sum ≤ (l₂.map w).sum := by
  obtain ⟨l, hp, hl⟩ := List.subperm_of_subset hd hs
  rw [← (hp.map w).sum_eq]
  exact (hl.map w).sum_le_sum fun _ _ => Nat.zero_le _

theorem length_encList_sortBits_le (L : List (List Bool)) :
    (encList encBits (sortBits L)).length ≤ (encList encBits L).length := by
  rw [length_encList, length_encList]
  exact sum_map_le_of_nodup_subset _ (nodup_sortBits L) fun u hu => mem_sortBits.mp hu

theorem computableInPolyTime_insertBits :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool => insertBits p.1 p.2)
      (encPair (encList encBits) encBits) (encList encBits) := by
  unfold insertBits
  have hl := ComputableInPolyTime.fst (encList encBits) encBits
  have hw := ComputableInPolyTime.snd (encList encBits) encBits
  have h1 : ComputableInPolyTime
      (fun p : List (List Bool) × List Bool => p.1.filter fun u => decide (u < p.2))
      (encPair (encList encBits) encBits) (encList encBits) :=
    filterWithInput hl (computableInPolyTime_bits_lt.comp
      ((ComputableInPolyTime.snd _ _).prod (hw.comp (ComputableInPolyTime.fst _ _))))
  have h2 : ComputableInPolyTime
      (fun p : List (List Bool) × List Bool => p.1.filter fun u => decide (p.2 < u))
      (encPair (encList encBits) encBits) (encList encBits) :=
    filterWithInput hl (computableInPolyTime_bits_lt.comp
      ((hw.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
  have h3 : ComputableInPolyTime (fun p : List (List Bool) × List Bool => [p.2])
      (encPair (encList encBits) encBits) (encList encBits) :=
    (ComputableInPolyTime.cons encBits).comp (hw.prod (const []))
  exact (listAppend encBits).comp (((listAppend encBits).comp (h1.prod h3)).prod h2)

theorem computableInPolyTime_sortBits :
    ComputableInPolyTime sortBits (encList encBits) (encList encBits) := by
  let eM := encList encBits
  exact foldl' (encA := encBits) (encL := eM) (encB := eM)
    (list := fun x => x) (init := fun _ => []) (step := insertBits)
    id' (const []) computableInPolyTime_insertBits
    (B := fun L => (eM L).length) PolyBounded.self
    (fun L i _ => by
      change (eM (sortBits (L.take i))).length ≤ _
      refine (length_encList_sortBits_le _).trans ?_
      rw [length_encList, length_encList]
      exact (List.take_sublist i L).map _ |>.sum_le_sum fun _ _ => Nat.zero_le _)

end Proof
