import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime

/-!
# Sorting bit strings in polynomial time

Insertion sort with deduplication of a list of bit strings, for the lexicographic order.
-/

open Turing.MultiTapeTM

namespace Proof

/-- Insert `w` into a strictly sorted list, dropping duplicates. -/
def insWord (acc : List (List Bool)) (w : List Bool) : List (List Bool) :=
  acc.filter (fun b => !decide (w ≤ b)) ++ w :: acc.filter (fun b => !decide (b ≤ w))

/-- Sort and deduplicate. -/
def sortWords (l : List (List Bool)) : List (List Bool) := l.foldl insWord []

theorem insWord_polyTime :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool => insWord p.1 p.2)
      (encPair (encList encBits) encBits) (encList encBits) := by
  have h1 : ComputableInPolyTime
      (fun q : (List (List Bool) × List Bool) × List Bool => !decide (q.1.2 ≤ q.2))
      (encPair (encPair (encList encBits) encBits) encBits) encBool :=
    ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bits_lex_le.comp
      (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _)))
  have h2 : ComputableInPolyTime
      (fun q : (List (List Bool) × List Bool) × List Bool => !decide (q.2 ≤ q.1.2))
      (encPair (encPair (encList encBits) encBits) encBits) encBool :=
    ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bits_lex_le.comp
      ((ComputableInPolyTime.snd _ _).prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))))
  have hf1 := ComputableInPolyTime.filterWithInput
    (test := fun (p : List (List Bool) × List Bool) b => !decide (p.2 ≤ b))
    (ComputableInPolyTime.fst _ _) h1
  have hf2 := ComputableInPolyTime.filterWithInput
    (test := fun (p : List (List Bool) × List Bool) b => !decide (b ≤ p.2))
    (ComputableInPolyTime.fst _ _) h2
  unfold insWord
  exact (ComputableInPolyTime.listAppend encBits).comp
    (hf1.prod ((ComputableInPolyTime.cons encBits).comp ((ComputableInPolyTime.snd _ _).prod hf2)))


theorem length_encList_filter_add_le (p q : List Bool → Bool)
    (hpq : ∀ b, ¬ (p b = true ∧ q b = true)) (l : List (List Bool)) :
    (encList encBits (l.filter p)).length + (encList encBits (l.filter q)).length ≤
      (encList encBits l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := hpq a
    simp only [length_encList] at ih ⊢
    by_cases hp : p a = true <;> by_cases hq : q a = true <;>
      simp_all <;> omega

theorem length_encList_insWord_le (acc : List (List Bool)) (w : List Bool) :
    (encList encBits (insWord acc w)).length ≤
      (encList encBits acc).length + (2 * w.length + 1) := by
  have h := length_encList_filter_add_le (fun b => !decide (w ≤ b)) (fun b => !decide (b ≤ w))
    (fun b ⟨h1, h2⟩ => by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le] at h1 h2
      exact lt_asymm h1 h2) acc
  simp only [insWord, length_encList, List.map_append, List.sum_append, List.map_cons,
    List.sum_cons] at h ⊢
  simp only [encBits, Function.Embedding.refl_apply] at h ⊢
  omega

theorem sortWords_polyTime :
    ComputableInPolyTime sortWords (encList encBits) (encList encBits) := by
  unfold sortWords
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (step := fun _ acc w => insWord acc w) (ComputableInPolyTime.const [])
    ⟨ComputableInPolyTime.id', insWord_polyTime.comp
      (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _)), inferInstance, inferInstance⟩
    (growth := fun l => (encList encBits l).length) ⟨.self, ?_⟩
  intro l acc w hw
  refine (length_encList_insWord_le acc w).trans (Nat.add_le_add_left ?_ _)
  rw [length_encList]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a => 2 * (encBits a).length + 1) hw)
  simpa [encBits] using this

/-! ### Correctness -/

theorem insWord_mem (acc : List (List Bool)) (w b : List Bool) :
    b ∈ insWord acc w ↔ b = w ∨ b ∈ acc := by
  simp only [insWord, List.mem_append, List.mem_filter, List.mem_cons, Bool.not_eq_true',
    decide_eq_false_iff_not, not_le]
  constructor
  · rintro (⟨h, -⟩ | rfl | ⟨h, -⟩)
    · exact Or.inr h
    · exact Or.inl rfl
    · exact Or.inr h
  · rintro (rfl | h)
    · exact Or.inr (Or.inl rfl)
    · rcases lt_trichotomy b w with hbw | rfl | hbw
      · exact Or.inl ⟨h, hbw⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨h, hbw⟩)

theorem insWord_sorted (acc : List (List Bool)) (w : List Bool)
    (h : acc.Pairwise (· < ·)) : (insWord acc w).Pairwise (· < ·) := by
  unfold insWord
  rw [List.pairwise_append, List.pairwise_cons]
  refine ⟨h.filter _, ⟨?_, h.filter _⟩, ?_⟩
  · intro b hb
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hb
    exact hb.2
  · intro a ha b hb
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at ha
    simp only [List.mem_cons, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
      not_le] at hb
    rcases hb with rfl | hb
    · exact ha.2
    · exact ha.2.trans hb.2

theorem foldl_insWord_spec (l acc : List (List Bool)) (h : acc.Pairwise (· < ·)) :
    (l.foldl insWord acc).Pairwise (· < ·) ∧
      ∀ b, b ∈ l.foldl insWord acc ↔ b ∈ l ∨ b ∈ acc := by
  induction l generalizing acc with
  | nil => simp [h]
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih (insWord acc a) (insWord_sorted acc a h)
    refine ⟨h1, fun b => ?_⟩
    rw [List.foldl_cons, h2, insWord_mem]
    simp only [List.mem_cons]
    tauto

theorem sortWords_eq (l : List (List Bool)) :
    sortWords l = l.toFinset.sort (· ≤ ·) := by
  obtain ⟨h1, h2⟩ := foldl_insWord_spec l [] List.Pairwise.nil
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (h1.imp le_of_lt)
    (Finset.pairwise_sort _ _) ?_
  rw [List.perm_ext_iff_of_nodup]
  · intro b
    simp only [sortWords, h2, List.not_mem_nil, or_false, Finset.mem_sort, List.mem_toFinset]
  · exact h1.imp ne_of_lt
  · exact Finset.sort_nodup _ _

end Proof
