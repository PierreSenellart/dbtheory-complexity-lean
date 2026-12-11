import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

open Turing.MultiTapeTM

namespace ProofSort

/-- Insert `x` into a strictly sorted list, removing a copy of `x` if present. -/
def insertLex (acc : List (List Bool)) (x : List Bool) : List (List Bool) :=
  acc.filter (fun a => !decide (x ≤ a)) ++ x :: acc.filter (fun a => !decide (a ≤ x))

def sortDedup (l : List (List Bool)) : List (List Bool) := l.foldl insertLex []

theorem insertLex_polyTime :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool => insertLex p.1 p.2)
      (encPair (encList encBits) encBits) (encList encBits) := by
  have h1 : ComputableInPolyTime (fun q : List Bool × List Bool => !decide (q.1 ≤ q.2))
      (encPair encBits encBits) encBool :=
    ComputableInPolyTime.bool_not.comp ComputableInPolyTime.bits_lex_le
  have h2 : ComputableInPolyTime (fun q : List Bool × List Bool => !decide (q.2 ≤ q.1))
      (encPair encBits encBits) encBool :=
    ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bits_lex_le.comp
      ((ComputableInPolyTime.snd encBits encBits).prod (ComputableInPolyTime.fst encBits encBits)))
  have hA := ComputableInPolyTime.filterWith h1 (ComputableInPolyTime.snd (encList encBits) encBits)
    (ComputableInPolyTime.fst (encList encBits) encBits)
  have hB := ComputableInPolyTime.filterWith h2 (ComputableInPolyTime.snd (encList encBits) encBits)
    (ComputableInPolyTime.fst (encList encBits) encBits)
  exact (ComputableInPolyTime.listAppend encBits).comp (hA.prod ((ComputableInPolyTime.cons encBits).comp
    ((ComputableInPolyTime.snd (encList encBits) encBits).prod hB)))


theorem insertLex_pairwise {acc : List (List Bool)} (h : acc.Pairwise (· < ·)) (x : List Bool) :
    (insertLex acc x).Pairwise (· < ·) := by
  unfold insertLex
  rw [List.pairwise_append]
  refine ⟨h.filter _, ?_, ?_⟩
  · rw [List.pairwise_cons]
    refine ⟨fun b hb => ?_, h.filter _⟩
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hb
    exact hb.2
  · intro a ha b hb
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at ha
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ha.2
    · simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hb
      exact ha.2.trans hb.2

theorem mem_insertLex {acc : List (List Bool)} {x a : List Bool} :
    a ∈ insertLex acc x ↔ a = x ∨ a ∈ acc := by
  unfold insertLex
  simp only [List.mem_append, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
    not_le, List.mem_cons]
  constructor
  · rintro (⟨h, _⟩ | rfl | ⟨h, _⟩)
    · exact Or.inr h
    · exact Or.inl rfl
    · exact Or.inr h
  · rintro (rfl | h)
    · exact Or.inr (Or.inl rfl)
    · rcases lt_trichotomy a x with hax | rfl | hax
      · exact Or.inl ⟨h, hax⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨h, hax⟩)

theorem foldl_insertLex (l : List (List Bool)) :
    ∀ acc : List (List Bool), acc.Pairwise (· < ·) →
      (l.foldl insertLex acc).Pairwise (· < ·) ∧
        ∀ a, a ∈ l.foldl insertLex acc ↔ a ∈ acc ∨ a ∈ l := by
  induction l with
  | nil => intro acc h; simpa using h
  | cons x l ih =>
    intro acc h
    obtain ⟨h1, h2⟩ := ih (insertLex acc x) (insertLex_pairwise h x)
    refine ⟨h1, fun a => ?_⟩
    rw [List.foldl_cons, h2, mem_insertLex, List.mem_cons]
    tauto

theorem sortDedup_eq (l : List (List Bool)) : sortDedup l = l.toFinset.sort (· ≤ ·) := by
  obtain ⟨h1, h2⟩ := foldl_insertLex l [] List.Pairwise.nil
  have hperm : (sortDedup l).Perm (l.toFinset.sort (· ≤ ·)) := by
    apply List.perm_of_nodup_nodup_toFinset_eq
    · exact h1.imp (fun h => ne_of_lt h)
    · exact Finset.sort_nodup _ _
    · ext a
      simp only [List.mem_toFinset, Finset.sort_toFinset]
      unfold sortDedup
      rw [h2]
      simp
  apply hperm.eq_of_sortedLE
  · exact (h1.imp (fun h => le_of_lt h)).sortedLE
  · exact (Finset.pairwise_sort _ _).sortedLE

theorem sum_filter_add_sum_filter_le {α : Type*} (f : α → ℕ) (p q : α → Bool)
    (hpq : ∀ a, p a = true → q a = true → False) (l : List α) :
    ((l.filter p).map f).sum + ((l.filter q).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases hp : p a = true <;> by_cases hq : q a = true
    · exact (hpq a hp hq).elim
    · simp only [hp, hq, ite_true, List.map_cons, List.sum_cons]; simp at hq; simp; omega
    · simp only [hp, hq, ite_true, List.map_cons, List.sum_cons]; simp at hp; simp; omega
    · simp at hp hq; simp [hp, hq]; omega

theorem length_insertLex_le (acc : List (List Bool)) (x : List Bool) :
    (encList encBits (insertLex acc x)).length ≤
      (encList encBits acc).length + (2 * x.length + 1) := by
  unfold insertLex
  simp only [length_encList, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
    encBits_apply]
  have := sum_filter_add_sum_filter_le (fun a : List Bool => 2 * a.length + 1)
    (fun a => !decide (x ≤ a)) (fun a => !decide (a ≤ x)) (by
      intro a h1 h2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le] at h1 h2
      exact lt_asymm h1 h2) acc
  omega

theorem sortDedup_polyTime :
    ComputableInPolyTime sortDedup (encList encBits) (encList encBits) := by
  have h := ComputableInPolyTime.foldlWith_of_bounded_growth (encA := encBits)
    (encL := encList encBits) (encB := encList encBits) (encP := encBool)
    (par := fun _ => false) (list := id) (init := fun _ => [])
    (step := fun _ acc x => insertLex acc x) (ComputableInPolyTime.const false)
    ComputableInPolyTime.id' (ComputableInPolyTime.const [])
    (insertLex_polyTime.comp
      ((ComputableInPolyTime.fst (encPair encBool (encList encBits)) encBits).snd'.prod
        (ComputableInPolyTime.snd _ _)))
    (growth := fun l => (encList encBits l).length) .self ?_
  · exact h
  · intro l state value hv
    refine (length_insertLex_le state value).trans (Nat.add_le_add_left ?_ _)
    rw [length_encList]
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : List Bool => 2 * (encBits a).length + 1) hv)
    simpa using this

end ProofSort
