import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex

/-!
# Sorting bit strings lexicographically in polynomial time

`sortLex l` is the strictly increasing list of the distinct elements of `l`, for the
lexicographic order on `List Bool`; it is `l.toFinset.sort`, and it is polynomial-time.
-/

open Turing.MultiTapeTM ComputableInPolyTime

namespace Proof

/-- Insert `v` into a strictly increasing list, dropping a duplicate. -/
def insLex (m : List (List Bool)) (v : List Bool) : List (List Bool) :=
  m.filter (fun u => decide (u < v)) ++ [v] ++ m.filter (fun u => decide (v < u))

/-- Insertion sort with deduplication. -/
def sortLex (l : List (List Bool)) : List (List Bool) := l.foldl insLex []

theorem mem_insLex {m : List (List Bool)} {v u : List Bool} :
    u ∈ insLex m v ↔ u ∈ m ∨ u = v := by
  simp only [insLex, List.append_assoc, List.mem_append, List.mem_filter, List.mem_cons,
    List.not_mem_nil, or_false, decide_eq_true_eq]
  rcases lt_trichotomy u v with h | rfl | h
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

theorem pairwise_insLex {m : List (List Bool)} (hm : m.Pairwise (· < ·)) (v : List Bool) :
    (insLex m v).Pairwise (· < ·) := by
  unfold insLex
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨hm.filter _, List.pairwise_singleton _ _, ?_⟩, hm.filter _, ?_⟩
  · intro a ha b hb
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    simp only [List.mem_singleton] at hb
    subst hb; exact ha.2
  · intro a ha b hb
    simp only [List.mem_filter, decide_eq_true_eq] at hb
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact ha.2.trans hb.2
    · exact hb.2

theorem sortLex_spec (l : List (List Bool)) :
    (sortLex l).Pairwise (· < ·) ∧ ∀ u, u ∈ sortLex l ↔ u ∈ l := by
  unfold sortLex
  suffices h : ∀ acc : List (List Bool), acc.Pairwise (· < ·) →
      (l.foldl insLex acc).Pairwise (· < ·) ∧ ∀ u, u ∈ l.foldl insLex acc ↔ u ∈ acc ∨ u ∈ l by
    obtain ⟨h1, h2⟩ := h [] List.Pairwise.nil
    exact ⟨h1, fun u => by simpa using h2 u⟩
  induction l with
  | nil => intro acc hacc; simpa using hacc
  | cons a l ih =>
    intro acc hacc
    obtain ⟨h1, h2⟩ := ih (insLex acc a) (pairwise_insLex hacc a)
    refine ⟨h1, fun u => ?_⟩
    simp only [List.foldl_cons, h2, mem_insLex, List.mem_cons]
    tauto

theorem sortLex_eq (l : List (List Bool)) : sortLex l = l.toFinset.sort := by
  obtain ⟨h1, h2⟩ := sortLex_spec l
  refine List.SortedLT.eq_of_mem_iff (List.sortedLT_iff_pairwise.mpr h1)
    (Finset.sortedLT_sort _) fun u => ?_
  rw [h2, Finset.mem_sort, List.mem_toFinset]

theorem sum_le_of_nodup_subset {α : Type} [DecidableEq α] (g : α → ℕ) {s l : List α}
    (hs : s.Nodup) (hsl : ∀ a ∈ s, a ∈ l) : (s.map g).sum ≤ (l.map g).sum := by
  obtain ⟨t, hts, htl⟩ := hs.subperm hsl
  rw [← (hts.map g).sum_eq]
  exact (htl.map g).sum_le_sum fun _ _ => Nat.zero_le _

theorem insLex_polyTime : ComputableInPolyTime (fun p : List (List Bool) × List Bool => insLex p.1 p.2)
    (encPair (encList encBits) encBits) (encList encBits) := by
  have hlt : ComputableInPolyTime (fun p : (List (List Bool) × List Bool) × List Bool =>
      decide (p.2 < p.1.2)) (encPair (encPair (encList encBits) encBits) encBits) encBool := by
    have h := ComputableInPolyTime.bits_lex_le.comp
      (((snd (encList encBits) encBits).comp (fst _ encBits)).prod (snd _ encBits))
    have h2 := (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool)
      (fun b : Bool => !b)).comp h
    convert h2 using 1
    funext p; simp only [Function.comp_apply]; rw [← _root_.decide_not]; simp only [not_le]
  have hgt : ComputableInPolyTime (fun p : (List (List Bool) × List Bool) × List Bool =>
      decide (p.1.2 < p.2)) (encPair (encPair (encList encBits) encBits) encBits) encBool := by
    have h := ComputableInPolyTime.bits_lex_le.comp
      ((snd _ encBits).prod ((snd (encList encBits) encBits).comp (fst _ encBits)))
    have h2 := (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool)
      (fun b : Bool => !b)).comp h
    convert h2 using 1
    funext p; simp only [Function.comp_apply]; rw [← _root_.decide_not]; simp only [not_le]
  unfold insLex
  exact listAppend' (listAppend' (filterWithInput (fst _ _) hlt)
    ((cons encBits).comp ((snd _ _).prod (const []))))
    (filterWithInput (fst _ _) hgt)

theorem sortLex_polyTime : ComputableInPolyTime sortLex (encList encBits) (encList encBits) := by
  unfold sortLex
  refine foldl' (encA := encBits) (encL := encList encBits) (encB := encList encBits)
    (list := fun l => l) (init := fun _ => []) (step := insLex) id' (const []) insLex_polyTime
    (B := fun l => (encList encBits l).length) PolyBounded.self ?_
  intro l i _
  obtain ⟨h1, h2⟩ := sortLex_spec (l.take i)
  have hnd : (sortLex (l.take i)).Nodup := h1.imp ne_of_lt
  rw [length_encList, length_encList]
  exact sum_le_of_nodup_subset _ hnd fun a ha => List.mem_of_mem_take ((h2 a).1 ha)

end Proof
