import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length

/-!
# Sorting sets of bit vectors in polynomial time

Auxiliary results: the sets of vectors in `Spec.enc` are read as sorted lists, and a list of
vectors is turned into its set (sorted, without duplicates) in polynomial time by insertion sort.
-/

open Turing.MultiTapeTM

namespace Proof

/-- Transfer a polynomial-time certificate along an equality of encoded outputs. -/
theorem ComputableInPolyTime.transfer {α β γ : Type} {encIn : α ↪ List Bool}
    {encB : β ↪ List Bool} {encG : γ ↪ List Bool} {f : α → β} {g : α → γ}
    (h : ComputableInPolyTime f encIn encB) (heq : ∀ a, encG (g a) = encB (f a)) :
    ComputableInPolyTime g encIn encG := by
  obtain ⟨t, s, ht, hs, k, S, hS, tm, htm⟩ := h
  exact ⟨t, s, ht, hs, k, S, hS, tm, fun a => by rw [heq a]; exact htm a⟩

theorem sortedVectors_polyTime :
    ComputableInPolyTime Spec.sortedVectors Spec.encVectorSet (encList encBits) :=
  ComputableInPolyTime.of_eq (fun _ => rfl)

@[fun_prop]
theorem sortedVectors_polyTime' {α : Type} {enc : α ↪ List Bool} {f : α → Finset (List Bool)}
    (hf : ComputableInPolyTime f enc Spec.encVectorSet) :
    ComputableInPolyTime (fun a => Spec.sortedVectors (f a)) enc (encList encBits) :=
  sortedVectors_polyTime.comp hf

attribute [fun_prop] Spec.enc_Splus_polyTime Spec.enc_Sminus_polyTime Spec.enc_x_polyTime
  Spec.enc_ellNum_polyTime Spec.enc_ellDen_polyTime Spec.enc_mk_polyTime

@[fun_prop]
theorem bits_lt' {α : Type} {enc : α ↪ List Bool} {f g : α → List Bool}
    (hf : ComputableInPolyTime f enc encBits) (hg : ComputableInPolyTime g enc encBits) :
    ComputableInPolyTime (fun a => decide (f a < g a)) enc encBool := by
  have h : (fun a => decide (f a < g a)) = fun a => !decide (g a ≤ f a) := by
    funext a; simp only [← decide_not, not_le]
  rw [h]
  exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bits_lex_le.comp (hg.prod hf))

/-- Insert a vector into a strictly sorted list of vectors. -/
def insS (a : List Bool) (l : List (List Bool)) : List (List Bool) :=
  l.filter (fun b => decide (b < a)) ++ a :: l.filter (fun b => decide (a < b))

/-- Insertion sort without duplicates. -/
def srt (l : List (List Bool)) : List (List Bool) := l.foldl (fun acc a => insS a acc) []

theorem mem_insS {a b : List Bool} {l : List (List Bool)} : b ∈ insS a l ↔ b = a ∨ b ∈ l := by
  simp only [insS, List.mem_append, List.mem_filter, List.mem_cons, decide_eq_true_eq]
  constructor
  · rintro (⟨h, -⟩ | rfl | ⟨h, -⟩) <;> simp_all
  · rintro (rfl | h)
    · simp
    · rcases lt_trichotomy b a with h' | rfl | h' <;> simp_all

theorem insS_pairwise {a : List Bool} {l : List (List Bool)} (h : l.Pairwise (· < ·)) :
    (insS a l).Pairwise (· < ·) := by
  simp only [insS, List.pairwise_append, List.pairwise_cons, List.mem_filter, List.mem_cons,
    decide_eq_true_eq]
  refine ⟨h.filter _, ⟨fun b hb => hb.2, h.filter _⟩, ?_⟩
  rintro x ⟨-, hx⟩ y (rfl | ⟨-, hy⟩)
  · exact hx
  · exact hx.trans hy

theorem foldl_insS (l acc : List (List Bool)) (h : acc.Pairwise (· < ·)) :
    (l.foldl (fun acc a => insS a acc) acc).Pairwise (· < ·) ∧
      ∀ b, b ∈ l.foldl (fun acc a => insS a acc) acc ↔ b ∈ acc ∨ b ∈ l := by
  induction l generalizing acc with
  | nil => simp [h]
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih (insS a acc) (insS_pairwise h)
    refine ⟨h1, fun b => ?_⟩
    rw [List.foldl_cons, h2, mem_insS, List.mem_cons]
    tauto

theorem srt_eq (l : List (List Bool)) : srt l = Spec.sortedVectors l.toFinset := by
  obtain ⟨h1, h2⟩ := foldl_insS l [] List.Pairwise.nil
  have hfs : (srt l).toFinset = l.toFinset := by
    ext b; simp [srt, h2]
  rw [Spec.sortedVectors, ← hfs]
  exact ((List.toFinset_sort (r := (· ≤ ·)) h1.nodup).2 (h1.imp le_of_lt)).symm

theorem sum_toFinset_le (l : List (List Bool)) (f : List Bool → ℕ) :
    l.toFinset.sum f ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem ha]; exact ih.trans (Nat.le_add_left _ _)
    · rw [Finset.sum_insert ha]; exact Nat.add_le_add_left ih _

theorem length_encList_sortedVectors_le (l : List (List Bool)) :
    (encList encBits (Spec.sortedVectors l.toFinset)).length ≤ (encList encBits l).length := by
  change (Spec.encVectorSet _).length ≤ _
  rw [Spec.length_encVectorSet, length_encList]
  simp only [encBits_apply]
  exact sum_toFinset_le l _

theorem insS_polyTime :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool => insS p.2 p.1)
      (encPair (encList encBits) encBits) (encList encBits) := by
  unfold insS
  fun_prop

theorem srt_polyTime : ComputableInPolyTime srt (encList encBits) (encList encBits) := by
  unfold srt
  refine ComputableInPolyTime.foldl' (encA := encBits) (list := id) (init := fun _ => [])
    (step := fun acc a => insS a acc) ComputableInPolyTime.id' (ComputableInPolyTime.const _)
    insS_polyTime (B := fun l => (encList encBits l).length) PolyBounded.self ?_
  intro l i _
  have := srt_eq (l.take i)
  unfold srt at this
  simp only [id_eq]
  rw [this]
  exact (length_encList_sortedVectors_le _).trans (length_encList_take_le encBits l i)

/-- Turning a list of vectors into a set is polynomial-time. -/
theorem toFinset_polyTime :
    ComputableInPolyTime (fun l : List (List Bool) => l.toFinset) (encList encBits)
      Spec.encVectorSet :=
  ComputableInPolyTime.transfer srt_polyTime fun l => by
    rw [srt_eq]; rfl

@[fun_prop]
theorem toFinset_polyTime' {α : Type} {enc : α ↪ List Bool} {f : α → List (List Bool)}
    (hf : ComputableInPolyTime f enc (encList encBits)) :
    ComputableInPolyTime (fun a => (f a).toFinset) enc Spec.encVectorSet :=
  toFinset_polyTime.comp hf

end Proof
