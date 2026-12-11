import Spec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Tactic.PolyTime

/-!
# Sorting bit strings in polynomial time

A selection sort by rank, certified polynomial-time, which agrees with `Finset.sort` on the
codes of a finite set.
-/

open Turing.MultiTapeTM

namespace ProofSort

/-- Lexicographic comparison of computed bit strings. -/
@[fun_prop]
theorem lex_le' {γ : Type} {enc : γ ↪ List Bool} {f g : γ → List Bool}
    (hf : ComputableInPolyTime f enc encBits) (hg : ComputableInPolyTime g enc encBits) :
    ComputableInPolyTime (fun x => decide (f x ≤ g x)) enc encBool :=
  ComputableInPolyTime.bits_lex_le.comp (hf.prod hg)

/-- The rank of `x` in `L`: the number of entries of `L` strictly below `x`. -/
def rk (L : List (List Bool)) (x : List Bool) : ℕ := L.countP (fun y => !decide (x ≤ y))

/-- Selection sort by rank (correct on duplicate-free lists). -/
def selSort (L : List (List Bool)) : List (List Bool) :=
  (List.range L.length).flatMap (fun i => L.filter (fun x => decide (rk L x = i)))

/-- Erase duplicates, then sort. -/
def sortCodes (L : List (List Bool)) : List (List Bool) :=
  selSort (L.eraseDupsBy (fun a b => decide (a = b)))

theorem rk_poly : ComputableInPolyTime (fun p : List (List Bool) × List Bool => rk p.1 p.2)
    (encPair (encList encBits) encBits) encUnary := by
  unfold rk
  exact ComputableInPolyTime.countPWithInput
    (test := fun (p : List (List Bool) × List Bool) (y : List Bool) => !decide (p.2 ≤ y))
    (encA := encBits) (by fun_prop) (by fun_prop)

attribute [local fun_prop] rk_poly

theorem selSort_poly : ComputableInPolyTime selSort (encList encBits) (encList encBits) := by
  unfold selSort; fun_prop

attribute [local fun_prop] selSort_poly

theorem sortCodes_poly : ComputableInPolyTime sortCodes (encList encBits) (encList encBits) := by
  unfold sortCodes; fun_prop

theorem rk_eq (L : List (List Bool)) (x : List Bool) :
    rk L x = L.countP (fun y => decide (y < x)) := by
  unfold rk
  congr 1
  funext y
  by_cases h : y < x
  · simp [h, not_le.mpr h]
  · simp [h, not_lt.mp h]

theorem rk_le_of_le (L : List (List Bool)) {x y : List Bool} (h : x ≤ y) : rk L x ≤ rk L y := by
  rw [rk_eq, rk_eq]
  apply List.countP_mono_left
  intro z _ hz
  simp only [decide_eq_true_eq] at hz ⊢
  exact lt_of_lt_of_le hz h

theorem countP_lt_countP {α : Type} {p q : α → Bool} (hpq : ∀ z, p z = true → q z = true)
    {a : α} (hpa : p a = false) (hqa : q a = true) :
    ∀ {L : List α}, a ∈ L → L.countP p < L.countP q
  | [], h => absurd h List.not_mem_nil
  | b :: L, h => by
    rw [List.countP_cons, List.countP_cons]
    have hmono : L.countP p ≤ L.countP q := List.countP_mono_left (fun z _ hz => hpq z hz)
    rcases List.mem_cons.1 h with rfl | h
    · simp [hpa, hqa]; omega
    · have := countP_lt_countP hpq hpa hqa h
      by_cases hb : p b = true
      · simp [hb, hpq b hb]; omega
      · simp only [Bool.not_eq_true] at hb
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        split <;> omega

theorem rk_lt_of_lt (L : List (List Bool)) {x y : List Bool} (hx : x ∈ L) (h : x < y) :
    rk L x < rk L y := by
  rw [rk_eq, rk_eq]
  refine countP_lt_countP (fun z hz => ?_) (by simp) (by simpa using h) hx
  simp only [decide_eq_true_eq] at hz ⊢
  exact lt_trans hz h

theorem rk_lt_length (L : List (List Bool)) {x : List Bool} (hx : x ∈ L) : rk L x < L.length := by
  rw [rk_eq]
  have := countP_lt_countP (p := fun y => decide (y < x)) (q := fun _ => true)
    (fun _ _ => rfl) (by simp) rfl hx
  simpa using this

theorem mem_selSort (L : List (List Bool)) (x : List Bool) : x ∈ selSort L ↔ x ∈ L := by
  unfold selSort
  simp only [List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨_, _, h, _⟩; exact h
  · intro h; exact ⟨_, rk_lt_length L h, h, rfl⟩

theorem pairwise_selSort (L : List (List Bool)) (hL : L.Nodup) : (selSort L).Pairwise (· < ·) := by
  unfold selSort
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · refine ((List.nodup_iff_pairwise_ne (l := L)).1 hL).filter _ |>.imp_of_mem ?_
    intro a b ha hb hab
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exfalso
    rcases lt_trichotomy a b with h | h | h
    · have := rk_lt_of_lt L ha.1 h; omega
    · exact hab h
    · have := rk_lt_of_lt L hb.1 h; omega
  · refine (List.pairwise_lt_range).imp ?_
    intro i j hij a ha b hb
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    by_contra hab
    have := rk_le_of_le L (not_lt.1 hab)
    omega

/-- On a finite set given by a list, sorting the codes agrees with `Finset.sort`. -/
theorem sortCodes_eq (L : List (List Bool)) :
    sortCodes L = L.toFinset.sort (· ≤ ·) := by
  set D := L.eraseDupsBy (fun a b => decide (a = b))
  have hD : D.Nodup := List.nodup_eraseDupsBy_eq L
  have hP := pairwise_selSort D hD
  have hnd : (selSort D).Nodup := hP.imp ne_of_lt
  have hset : (selSort D).toFinset = L.toFinset := by
    ext x
    simp [mem_selSort, D, List.mem_eraseDupsBy_eq]
  unfold sortCodes
  rw [← hset]
  exact ((List.toFinset_sort (· ≤ ·) hnd).2 (hP.imp le_of_lt)).symm

end ProofSort
