import Problem
import CslibFrontier.Computability.Complexity.Reduction

/-!
# Theorem 1.1: Another MCS, restricted to |Z| = O(n), is NP-complete

The instances of `Problem` are encoded as bit strings with the library's encodings:

* a symbol `a : ℕ` by its binary digits, least significant first (`Turing.MultiTapeTM.encNat`);
* a string `w : List ℕ` by the concatenation of its framed symbols
  (`Turing.MultiTapeTM.encList encNat`);
* a finite set of strings by the list of its elements sorted in increasing lexicographic order
  (`Finset.sort` with Mathlib's `List.instLinearOrder`), encoded by `encList` of the string
  encoding;
* an instance `⟨S, Z⟩` by the pair `(S, Z)`, encoded by `Turing.MultiTapeTM.encPair`
  (framed encoding of `S` followed by the encoding of `Z`).

`MainStatement` is NP-completeness, in the sense of `Cslib.Complexity.NPComplete`, of the set of
yes-instances `Problem.IsYes` with respect to this encoding.
-/

namespace Spec

open Turing.MultiTapeTM

/-- The elements of a finite set of strings, in increasing lexicographic order. -/
def sortedList (s : Finset Problem.Str) : List Problem.Str := s.sort (· ≤ ·)

/-- `sortedList` is injective: the set is recovered as the set of elements of the list. -/
theorem sortedList_injective : Function.Injective sortedList := by
  intro s t h
  have hs : (sortedList s).toFinset = s := Finset.sort_toFinset _ _
  have ht : (sortedList t).toFinset = t := Finset.sort_toFinset _ _
  rw [← hs, ← ht, h]

/-- Encoding of a string: the concatenation of its framed symbols, each in binary. -/
def encStr : Problem.Str ↪ List Bool := encList encNat

/-- Encoding of a finite set of strings: its elements in increasing lexicographic order,
each framed. -/
def encSet : Finset Problem.Str ↪ List Bool :=
  ⟨fun s => encList encStr (sortedList s),
    fun _ _ h => sortedList_injective ((encList encStr).injective h)⟩

/-- The instance `⟨S, Z⟩` as the pair `(S, Z)`. -/
def toPair : Problem.Instance ↪ Finset Problem.Str × Finset Problem.Str :=
  ⟨fun i => (i.S, i.Z), fun i j h => by
    cases i; cases j; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl⟩

/-- Encoding of an instance: the framed encoding of `S` followed by the encoding of `Z`. -/
def enc : Problem.Instance ↪ List Bool :=
  toPair.trans (encPair encSet encSet)

theorem length_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun a => 2 * (e a).length + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [length_frame, ih]

theorem length_encStr (w : Problem.Str) :
    (encStr w).length = (w.map fun a => 2 * Nat.size a + 1).sum := by
  simp [encStr, length_encList, Nat.size_eq_bits_len]

theorem sum_sortedList (s : Finset Problem.Str) (f : Problem.Str → ℕ) :
    ((sortedList s).map f).sum = s.sum f := by
  rw [Finset.sum_eq_multiset_sum, ← Finset.sort_eq s (· ≤ ·), Multiset.map_coe,
    Multiset.sum_coe]
  rfl

theorem length_encSet (s : Finset Problem.Str) :
    (encSet s).length = s.sum fun w => 2 * (encStr w).length + 1 := by
  change (encList encStr (sortedList s)).length = _
  rw [length_encList, sum_sortedList]

theorem length_enc (i : Problem.Instance) :
    (enc i).length = 2 * (encSet i.S).length + 1 + (encSet i.Z).length := by
  change (encPair encSet encSet (i.S, i.Z)).length = _
  simp [length_frame]

theorem encStr_le (w : Problem.Str) : 2 * (encStr w).length + 1 ≤ 4 * Problem.strSize w := by
  rw [length_encStr, Problem.strSize]
  have : (w.map fun a => 2 * Nat.size a + 1).sum ≤ 2 * (w.map fun a => 1 + Nat.size a).sum := by
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum fun a _ => by omega
  omega

theorem strSize_le (w : Problem.Str) : Problem.strSize w ≤ 2 * (encStr w).length + 1 := by
  rw [length_encStr, Problem.strSize]
  have : (w.map fun a => 1 + Nat.size a).sum ≤ (w.map fun a => 2 * Nat.size a + 1).sum :=
    List.sum_le_sum fun a _ => by omega
  omega

theorem encSet_le (s : Finset Problem.Str) :
    (encSet s).length ≤ 4 * s.sum Problem.strSize := by
  rw [length_encSet, Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ => encStr_le w

theorem sum_strSize_le (s : Finset Problem.Str) :
    s.sum Problem.strSize ≤ (encSet s).length := by
  rw [length_encSet]
  exact Finset.sum_le_sum fun w _ => strSize_le w

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨8, 1, fun i => ?_⟩
  have h1 := encSet_le i.S
  have h2 := encSet_le i.Z
  rw [length_enc, pow_one, Problem.size]
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  have h1 := sum_strSize_le i.S
  have h2 := sum_strSize_le i.Z
  rw [length_enc, pow_one, Problem.size]
  omega

end Spec

/-- **Theorem 1.1.** Another MCS, with instances restricted to `|Z| ≤ c · n`, is NP-complete with
respect to the encoding `Spec.enc`. -/
def MainStatement : Prop := Cslib.Complexity.NPComplete Spec.enc {i | Problem.IsYes i}
