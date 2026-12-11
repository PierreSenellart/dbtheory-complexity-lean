import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Statement of Theorem 7.1: `k-Counterfactual Explanation({0,1}, D_H)` is NP-complete

Theorem 7.1 of Barceló, Kozachinskiy, Romero, Subercaseaux and Verschae, "Explaining
k-Nearest Neighbors: Abductive and Counterfactual Explanations" (PODS 2025): for every fixed
odd integer `k ≥ 1`, `k-Counterfactual Explanation({0,1}, D_H)` is NP-complete.

Instances (`Problem.Instance`) are encoded as bit strings by `Spec.enc`:

* a set of vectors `S ⊆ {0,1}^*` is listed in increasing lexicographic order (`false < true`,
  a proper prefix before its extensions), each vector written as its bits and framed
  (`encList encBits`); this is `Spec.encVectorSet`;
* the instance is the right-nested framed tuple
  `(S⁺, S⁻, x̄, ellNum, ellDen)`, with `x̄` written as its bits (`encBits`) and the two
  natural numbers in binary, least significant bit first (`encNat`).

The encoded length and `Problem.size` are linearly related (`Spec.enc_length_le`,
`Spec.size_le_enc`).
-/

namespace Spec

open Turing.MultiTapeTM

/-- The vectors of a finite set of bit vectors, in increasing lexicographic order. -/
def sortedVectors (s : Finset (List Bool)) : List (List Bool) :=
  s.sort (· ≤ ·)

theorem sortedVectors_injective : Function.Injective sortedVectors := by
  intro s t h
  rw [← Finset.sort_toFinset s (· ≤ ·), ← Finset.sort_toFinset t (· ≤ ·)]
  exact congrArg List.toFinset h

/-- A finite set of bit vectors, encoded as the list of its elements in increasing
lexicographic order, each element written as its bits and framed. -/
def encVectorSet : Finset (List Bool) ↪ List Bool :=
  ⟨fun s => encList encBits (sortedVectors s),
    fun _ _ h => sortedVectors_injective ((encList encBits).injective h)⟩

theorem length_encVectorSet (s : Finset (List Bool)) :
    (encVectorSet s).length = s.sum fun v => 2 * v.length + 1 := by
  change (encList encBits (sortedVectors s)).length = _
  rw [length_encList, sortedVectors]
  simp only [encBits_apply]
  rw [← Finset.sum_map_toList s, ← (Finset.sort_perm_toList s (· ≤ ·)).map _ |>.sum_eq]

/-- Instances of `k-Counterfactual Explanation({0,1}, D_H)`, encoded as the right-nested framed
tuple of their fields `(S⁺, S⁻, x̄, ellNum, ellDen)`: the two sets of vectors by
`encVectorSet`, the vector `x̄` by its bits, and the two natural numbers in binary. -/
enc_structure enc : Problem.Instance where
  Splus : encVectorSet,
  Sminus : encVectorSet,
  x : encBits,
  ellNum : encNat,
  ellDen : encNat

theorem length_enc (i : Problem.Instance) :
    (enc i).length =
      2 * (i.Splus.sum fun v => 2 * v.length + 1) + 1
        + (2 * (i.Sminus.sum fun v => 2 * v.length + 1) + 1)
        + (2 * i.x.length + 1) + (2 * Nat.size i.ellNum + 1) + Nat.size i.ellDen := by
  rw [enc_apply]
  simp only [encFields, encPair_apply, List.length_append, length_frame, length_encVectorSet,
    encBits_apply, encNat_apply, Nat.size_eq_bits_len]
  ring

/-- The encoded length is at most linear in `Problem.size`. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨4, 1, fun i => ?_⟩
  have hp : (i.Splus.sum fun v => 2 * v.length + 1) ≤ 2 * i.Splus.sum fun v => v.length + 1 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun v _ => by omega
  have hm : (i.Sminus.sum fun v => 2 * v.length + 1) ≤ 2 * i.Sminus.sum fun v => v.length + 1 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun v _ => by omega
  rw [length_enc, pow_one, Problem.size]
  omega

/-- `Problem.size` is at most linear in the encoded length. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  have hp : (i.Splus.sum fun v => v.length + 1) ≤ i.Splus.sum fun v => 2 * v.length + 1 :=
    Finset.sum_le_sum fun v _ => by omega
  have hm : (i.Sminus.sum fun v => v.length + 1) ≤ i.Sminus.sum fun v => 2 * v.length + 1 :=
    Finset.sum_le_sum fun v _ => by omega
  rw [length_enc, pow_one, one_mul, Problem.size]
  omega

end Spec

/-- **Theorem 7.1.** For every fixed odd integer `k ≥ 1`, the problem
`k-Counterfactual Explanation({0,1}, D_H)` is NP-complete, with instances encoded by
`Spec.enc`. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.NPComplete Spec.enc {i | Problem.IsYes q i}
