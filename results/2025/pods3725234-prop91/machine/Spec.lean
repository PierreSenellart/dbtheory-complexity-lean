import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary

/-!
# Statement of Proposition 9.1: `p`-BMCF is NP-complete, for every `p ≥ 0`

An instance `(n, B, ℓ)` of `p`-BMCF is encoded as the framed tuple of its three fields, in the
declaration order of `Problem.Instance`:

* `numCols` (the number `n` of columns) in binary (`encNat`, least significant bit first);
* `rows` (the matrix `B`) as the list of its rows (`encList`), each row being its own bit string
  (`encBits`, `true` standing for `1`), every row framed;
* `ell` (the integer `ℓ`) in binary sign-magnitude form (`encIntBin`).
-/

namespace Spec

open Turing.MultiTapeTM

/-- Instances of `p`-BMCF, as the framed tuple of their fields: the number of columns in binary,
the rows of the matrix as a list of bit strings, and `ℓ` in binary sign-magnitude form. -/
enc_structure encInstance : Problem.Instance where
  numCols : encNat, rows : (encList encBits), ell : encIntBin

/-- The encoding of the instances of `p`-BMCF as bit strings. -/
def enc : Problem.Instance ↪ List Bool := encInstance

/-- The exact length of the encoding of an instance. -/
theorem length_enc (i : Problem.Instance) :
    (enc i).length = 2 * Nat.size i.numCols + 1 +
      (2 * ((i.rows.map fun r => 2 * r.length + 1).sum) + 1) + (Nat.size i.ell.natAbs + 1) := by
  simp only [enc, encInstance_apply, encInstanceFields, length_encPair, length_encList,
    encBits_apply, length_encIntBin, encNat_apply, ← Nat.size_eq_bits_len]
  omega

/-- The encoded rows of a matrix, counted with their framing, have total length
`2 * (number of entries) + (number of rows)`. -/
theorem sum_map_rows (rows : List (List Bool)) :
    (rows.map fun r => 2 * r.length + 1).sum =
      2 * (rows.map List.length).sum + rows.length := by
  induction rows with
  | nil => rfl
  | cons r rows ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

/-- The encoding is at most linearly longer than the size of an instance:
`(enc i).length ≤ 4 * (size i + 1)`. -/
theorem enc_length_le :
    ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨4, 1, fun i => ?_⟩
  rw [length_enc, sum_map_rows]
  simp only [Problem.size, Problem.intBits, pow_one]
  omega

/-- The size of an instance is at most the length of its encoding. -/
theorem size_le_enc :
    ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  rw [length_enc, sum_map_rows]
  simp only [Problem.size, Problem.intBits, pow_one]
  omega

end Spec

/-- Proposition 9.1: for every integer `p ≥ 0`, `p`-BMCF is NP-complete, with the instances
encoded by `Spec.enc`. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.NPComplete Spec.enc {i | Problem.IsYes q i}
