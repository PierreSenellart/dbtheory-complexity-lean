import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair

/-!
# The encoding of D-3GMOP instances as bit strings

An instance `(n₁, n₂, edges, den, qNum, qDen)` is encoded as the tuple of its fields, with the
library's framed tuple encoding (`enc_structure`):

* `n₁` and `n₂` in unary (`encUnary`), one bit per node;
* `edges` as a list (`encList`) of framed entries, each entry `(i, j, a)` being the triple of the
  little-endian binary numbers `i`, `j`, `a` (`encNat`), framed as pairs (`encPair`);
* `den`, `qNum` and `qDen` in little-endian binary (`encNat`).
-/

namespace Spec

open Turing.MultiTapeTM

/-- The encoding of one edge entry `(i, j, a)`: the three numbers in binary, as a framed
triple. -/
abbrev encEdge : ℕ × ℕ × ℕ ↪ List Bool := encPair encNat (encPair encNat encNat)

/-- The encoding of an instance as the framed tuple of its fields: the numbers of nodes `n₁`
and `n₂` in unary, the list of edge entries (each by `encEdge`), and the common denominator
`den` and the threshold `qNum / qDen` in binary. -/
enc_structure encInstance : Problem.Instance where
  n₁ : encUnary, n₂ : encUnary, edges : (encList encEdge), den : encNat, qNum : encNat,
  qDen : encNat

/-- The encoding of D-3GMOP instances as bit strings (`encInstance`). -/
def enc : Problem.Instance ↪ List Bool := encInstance

/-- The length of the word of an edge list: each entry `(i, j, a)` takes
`2 * (2 * |i| + 1 + (2 * |j| + 1 + |a|)) + 1` bits, where `|n|` is `Nat.size n`. -/
theorem length_encList_encEdge (l : List (ℕ × ℕ × ℕ)) :
    (encList encEdge l).length =
      (l.map fun t => 2 * (2 * t.1.size + 1 + (2 * t.2.1.size + 1 + t.2.2.size)) + 1).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [encList_cons, List.length_append, length_frame, ih, List.map_cons, List.sum_cons,
      encPair_apply, encNat_apply, Nat.size_eq_bits_len]

/-- The length of the word of an instance, field by field. -/
theorem length_enc (I : Problem.Instance) :
    (enc I).length = 2 * I.n₁ + 1 + (2 * I.n₂ + 1 + (2 * (encList encEdge I.edges).length + 1 +
      (2 * I.den.size + 1 + (2 * I.qNum.size + 1 + I.qDen.size)))) := by
  simp only [enc, encInstance_apply, encInstanceFields, encPair_apply, List.length_append,
    length_frame, encUnary_apply, List.length_replicate, encNat_apply, Nat.size_eq_bits_len]

/-- `Nat.size n` is at most `bitLength n`. -/
theorem size_le_bitLength (n : ℕ) : n.size ≤ Problem.bitLength n := le_max_right _ _
/-- `bitLength n` is at most `Nat.size n + 1`. -/
theorem bitLength_le_size (n : ℕ) : Problem.bitLength n ≤ n.size + 1 := by
  unfold Problem.bitLength; omega
/-- `bitLength n` is positive. -/
theorem one_le_bitLength (n : ℕ) : 1 ≤ Problem.bitLength n := le_max_left _ _

/-- Sums over a list of edge entries are monotone in the summand. -/
theorem sum_le_sum {l : List (ℕ × ℕ × ℕ)} {f g : ℕ × ℕ × ℕ → ℕ} (h : ∀ t, f t ≤ g t) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (h t) ih

/-- The encoding is at most linearly longer than `Problem.size`. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨24, 1, fun I => ?_⟩
  rw [length_enc, length_encList_encEdge, pow_one]
  have hE := sum_le_sum (l := I.edges)
    (f := fun t => 2 * (2 * t.1.size + 1 + (2 * t.2.1.size + 1 + t.2.2.size)) + 1)
    (g := fun t => 9 * (Problem.bitLength t.1 + Problem.bitLength t.2.1 +
      Problem.bitLength t.2.2)) fun t => by
    have := size_le_bitLength t.1; have := size_le_bitLength t.2.1
    have := size_le_bitLength t.2.2; have := one_le_bitLength t.1
    have := one_le_bitLength t.2.1; have := one_le_bitLength t.2.2
    omega
  have hm : (I.edges.map fun t => 9 * (Problem.bitLength t.1 + Problem.bitLength t.2.1 +
      Problem.bitLength t.2.2)).sum = 9 * (I.edges.map fun t => Problem.bitLength t.1 +
      Problem.bitLength t.2.1 + Problem.bitLength t.2.2).sum := by
    rw [List.sum_map_mul_left]
  have := size_le_bitLength I.den; have := size_le_bitLength I.qNum
  have := size_le_bitLength I.qDen
  unfold Problem.size
  omega

/-- `Problem.size` is at most one more than the length of the encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun I => ?_⟩
  rw [length_enc, length_encList_encEdge, pow_one, one_mul]
  have hE := sum_le_sum (l := I.edges)
    (f := fun t => Problem.bitLength t.1 + Problem.bitLength t.2.1 + Problem.bitLength t.2.2)
    (g := fun t => 2 * (2 * t.1.size + 1 + (2 * t.2.1.size + 1 + t.2.2.size)) + 1) fun t => by
    have := bitLength_le_size t.1; have := bitLength_le_size t.2.1
    have := bitLength_le_size t.2.2
    omega
  have := bitLength_le_size I.den; have := bitLength_le_size I.qNum
  have := bitLength_le_size I.qDen
  unfold Problem.size
  omega

end Spec

/-- Theorem 3.13 of the paper: the decision problem D-3GMOP is NP-hard. -/
def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}
