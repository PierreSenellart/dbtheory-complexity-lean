import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat

namespace Spec

open Turing.MultiTapeTM

/-- Encoding of an instance as the framed pair of its two fields: the number of nodes in unary
(`encUnary`), then the edge list as the concatenation of its framed edges (`encList`), each edge
`(u, v)` being the framed pair of the little-endian binary encodings (`encNat`) of `u` and `v`. -/
enc_structure enc : Problem.Instance where
  numNodes : encUnary,
  edges : (encList (encPair encNat encNat))

/-- Length of the encoding of an edge list: each edge `(u, v)` takes
`4 * Nat.size u + 2 * Nat.size v + 3` bits. -/
theorem length_encList_edges (l : List (ℕ × ℕ)) :
    (encList (encPair encNat encNat) l).length =
      (l.map fun e => 4 * Nat.size e.1 + 2 * Nat.size e.2 + 3).sum := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [encList_cons, List.length_append, length_frame, encPair_apply, encNat_apply,
      Nat.size_eq_bits_len, ih, List.map_cons, List.sum_cons]
    ring

/-- Exact length of the encoding of an instance. -/
theorem length_enc (i : Problem.Instance) :
    (enc i).length = 2 * i.numNodes + 1 +
      (i.edges.map fun e => 4 * Nat.size e.1 + 2 * Nat.size e.2 + 3).sum := by
  simp only [enc_apply, encPair_apply, List.length_append, length_frame, encUnary_apply,
    List.length_replicate, length_encList_edges]

/-- The encoding is at most linear in `Problem.size`. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨4, 1, fun i => ?_⟩
  have h : ∀ l : List (ℕ × ℕ), (l.map fun e => 4 * Nat.size e.1 + 2 * Nat.size e.2 + 3).sum ≤
      4 * (l.map fun e => 1 + Nat.size e.1 + Nat.size e.2).sum := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih => simp only [List.map_cons, List.sum_cons]; omega
  have := h i.edges
  rw [length_enc, Problem.size, pow_one]
  omega

/-- `Problem.size` is at most linear in the length of the encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  have h : ∀ l : List (ℕ × ℕ), (l.map fun e => 1 + Nat.size e.1 + Nat.size e.2).sum ≤
      (l.map fun e => 4 * Nat.size e.1 + 2 * Nat.size e.2 + 3).sum := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih => simp only [List.map_cons, List.sum_cons]; omega
  have := h i.edges
  rw [length_enc, Problem.size, pow_one]
  omega

end Spec

/-- Proposition 11 of the paper: 2-Orientability is NP-hard, i.e. every problem in NP, with any
encoding of its instances, reduces in polynomial time to the set of yes-instances of
2-Orientability under the encoding `Spec.enc`. -/
def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}
