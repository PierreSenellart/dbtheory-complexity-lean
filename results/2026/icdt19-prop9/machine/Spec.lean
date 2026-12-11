import Problem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Complexity.Reduction

/-!
# Statement of Proposition 9: MinNodeMaxFlow is NP-complete

`Spec.enc` encodes an instance of MinNodeMaxFlow (`Problem.Instance`) as a bit string, with the
library's standard encodings: the number of nodes in unary, the edge list as a framed list of
edges, and the source, the sink and the bound `κ` in binary. An edge `(u, v, c)` is encoded as
the framed tuple of `u` and `v` in binary and its capacity as an option (empty for an infinite
capacity, `true` followed by the binary digits for a finite one).

`enc_length_le` and `size_le_enc` show that the length of the encoding and `Problem.size` are
linearly related. `MainStatement` is the claim that the yes-instances form an NP-complete problem
under this encoding.
-/

namespace Spec

open Turing.MultiTapeTM

/-- Encoding of an edge `(u, v, c)`: the framed binary digits of `u`, the framed binary digits
of `v`, then the capacity: the empty word for an infinite capacity (`none`), and `true`
followed by the binary digits of `k` for the finite capacity `some k`. -/
def encEdge : Problem.Edge ↪ List Bool := encPair encNat (encPair encNat (encOption encNat))

/-- Encoding of an instance as the right-nested framed tuple of its fields, in declaration
order: the number of nodes in unary, the list of edges (each framed, encoded by `encEdge`), and
the source, the sink and the bound `κ` in binary (little-endian `Nat.bits`). -/
enc_structure enc : Problem.Instance where
  numNodes : encUnary, edges : (encList encEdge), source : encNat, sink : encNat, κ : encNat

/-- The binary length used by `Problem.bitLength` is at least the number of binary digits. -/
theorem size_le_bitLength (x : ℕ) : Nat.size x ≤ Problem.bitLength x := le_max_right _ _

/-- The binary length used by `Problem.bitLength` exceeds the number of binary digits by at
most one (the digit counted for `0`). -/
theorem bitLength_le_size (x : ℕ) : Problem.bitLength x ≤ Nat.size x + 1 := by
  unfold Problem.bitLength; omega

/-- `Problem.bitLength` is positive. -/
theorem one_le_bitLength (x : ℕ) : 1 ≤ Problem.bitLength x := le_max_left _ _

/-- Exact length of an encoded edge. -/
theorem length_encEdge (e : Problem.Edge) :
    (encEdge e).length = 2 * Nat.size e.1 + 1 + (2 * Nat.size e.2.1 + 1) +
      (match e.2.2 with | none => 0 | some c => 1 + Nat.size c) := by
  obtain ⟨u, v, c⟩ := e
  cases c <;> simp [encEdge, Nat.size_eq_bits_len]; omega

/-- An encoded edge and its size `Problem.edgeSize` are linearly related. -/
theorem encEdge_bounds (e : Problem.Edge) :
    (encEdge e).length ≤ 2 * Problem.edgeSize e ∧
      Problem.edgeSize e ≤ 2 * (encEdge e).length + 1 := by
  obtain ⟨u, v, c⟩ := e
  have hu := size_le_bitLength u; have hu' := bitLength_le_size u
  have hv := size_le_bitLength v; have hv' := bitLength_le_size v
  rw [length_encEdge]
  cases c with
  | none => simp only [Problem.edgeSize, Problem.capSize]; omega
  | some c =>
    have hc := size_le_bitLength c; have hc' := bitLength_le_size c
    have := one_le_bitLength c
    simp only [Problem.edgeSize, Problem.capSize]; omega

/-- An encoded edge list and the total size of its edges are linearly related. -/
theorem encList_edges_bounds (l : List Problem.Edge) :
    (encList encEdge l).length ≤ 5 * (l.map Problem.edgeSize).sum ∧
      (l.map Problem.edgeSize).sum ≤ (encList encEdge l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons e l ih =>
    have he := encEdge_bounds e
    have : 1 ≤ Problem.edgeSize e := by
      have := one_le_bitLength e.1; unfold Problem.edgeSize; omega
    simp only [List.map_cons, List.sum_cons]; omega

/-- Exact length of an encoded instance, in terms of its encoded edge list. -/
theorem length_enc (I : Problem.Instance) :
    (enc I).length = 2 * I.numNodes + 1 + (2 * (encList encEdge I.edges).length + 1) +
      (2 * Nat.size I.source + 1) + (2 * Nat.size I.sink + 1) + Nat.size I.κ := by
  simp [enc_apply, Nat.size_eq_bits_len]; omega

/-- The encoding is at most polynomially (here linearly) longer than `Problem.size`. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨14, 1, fun I => ?_⟩
  have hE := encList_edges_bounds I.edges
  have := size_le_bitLength I.source; have := size_le_bitLength I.sink
  have := size_le_bitLength I.κ
  rw [length_enc, pow_one]; unfold Problem.size; omega

/-- `Problem.size` is at most polynomially (here linearly) larger than the encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun I => ?_⟩
  have hE := encList_edges_bounds I.edges
  have := bitLength_le_size I.source; have := bitLength_le_size I.sink
  have := bitLength_le_size I.κ
  rw [length_enc, pow_one]; unfold Problem.size; omega

end Spec

/-- Proposition 9: MinNodeMaxFlow (decision version: does some maximum flow of the network have
at most `κ` active nodes?) is NP-complete, for instances encoded by `Spec.enc`. -/
def MainStatement : Prop := Cslib.Complexity.NPComplete Spec.enc {i | Problem.IsYes i}
