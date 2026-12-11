import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Binary encoding of FNN instances and the statement of Theorem 6.2

`Spec.enc` encodes a `Problem.Instance` as a bit string, built from the library's standard
encodings: natural numbers in binary (`encNat`), integers in binary sign-magnitude form
(`encIntBin`), framed tuples of the fields of a structure (`enc_structure`, via `encPair`), and
lists as the concatenation of their framed elements (`encList`).

* A weight `⟨num, den⟩` is the tuple `(num, den)` with `num` in `encIntBin`, `den` in `encNat`.
* An edge `⟨src, tgt, weight⟩` is the tuple `(src, (tgt, weight))`, with `src`, `tgt` in `encNat`.
* An instance `⟨bias, edges⟩` is the tuple `(bias, edges)` of two lists.

The encoded length is linear in `Problem.size` and vice versa (`Spec.enc_length_le`,
`Spec.size_le_enc`).
-/

namespace Spec

open Turing.MultiTapeTM

/-- Binary encoding of a weight as the tuple `(num, den)`: the numerator in sign-magnitude
binary, the denominator in binary. -/
enc_structure encWeight : Problem.Weight where num : encIntBin, den : encNat

/-- Binary encoding of an edge as the tuple `(src, (tgt, weight))`. -/
enc_structure encEdge : Problem.Edge where src : encNat, tgt : encNat, weight : encWeight

/-- Binary encoding of an instance as the tuple `(bias, edges)` of its list of biases and its
list of edges. -/
enc_structure encInstance : Problem.Instance where
  bias : (encList encWeight), edges : (encList encEdge)

/-- The encoding of instances as bit strings. -/
def enc : Problem.Instance ↪ List Bool := encInstance

/-! ### Encoded lengths -/

theorem length_encWeight (w : Problem.Weight) :
    (encWeight w).length = 2 * (w.num.natAbs.size + 1) + 1 + w.den.size := by
  simp [encWeight_apply, Nat.size_eq_bits_len]
  omega

theorem length_encEdge (e : Problem.Edge) :
    (encEdge e).length =
      2 * e.src.size + 1 + (2 * e.tgt.size + 1 + (encWeight e.weight).length) := by
  simp [encEdge_apply, Nat.size_eq_bits_len]

theorem length_enc (N : Problem.Instance) :
    (enc N).length =
      2 * (encList encWeight N.bias).length + 1 + (encList encEdge N.edges).length := by
  simp [enc, encInstance_apply]

theorem two_mul_length_encWeight_add_one_le (w : Problem.Weight) :
    2 * (encWeight w).length + 1 ≤ 7 * w.bits := by
  rw [length_encWeight]
  simp only [Problem.Weight.bits, Problem.intBits, Problem.bitLen]
  omega

theorem bits_add_one_le_two_mul_length_encWeight (w : Problem.Weight) :
    w.bits + 1 ≤ 2 * (encWeight w).length + 1 := by
  rw [length_encWeight]
  simp only [Problem.Weight.bits, Problem.intBits, Problem.bitLen]
  omega

theorem two_mul_length_encEdge_add_one_le (e : Problem.Edge) :
    2 * (encEdge e).length + 1 ≤ 11 * e.bits := by
  have := two_mul_length_encWeight_add_one_le e.weight
  rw [length_encEdge]
  simp only [Problem.Edge.bits, Problem.bitLen]
  omega

theorem bits_le_two_mul_length_encEdge (e : Problem.Edge) :
    e.bits ≤ 2 * (encEdge e).length + 1 := by
  have := bits_add_one_le_two_mul_length_encWeight e.weight
  rw [length_encEdge]
  simp only [Problem.Edge.bits, Problem.bitLen]
  omega

private theorem sum_map_le_mul {α : Type*} (l : List α) (f g : α → ℕ) (k : ℕ)
    (h : ∀ a, f a ≤ k * g a) : (l.map f).sum ≤ k * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    have := h a
    omega

private theorem length_add_sum_map_le {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ a, f a + 1 ≤ g a) : l.length + (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := h a
    omega

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨15, 1, fun N => ?_⟩
  have hb : (encList encWeight N.bias).length ≤ 7 * (N.bias.map Problem.Weight.bits).sum := by
    rw [length_encList]
    exact sum_map_le_mul _ _ _ _ two_mul_length_encWeight_add_one_le
  have he : (encList encEdge N.edges).length ≤ 11 * (N.edges.map Problem.Edge.bits).sum := by
    rw [length_encList]
    exact sum_map_le_mul _ _ _ _ two_mul_length_encEdge_add_one_le
  rw [length_enc, pow_one]
  simp only [Problem.size]
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun N => ?_⟩
  have hb : N.bias.length + (N.bias.map Problem.Weight.bits).sum ≤
      (encList encWeight N.bias).length := by
    rw [length_encList]
    exact length_add_sum_map_le _ _ _ bits_add_one_le_two_mul_length_encWeight
  have he : (N.edges.map Problem.Edge.bits).sum ≤ (encList encEdge N.edges).length := by
    rw [length_encList]
    simpa using sum_map_le_mul N.edges Problem.Edge.bits (fun e => 2 * (encEdge e).length + 1) 1
      (fun e => by simpa using bits_le_two_mul_length_encEdge e)
  rw [length_enc, pow_one]
  simp only [Problem.size, Problem.Instance.numNodes]
  omega

end Spec

/-- Theorem 6.2: deciding whether an FNN in `K(1, 1)` computes a non-zero function is NP-hard. -/
def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}
