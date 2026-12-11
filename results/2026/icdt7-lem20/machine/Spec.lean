import Problem
import CslibFrontier.Computability.Complexity.Classes.SharpP
import CslibFrontier.Computability.Complexity.Classes.Oracle
import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
import CslibFrontier.Computability.Complexity.Reduction.ManyOne
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Statement of Lemma 20: Shapley values in the knapsack game are `FP^#P`-hard

An instance of `Problem` (item weights `b₁, …, b_ℓ`, capacity `d`, player `p`) is encoded as a
bit string by the library's standard encoders: the weights as a list of binary natural numbers
(`Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat`), paired with the pair `(d, p)` of binary
natural numbers (`Turing.MultiTapeTM.encPair`). See `Spec.NOTES.md`.

`MainStatement` says that `Problem.count` is hard for `#P` under polynomial-time Turing
reductions: every function in `#P`, for any encoding of its instances, is computable in polynomial
time with an oracle answering the bits of `Problem.count` on `Spec.enc`-encoded instances.
-/

namespace Spec

open Turing.MultiTapeTM

/-- The components `(weights, (capacity, player))` of an instance. -/
def toTriple (I : Problem.Instance) : List ℕ × ℕ × ℕ := (I.weights, I.capacity, I.player)

theorem toTriple_injective : Function.Injective toTriple := by
  rintro ⟨w, c, p⟩ ⟨w', c', p'⟩ h
  simp only [toTriple, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- The bit-string encoding of instances: the weights as a framed list of little-endian binary
numbers, followed (as the second component of `encPair`) by the framed binary capacity and then
the binary player index. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun I => encPair (encList encNat) (encPair encNat encNat) (toTriple I),
    fun _ _ h => toTriple_injective
      ((encPair (encList encNat) (encPair encNat encNat)).injective h)⟩

theorem length_encNat (n : ℕ) : (encNat n).length = Nat.size n := by
  rw [encNat_apply, Nat.size_eq_bits_len]

/-- The exact length of the encoding. -/
theorem length_enc (I : Problem.Instance) :
    (enc I).length = 2 * (I.weights.map fun w => 2 * Nat.size w + 1).sum + 1
      + (2 * Nat.size I.capacity + 1 + Nat.size I.player) := by
  change (encPair (encList encNat) (encPair encNat encNat) (toTriple I)).length = _
  rw [length_encPair, length_encList, length_encPair]
  simp only [toTriple, length_encNat]

theorem size_le_bitLength (n : ℕ) : Nat.size n ≤ Problem.bitLength n := le_max_right _ _

theorem bitLength_le_size (n : ℕ) : Problem.bitLength n ≤ Nat.size n + 1 := by
  unfold Problem.bitLength; omega

theorem sum_le_four_mul (l : List ℕ) :
    (l.map fun w => 2 * Nat.size w + 1).sum ≤ 2 * (l.map Problem.bitLength).sum + l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := size_le_bitLength a
    omega

theorem sum_bitLength_le (l : List ℕ) :
    (l.map Problem.bitLength).sum + l.length ≤ (l.map fun w => 2 * Nat.size w + 1).sum + l.length
      := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := bitLength_le_size a
    omega

theorem length_le_sum (l : List ℕ) : l.length ≤ (l.map fun w => 2 * Nat.size w + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- The encoding is at most linear in `Problem.size`. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨4, 1, fun I => ?_⟩
  rw [length_enc, pow_one]
  unfold Problem.size
  have h1 := sum_le_four_mul I.weights
  have h2 := size_le_bitLength I.capacity
  have h3 := size_le_bitLength I.player
  omega

/-- `Problem.size` is at most linear in the length of the encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨3, 1, fun I => ?_⟩
  rw [length_enc, pow_one]
  unfold Problem.size
  have h1 := sum_bitLength_le I.weights
  have h2 := length_le_sum I.weights
  have h3 := bitLength_le_size I.capacity
  have h4 := bitLength_le_size I.player
  omega

end Spec

/-- **Lemma 20.** Computing (the natural number `Problem.count` determining) the Shapley value of
a player of the knapsack game is `FP^#P`-hard: every `#P` function is computable in polynomial
time with an oracle for the bits of `Problem.count`, instances being encoded by `Spec.enc`. -/
def MainStatement : Prop := Cslib.Complexity.HardUnder (fun enc f g => Cslib.Complexity.ComputableInPolyTimeWithOracle (Cslib.Complexity.bitGraph Spec.enc g) f enc Turing.MultiTapeTM.encNat) @Cslib.Complexity.SharpP Problem.count
