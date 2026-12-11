import Problem
import CslibFrontier.Computability.Complexity.Classes.SharpP.Metric
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Foundations.Data.Nat.BinarySize

/-!
# Encoding of `PREC⟨rSum⟩` instances as bit strings

An instance of `Problem.Instance` is the list of the columns `(M[1][j], M[2][j])` of a
two-row rational matrix. It is encoded with the library's encodings: the list is
encoded by `Turing.MultiTapeTM.encList` (concatenation of the framed encodings of its
elements), each column by `Turing.MultiTapeTM.encPair` (framed first entry followed by the
second entry), and each rational entry by `Turing.MultiTapeTM.encRat` (numerator in signed
binary, `encIntBin`, framed, followed by the denominator in binary, `encNat`).

The encoded length is linear in `Problem.size` and conversely.
-/

namespace Spec

open Turing.MultiTapeTM

/-- The encoding of a column `(a, b)` of the matrix: `encRat a`, framed, followed by
`encRat b`. -/
def encColumn : ℚ × ℚ ↪ List Bool := encPair encRat encRat

/-- The encoding of an instance: the concatenation of the framed encodings of its columns,
in order. -/
def enc : Problem.Instance ↪ List Bool := encList encColumn

/-- The binary length used by `encRat` (`Nat.size`) and the one used by `Problem.bitLength`
differ by at most one. -/
theorem size_le_bitLength (n : ℕ) : n.size ≤ Problem.bitLength n :=
  Nat.size_le_log_two_add_one n

theorem bitLength_le_size_add_one (n : ℕ) : Problem.bitLength n ≤ n.size + 1 := by
  unfold Problem.bitLength
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · rw [Nat.size_eq_log_two_add_one h.ne']
    omega

theorem length_encRat_le_ratSize (q : ℚ) : (encRat q).length ≤ 3 * Problem.ratSize q := by
  rw [length_encRat]
  unfold Problem.ratSize
  have h1 := size_le_bitLength q.num.natAbs
  have h2 := size_le_bitLength q.den
  omega

theorem ratSize_le_length_encRat (q : ℚ) : Problem.ratSize q ≤ (encRat q).length := by
  rw [length_encRat]
  unfold Problem.ratSize
  have h1 := bitLength_le_size_add_one q.num.natAbs
  have h2 := bitLength_le_size_add_one q.den
  omega

theorem length_enc_cons (c : ℚ × ℚ) (l : List (ℚ × ℚ)) :
    (enc (c :: l : List (ℚ × ℚ))).length =
      2 * (2 * (encRat c.1).length + 1 + (encRat c.2).length) + 1 +
        (enc (l : Problem.Instance)).length := by
  have h := length_encPair (enc₁ := encRat) (enc₂ := encRat) c
  rw [show enc (c :: l : List (ℚ × ℚ)) = frame (encColumn c) ++ enc (l : Problem.Instance)
    from rfl, List.length_append, length_frame]
  simp only [encColumn] at h ⊢
  omega

theorem size_cons (c : ℚ × ℚ) (l : List (ℚ × ℚ)) :
    Problem.size (c :: l : List (ℚ × ℚ)) =
      Problem.ratSize c.1 + Problem.ratSize c.2 + 1 + Problem.size (l : Problem.Instance) := by
  simp [Problem.size]

theorem enc_length_le_linear (i : Problem.Instance) :
    (enc i).length ≤ 12 * Problem.size i := by
  change List (ℚ × ℚ) at i
  induction i with
  | nil => exact Nat.zero_le _
  | cons c l ih =>
    rw [length_enc_cons, size_cons]
    have h1 := length_encRat_le_ratSize c.1
    have h2 := length_encRat_le_ratSize c.2
    omega

theorem size_le_enc_length (i : Problem.Instance) :
    Problem.size i ≤ (enc i).length := by
  change List (ℚ × ℚ) at i
  induction i with
  | nil => exact Nat.zero_le _
  | cons c l ih =>
    rw [length_enc_cons, size_cons]
    have h1 := ratSize_le_length_encRat c.1
    have h2 := ratSize_le_length_encRat c.2
    omega

theorem enc_length_le :
    ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d :=
  ⟨12, 1, fun i => by
    have := enc_length_le_linear i
    rw [pow_one]
    omega⟩

theorem size_le_enc :
    ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d :=
  ⟨1, 1, fun i => by
    have := size_le_enc_length i
    rw [pow_one]
    omega⟩

end Spec

/-- Theorem 9 of the paper, for the uniform distribution on `{0,1}^m`: computing the number of
weight vectors `u ∈ {0,1}^m` for which the first row precedes the second in `rSum(M ∘ u)`, with
the matrix entries encoded in binary, is #P-hard under metric (one-query) reductions. -/
def MainStatement : Prop := Cslib.Complexity.SharpPMetricHard Spec.enc Turing.MultiTapeTM.encNat Problem.count
