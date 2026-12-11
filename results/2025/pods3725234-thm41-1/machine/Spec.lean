import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Statement of Theorem 4.1(1): `k`-Minimum Sufficient Reason(ℝ, D_p) is NP-hard

`Spec.enc` encodes an instance `(S⁺, S⁻, x̄, ℓ)` of `Problem.Instance` as a bit string, using the
library's framed encodings: the instance is the nested pair `(pos, (neg, (x, ell)))`, encoded with
`encPair`; a vector is a list of rationals, encoded with `encList encRat`; a set of vectors is a
list of vectors, encoded with `encList (encList encRat)`; and `ℓ` is written in binary with
`encNat`. `Spec.enc_length_le` and `Spec.size_le_enc` show that the encoded length and
`Problem.size` are polynomially (in fact linearly) related.

`MainStatement` states that, for every value `q` of the fixed part (an odd `k ≥ 1` and `p > 0`),
the set of yes-instances of `k`-Minimum Sufficient Reason(ℝ, D_p) is NP-hard under
polynomial-time many-one reductions, with respect to `Spec.enc`.
-/

namespace Spec

open Turing.MultiTapeTM

/-- Encoding of a vector (a list of rational coordinates). -/
def encVec : List ℚ ↪ List Bool := encList encRat

/-- Encoding of a set of vectors, given as a list of vectors. -/
def encVecs : List (List ℚ) ↪ List Bool := encList encVec

/-- Encoding of the tuple `(pos, (neg, (x, ell)))`. -/
def encTuple : List (List ℚ) × (List (List ℚ) × (List ℚ × ℕ)) ↪ List Bool :=
  encPair encVecs (encPair encVecs (encPair encVec encNat))

/-- An instance as the nested tuple `(pos, (neg, (x, ell)))`. -/
def toTuple (i : Problem.Instance) : List (List ℚ) × (List (List ℚ) × (List ℚ × ℕ)) :=
  (i.pos, (i.neg, (i.x, i.ell)))

theorem toTuple_injective : Function.Injective toTuple := by
  rintro ⟨p, n, x, l⟩ ⟨p', n', x', l'⟩ h
  simp only [toTuple, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- The encoding of instances of `k`-Minimum Sufficient Reason(ℝ, D_p) as bit strings:
`encTuple` applied to `(pos, (neg, (x, ell)))`. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun i => encTuple (toTuple i), fun _ _ h => toTuple_injective (encTuple.injective h)⟩

theorem enc_apply (i : Problem.Instance) : enc i = encTuple (toTuple i) := rfl

theorem ratSize_le_length_encRat (q : ℚ) : Problem.ratSize q ≤ (encRat q).length := by
  rw [length_encRat, Problem.ratSize]; omega

theorem length_encRat_le_ratSize (q : ℚ) : (encRat q).length ≤ 3 * Problem.ratSize q := by
  rw [length_encRat, Problem.ratSize]; omega

theorem length_encVec_le (v : List ℚ) : (encVec v).length + 1 ≤ 7 * Problem.vecSize v := by
  unfold encVec Problem.vecSize
  rw [length_encList]
  induction v with
  | nil => simp
  | cons a v ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    have := length_encRat_le_ratSize a
    have : 1 ≤ Problem.ratSize a := by unfold Problem.ratSize; omega
    omega

theorem vecSize_le_length_encVec (v : List ℚ) : Problem.vecSize v ≤ (encVec v).length + 1 := by
  unfold encVec Problem.vecSize
  rw [length_encList]
  induction v with
  | nil => simp
  | cons a v ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    have := ratSize_le_length_encRat a
    omega

theorem length_encVecs_le (l : List (List ℚ)) :
    (encVecs l).length ≤ 14 * (l.map Problem.vecSize).sum := by
  unfold encVecs
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    have := length_encVec_le a
    omega

theorem sum_vecSize_le_length_encVecs (l : List (List ℚ)) :
    (l.map Problem.vecSize).sum ≤ (encVecs l).length := by
  unfold encVecs
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    have := vecSize_le_length_encVec a
    omega

theorem length_enc (i : Problem.Instance) :
    (enc i).length = 2 * (encVecs i.pos).length + 1 + (2 * (encVecs i.neg).length + 1 +
      (2 * (encVec i.x).length + 1 + i.ell.size)) := by
  simp [enc_apply, encTuple, toTuple, Nat.size_eq_bits_len]

/-- The encoded length is at most linear in `Problem.size`. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨28, 1, fun i => ?_⟩
  rw [length_enc, pow_one, Problem.size]
  have h1 := length_encVecs_le i.pos
  have h2 := length_encVecs_le i.neg
  have h3 := length_encVec_le i.x
  omega

/-- `Problem.size` is at most linear in the encoded length. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  rw [length_enc, pow_one, Problem.size]
  have h1 := sum_vecSize_le_length_encVecs i.pos
  have h2 := sum_vecSize_le_length_encVecs i.neg
  have h3 := vecSize_le_length_encVec i.x
  omega

end Spec

/-- **Theorem 4.1(1)** of Barceló, Kozachinskiy, Romero, Subercaseaux and Verschae (PODS 2025):
for every fixed odd integer `k ≥ 1` and integer `p > 0`, the problem `k`-Minimum Sufficient
Reason(ℝ, D_p) is NP-hard (under polynomial-time many-one reductions, with instances encoded by
`Spec.enc`). -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes q i}
