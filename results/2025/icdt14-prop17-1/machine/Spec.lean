import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Binary encoding of the instances of `Problem`

An instance `I : Problem.Instance` is encoded as the bit string of the right-nested framed tuple
`(I.dist, Γ, I.cells, I.tau)`, built from the library's encodings
(`Turing.MultiTapeTM.encPair`, `encList`, `encNat`, `encRat`):

* `I.dist` is a list of rows, each a list of rationals: `encList (encList encRat)`;
* `Γ = I.gamma` is the list of its elements in increasing order: `encList encNat`;
* `I.cells` is a list of natural numbers: `encList encNat`;
* `I.tau` is a rational: `encRat`.

Natural numbers are in binary (`encNat`); a rational is the pair of its reduced numerator, in
binary sign-magnitude form, and its denominator, in binary (`encRat`).
-/

namespace Spec

open Turing.MultiTapeTM

/-- A finite set of natural numbers, encoded as the list of its elements in increasing order,
each in binary. -/
def encFinsetNat : Finset ℕ ↪ List Bool :=
  ⟨fun s => encList encNat (s.sort (· ≤ ·)), fun s t h => by
    have h' := congrArg List.toFinset ((encList encNat).injective h)
    simpa only [Finset.sort_toFinset] using h'⟩

/-- Encoding of the tuple of the fields of an instance. -/
abbrev encFields : List (List ℚ) × Finset ℕ × List ℕ × ℚ ↪ List Bool :=
  encPair (encList (encList encRat)) (encPair encFinsetNat (encPair (encList encNat) encRat))

/-- The tuple of the fields of an instance. -/
def fields (I : Problem.Instance) : List (List ℚ) × Finset ℕ × List ℕ × ℚ :=
  (I.dist, I.gamma, I.cells, I.tau)

/-- An instance is determined by its fields. -/
theorem fields_injective : Function.Injective fields := by
  rintro ⟨d, g, c, t⟩ ⟨d', g', c', t'⟩ h
  simp only [fields, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- The encoding of instances: the framed tuple `(dist, gamma, cells, tau)`. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun I => encFields (fields I), fun _ _ h => fields_injective (encFields.injective h)⟩

/-- Unfolding of `enc`. -/
theorem enc_apply (I : Problem.Instance) : enc I = encFields (fields I) := rfl

/-! ## Length of the encoding -/

/-- `encNat n` has `Nat.size n` bits. -/
theorem length_encNat (n : ℕ) : (encNat n).length = n.size := by
  rw [encNat_apply, Nat.size_eq_bits_len]

/-- `natBits` exceeds the length of `encNat` by at most one bit. -/
theorem natBits_le (n : ℕ) : Problem.natBits n ≤ (encNat n).length + 1 := by
  rw [length_encNat, Problem.natBits]; omega

/-- `encNat` is no longer than `natBits`. -/
theorem length_encNat_le (n : ℕ) : (encNat n).length ≤ Problem.natBits n := by
  rw [length_encNat, Problem.natBits]; omega

/-- `ratBits` is no longer than `encRat`. -/
theorem ratBits_le (q : ℚ) : Problem.ratBits q ≤ (encRat q).length := by
  rw [length_encRat, Problem.ratBits, Problem.natBits, Problem.natBits]
  omega

/-- `encRat` is at most three times as long as `ratBits`. -/
theorem length_encRat_le_ratBits (q : ℚ) : (encRat q).length ≤ 3 * Problem.ratBits q := by
  rw [length_encRat, Problem.ratBits, Problem.natBits, Problem.natBits]
  omega

/-- Exact length of the encoding of a finite set of natural numbers. -/
theorem length_encFinsetNat (s : Finset ℕ) :
    (encFinsetNat s).length = ∑ n ∈ s, (2 * (encNat n).length + 1) := by
  change (encList encNat (s.sort (· ≤ ·))).length = _
  rw [length_encList]
  conv_rhs => rw [← Finset.sort_toFinset s (· ≤ ·)]
  rw [List.sum_toFinset _ (Finset.sort_nodup s _)]

/-- Exact length of the encoding of an instance. -/
theorem length_enc (I : Problem.Instance) :
    (enc I).length =
      2 * (I.dist.map fun row => 2 * (row.map fun q => 2 * (encRat q).length + 1).sum + 1).sum +
        1 + (2 * (∑ n ∈ I.gamma, (2 * (encNat n).length + 1)) + 1 +
        (2 * (I.cells.map fun n => 2 * (encNat n).length + 1).sum + 1 + (encRat I.tau).length))
        := by
  rw [enc_apply, encFields, length_encPair, length_encPair, length_encPair, length_encList,
    length_encFinsetNat, length_encList]
  simp only [fields, length_encList]

/-- Polynomial (here linear) upper bound on the length of the encoding in terms of `size`. -/
theorem enc_length_le :
    ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨30, 1, fun I => ?_⟩
  rw [length_enc, pow_one, Problem.size]
  have hdist : (I.dist.map fun row =>
      2 * (row.map fun q => 2 * (encRat q).length + 1).sum + 1).sum ≤
      (I.dist.map fun row => 14 * (1 + (row.map Problem.ratBits).sum)).sum := by
    refine List.sum_le_sum fun row _ => ?_
    have hrow : (row.map fun q => 2 * (encRat q).length + 1).sum ≤
        (row.map fun q => 7 * Problem.ratBits q).sum := by
      refine List.sum_le_sum fun q _ => ?_
      have := length_encRat_le_ratBits q
      have : 1 ≤ Problem.ratBits q := by unfold Problem.ratBits; omega
      omega
    rw [List.sum_map_mul_left] at hrow
    omega
  rw [List.sum_map_mul_left] at hdist
  have hgamma : ∑ n ∈ I.gamma, (2 * (encNat n).length + 1) ≤
      ∑ n ∈ I.gamma, 3 * Problem.natBits n := by
    refine Finset.sum_le_sum fun n _ => ?_
    have := length_encNat_le n
    have : 1 ≤ Problem.natBits n := le_max_left _ _
    omega
  rw [← Finset.mul_sum] at hgamma
  change _ ≤ 3 * I.gamma.sum Problem.natBits at hgamma
  have hcells : (I.cells.map fun n => 2 * (encNat n).length + 1).sum ≤
      (I.cells.map fun n => 3 * Problem.natBits n).sum := by
    refine List.sum_le_sum fun n _ => ?_
    have := length_encNat_le n
    have : 1 ≤ Problem.natBits n := le_max_left _ _
    omega
  rw [List.sum_map_mul_left] at hcells
  have htau := length_encRat_le_ratBits I.tau
  omega

/-- Polynomial (here linear) upper bound on `size` in terms of the length of the encoding. -/
theorem size_le_enc :
    ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun I => ?_⟩
  rw [length_enc, pow_one, Problem.size]
  have hdist : (I.dist.map fun row => 1 + (row.map Problem.ratBits).sum).sum ≤
      (I.dist.map fun row =>
        2 * (row.map fun q => 2 * (encRat q).length + 1).sum + 1).sum := by
    refine List.sum_le_sum fun row _ => ?_
    have hrow : (row.map Problem.ratBits).sum ≤
        (row.map fun q => 2 * (encRat q).length + 1).sum := by
      refine List.sum_le_sum fun q _ => ?_
      have := ratBits_le q
      omega
    omega
  have hgamma : I.gamma.sum Problem.natBits ≤
      ∑ n ∈ I.gamma, (2 * (encNat n).length + 1) := by
    refine Finset.sum_le_sum fun n _ => ?_
    have := natBits_le n
    omega
  have hcells : (I.cells.map Problem.natBits).sum ≤
      (I.cells.map fun n => 2 * (encNat n).length + 1).sum := by
    refine List.sum_le_sum fun n _ => ?_
    have := natBits_le n
    omega
  have htau := ratBits_le I.tau
  omega

end Spec

/-- Proposition 17, case 1: deciding whether a `(δ ≤ τ)`-repair exists, for a single attribute
and a uniform coincidence constraint, is NP-hard. -/
def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}
