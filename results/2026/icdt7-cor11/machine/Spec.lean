import Problem
import CslibFrontier.Computability.Complexity.Classes.SharpP.Metric
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Statement of Corollary 11 (uniform distribution on `{0,1}^m`)

`Spec.enc` encodes an instance `I` of `Problem` as the bit string of the pair
`(I.matrix, I.row)`, with the library's encoders:
* an integer by `encIntBin` (sign bit, then the binary digits of its magnitude);
* an entry `(a, b)` by `encPair encIntBin encIntBin`;
* a row by `encList` of the entry encoding, the matrix by `encList` of the row encoding;
* the row number by `encNat` (its binary digits);
* the pair by `encPair`.

`MainStatement` states that, for every effect function of the fixed part, `Problem.count` is
#P-hard under metric (one-query) polynomial-time reductions, with the instances encoded by
`Spec.enc` and the answer encoded in binary by `encNat`.
-/

namespace Spec

open Turing.MultiTapeTM

/-- Encoding of an entry `(a, b)`: both integers in binary sign-magnitude form, as a pair. -/
def encEntry : ℤ × ℤ ↪ List Bool := encPair encIntBin encIntBin

/-- Encoding of a row: the list of its encoded entries, each framed. -/
def encRow : List (ℤ × ℤ) ↪ List Bool := encList encEntry

/-- Encoding of a matrix: the list of its encoded rows, each framed. -/
def encMatrix : List (List (ℤ × ℤ)) ↪ List Bool := encList encRow

/-- Encoding of the data of an instance: the framed encoded matrix followed by the row number
in binary. -/
def encData : List (List (ℤ × ℤ)) × ℕ ↪ List Bool := encPair encMatrix encNat

/-- An instance as the pair `(matrix, row)`. -/
def toData (I : Problem.Instance) : List (List (ℤ × ℤ)) × ℕ := (I.matrix, I.row)

theorem toData_injective : Function.Injective toData := by
  rintro ⟨m, r⟩ ⟨m', r'⟩ h
  simp only [toData, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- The encoding of instances: `encData` applied to `(I.matrix, I.row)`. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun I => encData (toData I), fun _ _ h => toData_injective (encData.injective h)⟩

/-! ### Length of the encoding -/

theorem length_encIntBin_le (z : ℤ) : (encIntBin z).length ≤ Problem.intBits z := by
  rw [length_encIntBin]
  unfold Problem.intBits Problem.natBits
  omega

theorem intBits_le_length_encIntBin (z : ℤ) :
    Problem.intBits z ≤ (encIntBin z).length + 1 := by
  rw [length_encIntBin]
  unfold Problem.intBits Problem.natBits
  omega

theorem one_le_intBits (z : ℤ) : 1 ≤ Problem.intBits z := by
  unfold Problem.intBits; omega

theorem length_encEntry (p : ℤ × ℤ) :
    (encEntry p).length = 2 * (encIntBin p.1).length + 1 + (encIntBin p.2).length :=
  length_encPair p

/-- Bit cost of a row in `Problem.size`. -/
def rowCost (r : List (ℤ × ℤ)) : ℕ :=
  1 + (r.map (fun p => Problem.intBits p.1 + Problem.intBits p.2)).sum

theorem length_encRow_le (r : List (ℤ × ℤ)) :
    (encRow r).length ≤ 15 * (r.map (fun p => Problem.intBits p.1 + Problem.intBits p.2)).sum := by
  unfold encRow
  rw [length_encList]
  induction r with
  | nil => simp
  | cons p r ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := length_encIntBin_le p.1
    have h2 := length_encIntBin_le p.2
    have h3 := one_le_intBits p.1
    have h4 := length_encEntry p
    omega

theorem sum_le_length_encRow (r : List (ℤ × ℤ)) :
    (r.map (fun p => Problem.intBits p.1 + Problem.intBits p.2)).sum ≤ (encRow r).length := by
  unfold encRow
  rw [length_encList]
  induction r with
  | nil => simp
  | cons p r ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := intBits_le_length_encIntBin p.1
    have h2 := intBits_le_length_encIntBin p.2
    have h4 := length_encEntry p
    omega

theorem length_encMatrix_le (m : List (List (ℤ × ℤ))) :
    (encMatrix m).length ≤ 30 * (m.map rowCost).sum := by
  unfold encMatrix
  rw [length_encList]
  induction m with
  | nil => simp
  | cons r m ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := length_encRow_le r
    have h2 : rowCost r = 1 + (r.map (fun p => Problem.intBits p.1 + Problem.intBits p.2)).sum :=
      rfl
    omega

theorem sum_le_length_encMatrix (m : List (List (ℤ × ℤ))) :
    (m.map rowCost).sum ≤ (encMatrix m).length := by
  unfold encMatrix
  rw [length_encList]
  induction m with
  | nil => simp
  | cons r m ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := sum_le_length_encRow r
    have h2 : rowCost r = 1 + (r.map (fun p => Problem.intBits p.1 + Problem.intBits p.2)).sum :=
      rfl
    omega

theorem size_eq (I : Problem.Instance) :
    Problem.size I = (I.matrix.map rowCost).sum + Problem.natBits I.row := rfl

theorem length_enc (I : Problem.Instance) :
    (enc I).length = 2 * (encMatrix I.matrix).length + 1 + (Nat.size I.row) := by
  change (encData (toData I)).length = _
  unfold encData
  rw [length_encPair]
  simp [toData, Nat.size_eq_bits_len]

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨61, 1, fun I => ?_⟩
  rw [length_enc, size_eq, pow_one]
  have h1 := length_encMatrix_le I.matrix
  have h2 : Nat.size I.row ≤ Problem.natBits I.row := le_max_right _ _
  nlinarith

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun I => ?_⟩
  rw [length_enc, size_eq, pow_one]
  have h1 := sum_le_length_encMatrix I.matrix
  have h2 : Problem.natBits I.row ≤ Nat.size I.row + 1 := by
    unfold Problem.natBits; omega
  omega

end Spec

/-- **Corollary 11** (uniform distribution on `{0,1}^m`): for every effect function
`e ∈ {e_kτ, e_Ham, e_pos, e^k_top}` (with `k ≥ 1` fixed for `e^k_top`), the number `Problem.count`
determining `E_{u ∼ U({0,1}^m)}[e(r_Sum(M ∘ u))]`, for a matrix `M` with entries in binary, is
#P-hard under metric polynomial-time reductions. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.SharpPMetricHard Spec.enc Turing.MultiTapeTM.encNat (Problem.count q)
