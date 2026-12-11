import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Bit-string encoding of the instances of `Problem`, and the statement of the result

An instance `I` is encoded as the tuple `(numPoints, dist, cells, tau)`, built from the
library's codecs:

* `numPoints` with `encNat` (binary digits, least significant first);
* `dist` with `encList (encList encRat)` (a list of rows, each a list of rationals);
* `cells` with `encList (encPair encAttr encNat)`, where `encAttr` writes `A₁` as `[false]`
  and `A₂` as `[true]`;
* `tau` with `encRat`;

and the four components are combined with the right-nested `encPair`, in which every
component but the last is framed.

`MainStatement` states that the problem of `Problem.IsYes` (existence of a `(δ ≤ τ)`-repair
under the inclusion constraint `Γ_{A₁ ⊑ A₂}`) is NP-hard under polynomial-time many-one
reductions, with respect to this encoding.
-/

namespace Spec

open Turing.MultiTapeTM

/-- Encoding of the two attributes as one bit each: `A₁ ↦ [false]`, `A₂ ↦ [true]`. -/
def encAttr : Problem.Attr ↪ List Bool :=
  ⟨fun a => match a with
    | .A1 => [false]
    | .A2 => [true],
   by intro a b h; cases a <;> cases b <;> simp_all⟩

/-- Encoding of a cell `(label, value)`: the framed label followed by the binary value. -/
def encCell : Problem.Attr × ℕ ↪ List Bool := encPair encAttr encNat

/-- Encoding of a row of the distance matrix: the list of its framed rational entries. -/
def encRow : List ℚ ↪ List Bool := encList encRat

/-- Encoding of the distance matrix: the list of its framed encoded rows. -/
def encMatrix : List (List ℚ) ↪ List Bool := encList encRow

/-- Encoding of the database: the list of its framed encoded cells. -/
def encCells : List (Problem.Attr × ℕ) ↪ List Bool := encList encCell

/-- The tuple of the fields of an instance. -/
abbrev Tuple := ℕ × List (List ℚ) × List (Problem.Attr × ℕ) × ℚ

/-- Encoding of the tuple `(numPoints, dist, cells, tau)`, right-nested. -/
def encTuple : Tuple ↪ List Bool :=
  encPair encNat (encPair encMatrix (encPair encCells encRat))

/-- An instance as the tuple of its fields. -/
def toTuple : Problem.Instance ↪ Tuple :=
  ⟨fun I => (I.numPoints, I.dist, I.cells, I.tau), by
    rintro ⟨n, d, c, t⟩ ⟨n', d', c', t'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl⟩

/-- The encoding of instances as bit strings: the encoded tuple of their fields. -/
def enc : Problem.Instance ↪ List Bool := toTuple.trans encTuple

/-! ### Length computations -/

theorem enc_apply (I : Problem.Instance) :
    enc I = encTuple (I.numPoints, I.dist, I.cells, I.tau) := rfl

theorem length_enc (I : Problem.Instance) :
    (enc I).length =
      2 * (encNat I.numPoints).length + 1 + (2 * (encMatrix I.dist).length + 1 +
        (2 * (encCells I.cells).length + 1 + (encRat I.tau).length)) := by
  rw [enc_apply, encTuple, length_encPair, length_encPair, length_encPair]

theorem length_encNat (n : ℕ) : (encNat n).length = Nat.size n := by
  rw [encNat_apply, Nat.size_eq_bits_len]

theorem length_encRat_eq (q : ℚ) : (encRat q).length = Problem.ratSize q + q.num.natAbs.size := by
  rw [length_encRat, Problem.ratSize, Problem.bits, Problem.bits]; omega

theorem length_encAttr (a : Problem.Attr) : (encAttr a).length = 1 := by
  cases a <;> rfl

theorem length_encCell (c : Problem.Attr × ℕ) : (encCell c).length = 3 + Nat.size c.2 := by
  rw [encCell, length_encPair, length_encNat, length_encAttr]

/-- Sums of pointwise-bounded functions over a list. -/
theorem sum_map_le_mul {α : Type*} (l : List α) (f g : α → ℕ) (k : ℕ)
    (h : ∀ a, f a ≤ k * g a) : (l.map f).sum ≤ k * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; have := h a; nlinarith

theorem sum_map_le {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ a, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  simpa using sum_map_le_mul l f g 1 (by simpa using h)

theorem ratSize_pos (q : ℚ) : 3 ≤ Problem.ratSize q := by
  unfold Problem.ratSize Problem.bits; omega

/-- Size of a row of the distance matrix, as counted by `Problem.size`. -/
def rowSize (row : List ℚ) : ℕ := 1 + (row.map Problem.ratSize).sum

theorem length_encRow_le (row : List ℚ) : 2 * (encRow row).length + 1 ≤ 10 * rowSize row := by
  rw [encRow, length_encList, rowSize]
  have := sum_map_le_mul row (fun a => 2 * (encRat a).length + 1) Problem.ratSize 5 (by
    intro q
    have h1 := length_encRat_eq q
    have h2 : q.num.natAbs.size ≤ Problem.ratSize q := by
      unfold Problem.ratSize Problem.bits; omega
    have := ratSize_pos q
    omega)
  omega

theorem rowSize_le_length_encRow (row : List ℚ) : rowSize row ≤ 2 * (encRow row).length + 1 := by
  rw [encRow, length_encList, rowSize]
  have := sum_map_le row Problem.ratSize (fun a => 2 * (encRat a).length + 1) (by
    intro q; have := length_encRat_eq q; omega)
  omega

theorem length_encMatrix_le (d : List (List ℚ)) :
    (encMatrix d).length ≤ 10 * (d.map rowSize).sum := by
  rw [encMatrix, length_encList]
  exact sum_map_le_mul d _ _ 10 length_encRow_le

theorem sum_rowSize_le_length_encMatrix (d : List (List ℚ)) :
    (d.map rowSize).sum ≤ (encMatrix d).length := by
  rw [encMatrix, length_encList]
  exact sum_map_le d _ _ rowSize_le_length_encRow

/-- Size of a cell, as counted by `Problem.size`. -/
def cellSize (c : Problem.Attr × ℕ) : ℕ := 1 + Problem.bits c.2

theorem length_encCells_le (cs : List (Problem.Attr × ℕ)) :
    (encCells cs).length ≤ 4 * (cs.map cellSize).sum := by
  rw [encCells, length_encList]
  refine sum_map_le_mul cs _ _ 4 (fun c => ?_)
  rw [length_encCell, cellSize, Problem.bits]; omega

theorem sum_cellSize_le_length_encCells (cs : List (Problem.Attr × ℕ)) :
    (cs.map cellSize).sum ≤ (encCells cs).length := by
  rw [encCells, length_encList]
  refine sum_map_le cs _ _ (fun c => ?_)
  rw [length_encCell, cellSize, Problem.bits]; omega

theorem size_eq (I : Problem.Instance) :
    Problem.size I = Problem.bits I.numPoints + (I.dist.map rowSize).sum +
      (I.cells.map cellSize).sum + Problem.ratSize I.tau := rfl

/-- The encoding is at most linearly longer than `Problem.size`. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨23, 1, fun I => ?_⟩
  rw [pow_one, length_enc, size_eq, length_encNat]
  have h1 := length_encMatrix_le I.dist
  have h2 := length_encCells_le I.cells
  have h3 := length_encRat_eq I.tau
  have h4 : I.tau.num.natAbs.size ≤ Problem.ratSize I.tau := by
    unfold Problem.ratSize Problem.bits; omega
  unfold Problem.bits
  omega

/-- `Problem.size` is at most the length of the encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun I => ?_⟩
  rw [pow_one, length_enc, size_eq, length_encNat]
  have h1 := sum_rowSize_le_length_encMatrix I.dist
  have h2 := sum_cellSize_le_length_encCells I.cells
  have h3 := length_encRat_eq I.tau
  unfold Problem.bits
  omega

end Spec

/-- Proposition 17, case 2: deciding whether a `(δ ≤ τ)`-repair exists, for the signature
`(A₁, A₂)` and the inclusion constraint `Γ_{A₁ ⊑ A₂}`, is NP-hard. -/
def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}
