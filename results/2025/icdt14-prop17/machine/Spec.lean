import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

/-!
# Statement of Proposition 17 (first sentence) of Kaminsky, Kimelfeld, Livshits, Naumann, Wajc

The decision problem of `Problem` is NP-complete: deciding whether a `(δ ≤ τ)`-repair of an
inconsistent database exists, given a finite metric, a coincidence constraint, the database and
the threshold.

## Encoding

`Spec.enc` writes an instance down as the framed tuple of its six fields, in declaration order,
with the library's standard binary encodings (`enc_structure`):

* `numAttrs`, `numPoints`: binary naturals (`encNat`, little-endian `Nat.bits`);
* `dist`: a list of rows, each a list of rationals (`encList (encList encRat)`); a rational is the
  framed pair of its numerator (sign bit and binary magnitude, `encIntBin`) and its denominator
  (`encNat`);
* `constraint`: a list (one entry per point) of lists of profiles, each a list of binary naturals
  (`encList (encList (encList encNat))`);
* `cells`: a list of pairs of binary naturals (`encList (encPair encNat encNat)`);
* `threshold`: a rational (`encRat`).

Lists are the concatenation of their framed elements, and pairs are their framed first component
followed by their second component (`Turing.MultiTapeTM.frame`, which doubles a word and adds one
bit). The encoded length is within a constant factor of `Problem.size`
(`Spec.enc_length_le`, `Spec.size_le_enc`).
-/

namespace Spec

open Turing.MultiTapeTM

/-- The encoding of instances: the framed tuple of the six fields of `Problem.Instance`, numbers
in binary, rationals as (numerator, denominator), lists as concatenations of framed elements. -/
enc_structure enc : Problem.Instance where
  numAttrs : encNat,
  numPoints : encNat,
  dist : (encList (encList encRat)),
  constraint : (encList (encList (encList encNat))),
  cells : (encList (encPair encNat encNat)),
  threshold : encRat

/-! ### Length of the encoding -/

section Length

variable {α : Type} (e : α ↪ List Bool)

theorem length_encList (l : List α) :
    (encList e l).length = (l.map fun a => 2 * (e a).length + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, length_frame]

/-- Upper bound of the length of an encoded list by a sum over its elements. -/
theorem length_encList_le (l : List α) (h : α → ℕ) (K : ℕ)
    (hle : ∀ a ∈ l, 2 * (e a).length + 1 ≤ K * h a) :
    (encList e l).length ≤ K * (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons,
      Nat.mul_add]
    have h1 := hle a (by simp)
    have h2 := ih fun b hb => hle b (by simp [hb])
    omega

/-- Lower bound of the length of an encoded list by a sum over its elements. -/
theorem sum_le_length_encList (l : List α) (h : α → ℕ) (K : ℕ)
    (hle : ∀ a ∈ l, h a ≤ K * (2 * (e a).length + 1)) :
    (l.map h).sum ≤ K * (encList e l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons,
      Nat.mul_add]
    have h1 := hle a (by simp)
    have h2 := ih fun b hb => hle b (by simp [hb])
    rw [Nat.mul_add] at h1
    omega

end Length

theorem length_encNat (n : ℕ) : (encNat n).length = n.size := by
  rw [encNat_apply, Nat.size_eq_bits_len]

theorem length_encNat_le_natSize (n : ℕ) : (encNat n).length ≤ Problem.natSize n := by
  rw [length_encNat, Problem.natSize]; omega

theorem natSize_le_length_encNat (n : ℕ) : Problem.natSize n ≤ (encNat n).length + 1 := by
  rw [length_encNat, Problem.natSize]; omega

theorem length_encRat_le_ratSize (q : ℚ) : (encRat q).length ≤ 3 * Problem.ratSize q := by
  rw [length_encRat, Problem.ratSize, Problem.natSize, Problem.natSize]; omega

theorem ratSize_le_length_encRat (q : ℚ) : 1 + Problem.ratSize q ≤ (encRat q).length := by
  rw [length_encRat, Problem.ratSize, Problem.natSize, Problem.natSize]
  have : 1 ≤ q.den.size := Nat.size_pos.mpr q.pos
  omega

theorem length_enc (i : Problem.Instance) :
    (enc i).length =
      2 * (encNat i.numAttrs).length + 1 + (2 * (encNat i.numPoints).length + 1 +
      (2 * (encList (encList encRat) i.dist).length + 1 +
      (2 * (encList (encList (encList encNat)) i.constraint).length + 1 +
      (2 * (encList (encPair encNat encNat) i.cells).length + 1 +
      (encRat i.threshold).length)))) := by
  simp only [enc_apply, encFields, length_encPair]

/-- The encoded length is at most linear in `Problem.size`. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨64, 1, fun i => ?_⟩
  have hA := length_encNat_le_natSize i.numAttrs
  have hP := length_encNat_le_natSize i.numPoints
  have hT := length_encRat_le_ratSize i.threshold
  have hD : (encList (encList encRat) i.dist).length ≤
      15 * (i.dist.map fun row => 1 + (row.map fun d => 1 + Problem.ratSize d).sum).sum := by
    refine length_encList_le _ _ _ _ fun row _ => ?_
    have := length_encList_le encRat row (fun d => 1 + Problem.ratSize d) 7
      fun d _ => by have := length_encRat_le_ratSize d; omega
    omega
  have hC : (encList (encList (encList encNat)) i.constraint).length ≤
      8 * (i.constraint.map fun Γv =>
        1 + (Γv.map fun p => 1 + (p.map fun i => 1 + Problem.natSize i).sum).sum).sum := by
    refine length_encList_le _ _ _ _ fun Γv _ => ?_
    have := length_encList_le (encList encNat) Γv
      (fun p => 1 + (p.map fun i => 1 + Problem.natSize i).sum) 4 fun p _ => by
        have := length_encList_le encNat p (fun i => 1 + Problem.natSize i) 2
          fun n _ => by have := length_encNat_le_natSize n; omega
        omega
    omega
  have hE : (encList (encPair encNat encNat) i.cells).length ≤
      4 * (i.cells.map fun c => 1 + Problem.natSize c.1 + Problem.natSize c.2).sum := by
    refine length_encList_le _ _ _ _ fun c _ => ?_
    rw [length_encPair]
    have := length_encNat_le_natSize c.1
    have := length_encNat_le_natSize c.2
    omega
  rw [length_enc, pow_one]
  unfold Problem.size
  omega

/-- `Problem.size` is at most linear in the encoded length. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨8, 1, fun i => ?_⟩
  have hA := natSize_le_length_encNat i.numAttrs
  have hP := natSize_le_length_encNat i.numPoints
  have hT := ratSize_le_length_encRat i.threshold
  have hD : (i.dist.map fun row => 1 + (row.map fun d => 1 + Problem.ratSize d).sum).sum ≤
      (encList (encList encRat) i.dist).length := by
    have := sum_le_length_encList (encList encRat) i.dist
      (fun row => 1 + (row.map fun d => 1 + Problem.ratSize d).sum) 1 fun row _ => by
        have := sum_le_length_encList encRat row (fun d => 1 + Problem.ratSize d) 1
          fun d _ => by have := ratSize_le_length_encRat d; omega
        omega
    omega
  have hC : (i.constraint.map fun Γv =>
        1 + (Γv.map fun p => 1 + (p.map fun i => 1 + Problem.natSize i).sum).sum).sum ≤
      2 * (encList (encList (encList encNat)) i.constraint).length := by
    refine sum_le_length_encList _ _ _ _ fun Γv _ => ?_
    have := sum_le_length_encList (encList encNat) Γv
      (fun p => 1 + (p.map fun i => 1 + Problem.natSize i).sum) 2 fun p _ => by
        have := sum_le_length_encList encNat p (fun i => 1 + Problem.natSize i) 2
          fun n _ => by have := natSize_le_length_encNat n; omega
        omega
    omega
  have hE : (i.cells.map fun c => 1 + Problem.natSize c.1 + Problem.natSize c.2).sum ≤
      2 * (encList (encPair encNat encNat) i.cells).length := by
    refine sum_le_length_encList _ _ _ _ fun c _ => ?_
    rw [length_encPair]
    have := natSize_le_length_encNat c.1
    have := natSize_le_length_encNat c.2
    omega
  rw [length_enc, pow_one]
  unfold Problem.size
  omega

end Spec

/-- Proposition 17, first sentence: deciding whether a `(δ ≤ τ)`-repair of an inconsistent
database exists, given a finite metric, a coincidence constraint, the database and a threshold
`τ > 0`, is NP-complete, for the encoding `Spec.enc` of instances. -/
def MainStatement : Prop := Cslib.Complexity.NPComplete Spec.enc {i | Problem.IsYes i}
