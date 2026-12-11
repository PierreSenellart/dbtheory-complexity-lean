import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Statement of Theorem 3.1 (NP-hardness of `DiversityComputation[δ_W]`)

The instances of `Problem.Instance` are encoded as bit strings with the library's standard
encodings: natural numbers in binary (`encNat`), integers in binary sign-magnitude form
(`encIntBin`), pairs and lists by framing (`encPair`, `encList`), and the instance as the framed
tuple of its fields (`enc_structure`).
-/

open Turing.MultiTapeTM

namespace Spec

/-- The encoding of an instance as the tuple of its fields: the distance table as a list of rows,
each row a list of `(numerator, denominator)` pairs of binary naturals; the numerator of the
threshold as a binary sign-magnitude integer; and its denominator as a binary natural. -/
enc_structure encInstance : Problem.Instance where
  table : (encList (encList (encPair encNat encNat))),
  thNum : encIntBin,
  thDen : encNat

/-- The encoding of the instances of the decision problem as bit strings. -/
def enc : Problem.Instance ↪ List Bool := encInstance

/-- The contribution of one table entry to `Problem.size`. -/
private def entryWeight (e : ℕ × ℕ) : ℕ := Nat.size e.1 + Nat.size e.2 + 2

/-- The contribution of one table row to `Problem.size`. -/
private def rowWeight (row : List (ℕ × ℕ)) : ℕ := (row.map entryWeight).sum

private theorem size_eq (i : Problem.Instance) :
    Problem.size i = i.table.length + (i.table.map rowWeight).sum +
      Nat.size i.thNum.natAbs + Nat.size i.thDen + 2 := by
  unfold Problem.size Problem.Instance.card rowWeight entryWeight
  rfl

private theorem length_entry (e : ℕ × ℕ) :
    (encPair encNat encNat e).length = 2 * Nat.size e.1 + 1 + Nat.size e.2 := by
  simp [length_frame, Nat.size_eq_bits_len]

private theorem row_bounds (row : List (ℕ × ℕ)) :
    rowWeight row ≤ (encList (encPair encNat encNat) row).length ∧
      (encList (encPair encNat encNat) row).length ≤ 4 * rowWeight row := by
  induction row with
  | nil => simp [rowWeight]
  | cons e row ih =>
    have h := length_entry e
    simp only [rowWeight, entryWeight, List.map_cons, List.sum_cons] at ih ⊢
    simp only [encList_cons, List.length_append, length_frame]
    omega

private theorem table_bounds (t : List (List (ℕ × ℕ))) :
    t.length + (t.map rowWeight).sum ≤ (encList (encList (encPair encNat encNat)) t).length ∧
      (encList (encList (encPair encNat encNat)) t).length ≤
        t.length + 8 * (t.map rowWeight).sum := by
  induction t with
  | nil => simp
  | cons r t ih =>
    have h := row_bounds r
    simp only [List.map_cons, List.sum_cons, List.length_cons, encList_cons,
      List.length_append, length_frame]
    omega

private theorem length_enc (i : Problem.Instance) :
    (enc i).length = 2 * (encList (encList (encPair encNat encNat)) i.table).length + 1 +
      (2 * (Nat.size i.thNum.natAbs + 1) + 1 + Nat.size i.thDen) := by
  simp [enc, encInstance_apply, length_frame, Nat.size_eq_bits_len]
  omega

/-- The encoded length is linear in the size of the instance. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨16, 1, fun i => ?_⟩
  have h := table_bounds i.table
  rw [length_enc, pow_one, size_eq]
  omega

/-- The size of an instance is at most its encoded length. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  have h := table_bounds i.table
  rw [length_enc, pow_one, size_eq]
  omega

end Spec

/-- Theorem 3.1, decision variant: deciding whether `δ_W(S) ≥ th` is NP-hard. -/
def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}
