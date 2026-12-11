import Problem
import CslibFrontier.Computability.Complexity.Classes.SharpP.Metric
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

/-!
# Statement of Theorem 12 (`EXP⟨r, e^k_top⟩` is #P-hard)

Standke, Tziavelis, Gatterbauer, Kimelfeld, *The Importance of Parameters in Ranking Functions*.

The instances of `Problem.count q` are encoded as bit strings by `Spec.enc`, and the answer, a
natural number, by the binary encoding `Turing.MultiTapeTM.encNat`. `MainStatement` says that
for each of the four ranking functions `q`, the counting problem `Problem.count q` is #P-hard under
metric (one-query) reductions.
-/

namespace Spec

open Turing.MultiTapeTM

/-- The fields of an instance, as the tuple `(m, rows, i, k)`. -/
def toTuple : Problem.Instance ≃ ℕ × List (List Bool) × ℕ × ℕ where
  toFun I := (I.numCols, I.rows, I.row, I.k)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of the tuple `(m, rows, i, k)`: the number of columns `m` in unary, the matrix
as the list of its rows, each row the list of its bits, and the row number `i` and the number `k`
in binary (least significant bit first). Components are separated by the library's framing
(`encPair`, `encList`). -/
def encTuple : ℕ × List (List Bool) × ℕ × ℕ ↪ List Bool :=
  encPair encUnary (encPair (encList encBits) (encPair encNat encNat))

/-- The encoding of the instances of `EXP⟨r, e^k_top⟩` as bit strings: the encoding `encTuple`
of the tuple of fields of the instance. -/
def enc : Problem.Instance ↪ List Bool :=
  toTuple.toEmbedding.trans encTuple

/-- The length of the encoding of a list of bit strings. -/
theorem length_encList_encBits (rows : List (List Bool)) :
    (encList encBits rows).length = (rows.map (fun t => 2 * t.length + 1)).sum := by
  induction rows with
  | nil => simp
  | cons t rows ih =>
    simp only [encList_cons, List.length_append, length_frame, encBits_apply, ih, List.map_cons,
      List.sum_cons]

/-- Comparison of the encoded length of the rows with their contribution to the size. -/
theorem sum_rows_le (rows : List (List Bool)) :
    (rows.map (fun t => t.length + 1)).sum ≤ (rows.map (fun t => 2 * t.length + 1)).sum ∧
      (rows.map (fun t => 2 * t.length + 1)).sum ≤ 2 * (rows.map (fun t => t.length + 1)).sum := by
  induction rows with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; omega

/-- The exact length of the encoding of an instance. -/
theorem length_enc (I : Problem.Instance) :
    (enc I).length = 2 * I.numCols + 1 +
      (2 * (I.rows.map (fun t => 2 * t.length + 1)).sum + 1 +
        (2 * Nat.size I.row + 1 + Nat.size I.k)) := by
  simp [enc, encTuple, toTuple, encUnary_apply, encNat_apply, Nat.size_eq_bits_len,
    length_encList_encBits]

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨4, 1, fun I => ?_⟩
  rw [length_enc]
  simp only [Problem.size, pow_one]
  have := sum_rows_le I.rows
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun I => ?_⟩
  rw [length_enc]
  simp only [Problem.size, pow_one]
  have := sum_rows_le I.rows
  omega

end Spec

/-- **Theorem 12** (in the form common to its claims: `k` part of the input, entries of `M` in
`{0, 1}`, `Π` uniform on `{0, 1}^m`): for each ranking function `q ∈ {r^asc_Max, r^dsc_Max,
r_Sum, r_Lex}`, the problem of computing the number `Problem.count q` of weight vectors
`u ∈ {0, 1}^m` that put row `i` among the top `k` of `q(M ∘ u)`, which determines the value of
`EXP⟨q, e^k_top⟩` (`Problem.expectedTopK_eq`), is #P-hard under metric reductions. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.SharpPMetricHard Spec.enc Turing.MultiTapeTM.encNat (Problem.count q)
