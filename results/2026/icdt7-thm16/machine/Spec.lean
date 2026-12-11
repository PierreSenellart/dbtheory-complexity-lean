import Problem
import CslibFrontier.Computability.Complexity.Classes.SharpP.Metric
import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic

/-!
# Statement of Theorem 16 (Standke, Tziavelis, Gatterbauer, Kimelfeld)

For each of the four ranking functions `r ∈ {r^asc_Max, r^dsc_Max, r_Sum, r_Lex}`, with the
effect function `e_md`, entries of `M` in `{0, 1}` and the uniform distribution on `{0, 1}^m`,
the problem `EXP⟨r, e_md⟩` is #P-hard.  The problem is `Problem.count r`, the number
`2^m · E_{u ∼ Π}[e_md(r(M ◦ u))]`, whose value is encoded in binary (`encNat`).

The instances (0/1 matrices given as lists of rows) are encoded by `Spec.enc`, the library's
dense encoding of Boolean tables `Cslib.Complexity.encBoolTable`: the framed list of the rows,
each row being the framed list of its bits.
-/

namespace Spec

open Turing.MultiTapeTM

/-- The encoding of instances: a matrix, given as the list of its rows, is encoded as the framed
list of its rows, each row being the framed list of its bits (`encBoolTable`). -/
def enc : Problem.Instance ↪ List Bool := Cslib.Complexity.encBoolTable

/-- The length of the encoding of a row with `k` entries is `6 * k + 1`. -/
theorem enc_row_length (row : List Bool) :
    (frame (encList encBool row)).length = 6 * row.length + 1 := by
  rw [length_frame]
  have : (encList encBool row).length = 3 * row.length := by
    induction row with
    | nil => rfl
    | cons b row ih =>
      rw [encList_cons, List.length_append, length_frame, ih]
      simp only [encBool_apply, List.length_cons, List.length_nil, List.length_cons]
      ring
  rw [this]
  ring

/-- The exact length of the encoding: `6` per entry plus `1` per row. -/
theorem enc_length (M : Problem.Instance) :
    (enc M).length = ((M : List (List Bool)).map (fun row => 6 * row.length + 1)).sum := by
  change (encList (encList encBool) (M : List (List Bool))).length = _
  induction (M : List (List Bool)) with
  | nil => rfl
  | cons row rows ih =>
    rw [encList_cons, List.length_append, enc_row_length, ih]
    simp

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨6, 1, fun M => ?_⟩
  rw [enc_length, pow_one]
  unfold Problem.size
  have key : ∀ L : List (List Bool),
      (L.map (fun row => 6 * row.length + 1)).sum ≤
        6 * (L.map (fun row => row.length + 1)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons row rows ih => simp only [List.map_cons, List.sum_cons]; omega
  have := key M
  omega

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun M => ?_⟩
  rw [enc_length, pow_one, one_mul]
  unfold Problem.size
  have key : ∀ L : List (List Bool),
      (L.map (fun row => row.length + 1)).sum ≤
        (L.map (fun row => 6 * row.length + 1)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons row rows ih => simp only [List.map_cons, List.sum_cons]; omega
  have := key M
  omega

end Spec

/-- **Theorem 16**: for each of the four ranking functions, computing
`2^m · E_{u ∼ Π}[e_md(r(M ◦ u))]` for 0/1 matrices `M` and `Π` uniform on `{0,1}^m` is
#P-hard (under one-query polynomial-time reductions), with matrices encoded by `Spec.enc` and
the answer in binary. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.SharpPMetricHard Spec.enc Turing.MultiTapeTM.encNat (Problem.count q)
