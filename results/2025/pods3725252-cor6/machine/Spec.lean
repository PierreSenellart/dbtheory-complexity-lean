import Problem
import CslibFrontier.Computability.Complexity.Classes.SharpP.Metric
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List

/-!
# Statement of Corollary 6: MCS Counting is #P-complete, even on binary strings

An instance of MCS Counting on binary strings (`Problem.Instance`, a list of binary strings) is
encoded as a bit string with the library's list encoding `encList encBits`: each string
`Sᵢ = b₁ ⋯ bₘ` is framed as `1 b₁ 1 b₂ ⋯ 1 bₘ 0`, and the framed strings are concatenated in
order. The encoding of `S` has length `2 ‖S‖ + k`, between `Problem.size S` and
`2 * Problem.size S`.

`MainStatement` is #P-completeness of `Problem.count` for this encoding, with hardness under
metric (one-query) polynomial-time reductions, `Cslib.Complexity.SharpPMetricComplete`.
-/

namespace Spec

open Turing.MultiTapeTM

/-- The encoding of an instance: the concatenation of its strings, each framed
(`Turing.MultiTapeTM.frame`): every bit `b` is written as `[true, b]`, and each string ends with
`[false]`. -/
def enc : Problem.Instance ↪ List Bool := encList encBits

/-- The encoding of an instance `S = [S₁, …, S_k]` has length `Σᵢ (2 |Sᵢ| + 1)`. -/
theorem enc_length (i : Problem.Instance) :
    (enc i).length = 2 * (i.map List.length).sum + i.length := by
  induction i with
  | nil => rfl
  | cons a l ih =>
    simp only [enc, encList_cons, List.length_append, length_frame, encBits_apply,
      List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih]
    ring

/-- The encoding has length at most twice the size of the instance. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨2, 1, fun i => ?_⟩
  rw [enc_length, Problem.size, pow_one]
  omega

/-- The size of an instance is at most the length of its encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun i => ?_⟩
  rw [enc_length, Problem.size, pow_one, one_mul]
  omega

end Spec

/-- **Corollary 6** ("MCS Counting is #P-complete, even on binary strings"): the number of
maximal common subsequences of a list of binary strings, as a function of the instance encoded by
`Spec.enc`, is in #P and is #P-hard under metric (one-query) polynomial-time reductions. -/
def MainStatement : Prop := Cslib.Complexity.SharpPMetricComplete Spec.enc Problem.count
