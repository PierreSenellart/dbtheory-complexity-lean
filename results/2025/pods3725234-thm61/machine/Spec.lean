import Problem
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# NP-completeness of `k`-Counterfactual Explanation(ℝ, D₁) with `|S⁺| = |S⁻| = (k + 1)/2`

Statement of Theorem 6.1 of Barceló, Kozachinskiy, Romero, Subercaseaux, Verschae,
"Explaining k-Nearest Neighbors: Abductive and Counterfactual Explanations" (PODS 2025):
for every odd `k ≥ 1`, the problem of `Problem.IsYes k` is NP-complete under polynomial-time
many-one reductions, with respect to the bit-string encoding `Spec.enc` of instances.

The encoding `Spec.enc` is the library's standard framed encoding of the tuple
`(S⁺, S⁻, x̄, ℓ)`: each rational is `Turing.MultiTapeTM.encRat` (signed binary reduced numerator,
framed, then binary denominator), vectors and sets of vectors are framed lists
(`Turing.MultiTapeTM.encList`), and tuples are nested framed pairs
(`Turing.MultiTapeTM.encPair`).
-/

namespace Spec

open Turing.MultiTapeTM

/-- The data of an instance, as a tuple `(S⁺, S⁻, x̄, ℓ)`. -/
abbrev Data : Type := List (List ℚ) × List (List ℚ) × List ℚ × ℚ

/-- Encoding of a vector of `ℚⁿ`: the framed list of its binary-encoded rational entries. -/
def encVec : List ℚ ↪ List Bool := encList encRat

/-- Encoding of a list of vectors: the framed list of the encoded vectors. -/
def encVecList : List (List ℚ) ↪ List Bool := encList encVec

/-- Encoding of the tuple `(S⁺, S⁻, x̄, ℓ)` as nested framed pairs. -/
def encData : Data ↪ List Bool :=
  encPair encVecList (encPair encVecList (encPair encVec encRat))

/-- The tuple `(S⁺, S⁻, x̄, ℓ)` of an instance. -/
def toData (i : Problem.Instance) : Data := (i.Spos, i.Sneg, i.x, i.ell)

theorem toData_injective : Function.Injective toData := by
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  simp only [toData, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- The encoding of instances of `k`-Counterfactual Explanation(ℝ, D₁) as bit strings:
`encData` applied to the tuple `(S⁺, S⁻, x̄, ℓ)`. -/
def enc : Problem.Instance ↪ List Bool :=
  ⟨fun i => encData (toData i), fun _ _ h => toData_injective (encData.injective h)⟩

/-! ### Size bounds -/

theorem ratSize_le_encRat (q : ℚ) : Problem.ratSize q ≤ (encRat q).length := by
  rw [length_encRat]
  simp only [Problem.ratSize, Problem.intSize]
  omega

theorem encRat_le_ratSize (q : ℚ) : (encRat q).length ≤ 3 * Problem.ratSize q := by
  rw [length_encRat]
  simp only [Problem.ratSize, Problem.intSize]
  omega

theorem encVec_le (v : List ℚ) : (encVec v).length ≤ 6 * Problem.vecSize v := by
  simp only [encVec, length_encList, Problem.vecSize]
  induction v with
  | nil => simp
  | cons a v ih =>
    have := encRat_le_ratSize a
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem vecSize_le (v : List ℚ) : Problem.vecSize v ≤ (encVec v).length + 1 := by
  simp only [encVec, length_encList, Problem.vecSize]
  induction v with
  | nil => simp
  | cons a v ih =>
    have := ratSize_le_encRat a
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem one_le_vecSize (v : List ℚ) : 1 ≤ Problem.vecSize v := by
  simp only [Problem.vecSize]
  omega

theorem encVecList_le (S : List (List ℚ)) :
    (encVecList S).length ≤ 13 * Problem.vecListSize S := by
  simp only [encVecList, length_encList, Problem.vecListSize]
  suffices h : (S.map fun a => 2 * (encVec a).length + 1).sum ≤
      13 * (S.map Problem.vecSize).sum by omega
  induction S with
  | nil => simp
  | cons a S ih =>
    have := encVec_le a
    have := one_le_vecSize a
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem vecListSize_le (S : List (List ℚ)) :
    Problem.vecListSize S ≤ (encVecList S).length + 1 := by
  simp only [encVecList, length_encList, Problem.vecListSize]
  induction S with
  | nil => simp
  | cons a S ih =>
    have := vecSize_le a
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem length_enc (i : Problem.Instance) :
    (enc i).length = 2 * (encVecList i.Spos).length + 1 +
      (2 * (encVecList i.Sneg).length + 1 + (2 * (encVec i.x).length + 1 + (encRat i.ell).length))
    := by
  simp only [enc, Function.Embedding.coeFn_mk, encData, toData, length_encPair]

theorem enc_length_le :
    ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨29, 1, fun i => ?_⟩
  rw [length_enc, pow_one]
  have h1 := encVecList_le i.Spos
  have h2 := encVecList_le i.Sneg
  have h3 := encVec_le i.x
  have h4 := encRat_le_ratSize i.ell
  simp only [Problem.size]
  omega

theorem size_le_enc :
    ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨3, 1, fun i => ?_⟩
  rw [length_enc, pow_one]
  have h1 := vecListSize_le i.Spos
  have h2 := vecListSize_le i.Sneg
  have h3 := vecSize_le i.x
  have h4 := ratSize_le_encRat i.ell
  simp only [Problem.size]
  omega

end Spec

/-- **Theorem 6.1** (Theorem 4 of the full version): for every odd integer `k ≥ 1`, the problem
`k`-Counterfactual Explanation(ℝ, D₁) restricted to inputs with `|S⁺| = |S⁻| = (k + 1)/2` is
NP-complete, with instances encoded by `Spec.enc`. -/
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.NPComplete Spec.enc {i | Problem.IsYes q i}
