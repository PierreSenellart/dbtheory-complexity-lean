import Spec
import Proof.Counts

/-!
# Proof of Corollary 11 (uniform distribution on `{0,1}^m`)

The paper reduces the counting knapsack problem to precedence probability for `r_Sum` with a
two-row matrix (Lemma 10, Theorem 9), then each effect function to precedence (Corollary 11). The
library provides #P-hardness of `#SAT` (parsimonious Cook–Levin) and the parsimonious reduction
`toSharpThreeSAT` to formulas of width three, but not of counting knapsack, so we reduce from
`#SAT` directly by one metric reduction:

1. `toSharpThreeSAT` (library): width at most three, same model count.
2. A parsimonious digit construction (`Proof.nums`, `Proof.tgt`, `Proof.card_eq_modelCount`):
   base-8 numbers with one literal number per literal and slack numbers `1` and `2` per clause
   with clause target digit `4`, so that each satisfying assignment has exactly one completion.
3. A single linear threshold whose count is `2 ^ ℓ` plus the subset-sum count
   (`Proof.card_thr`): `#{x ≤ d} + #{x ≥ d} = 2 ^ ℓ + #{x = d}`, using one extra item `E` and the
   complement symmetry `x ↦ total - x`.
4. As in the paper, the threshold is the precedence of a row `B` over a row `A` in the ranking
   `r_Sum(M ∘ u)` (`Proof.card_prec`), with two extra columns to simulate the constant term
   (the role of column `ℓ + 1` in Lemma 10). For `e_kτ`, `e_Ham` and `e_pos` the matrix has the two
   rows `A, B`; for `e^k_top` it has `k` copies of `A` followed by `B`, as in the paper's proof.
5. The answer is recovered by subtracting `2 ^ ℓ` (and `2 ^ (ℓ + 3)` for `e_pos`, halving for
   `e_Ham`).
-/

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM Proof

theorem red_eq (K row : ℕ) (φ : CNF ℕ) : red K row φ = inst (toSharpThreeSAT φ) K row := rfl

theorem Z_eq (φ : CNF ℕ) : Z (toSharpThreeSAT φ) = SharpSAT φ := by
  rw [Z, card_eq_modelCount _ (fun _ hc => length_le_three_of_mem_toSharpThreeSAT hc),
    modelCount_toSharpThreeSAT]
  rfl

theorem main : MainStatement := by
  intro q
  have hS : SharpPMetricHard encCNF encNat SharpSAT :=
    CookLevin.SharpSAT_sharpPHard.sharpPMetricHard
  refine hS.trans ?_
  cases q with
  | kendallTau =>
    refine ⟨red 1 1, post1, poly_red 1 1, poly_post1, fun φ => ?_⟩
    simp only [post1, red_eq, count_kendallTau, ell, Z_eq]
    omega
  | hamming =>
    refine ⟨red 1 1, post2, poly_red 1 1, poly_post2, fun φ => ?_⟩
    simp only [post2, red_eq, count_hamming, ell, Z_eq]
    omega
  | position =>
    refine ⟨red 1 1, post3, poly_red 1 1, poly_post3, fun φ => ?_⟩
    simp only [post3, red_eq, count_position, ell, Z_eq]
    omega
  | topK k =>
    refine ⟨red k (k + 1), post1, poly_red k (k + 1), poly_post1, fun φ => ?_⟩
    simp only [post1, red_eq, count_topK, ell, Z_eq]
    omega
