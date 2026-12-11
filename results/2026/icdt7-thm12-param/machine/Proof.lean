import Spec
import Proof.Defs
import Proof.PolyTime
import Proof.Count

/-!
# Proof of Theorem 12 (first claim, `k` a parameter)

Every function in #P reduces parsimoniously to `#SAT` (the parsimonious Cook–Levin theorem of the
library). We reduce `#SAT` to `Problem.count q` by a metric reduction, following the proof of
Theorem 12 via Lemma 14 of the paper: the matrix of Lemma 14 for a positive CNF formula, whose
last row is in the top `k` exactly when the weight vector satisfies the formula.

The paper reduces from counting the satisfying assignments of positive CNF formulas (with a
polynomial-time Turing reduction). Since the library only provides `#SAT` for general CNF formulas,
and a metric reduction makes a single query, the reduction also encodes the general formula `φ`
into a positive one: each variable `v_i` gets a positive literal `x_i` and a negative one `y_i`,
with clauses `x_i ∨ y_i`, and gadget variables `z_{i,j}` (`j ≤ n`) with clauses `x_i ∨ z_{i,j}`
and `y_i ∨ z_{i,j}`. An assignment with `x_i = y_i = 1` for `s` variables leaves `2 ^ ((n+1) s)`
choices of the gadget variables, so modulo `2 ^ (n + 1)` only assignments with `y = ¬x` remain,
and these are the satisfying assignments of `φ`. The recovery map reduces the answer modulo
`2 ^ (n + 1)`; the `2 ^ m · (1 - 1_{π₀(i) ≤ k})` part of the count is a multiple of `2 ^ (n + 1)`.
-/

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

namespace Red

/-- The recovery map inverts the reduction: `#SAT φ = post (φ, count q (reduce k φ))`. -/
theorem sharpSAT_eq (q : Problem.Param) (φ : CNF ℕ) :
    SharpSAT φ = post (φ, Problem.count q (reduce q.k φ)) := by
  obtain ⟨a, ha⟩ := count_reduce q φ
  have ht : φ.vars.toFinset.card + 1 = tw φ := by
    rw [tw, nv, vs, CNF.length_distinctVars]; rfl
  have hN := numCols_reduce (q.k : ℕ) φ
  have hle : tw φ ≤ (reduce q.k φ).numCols := by rw [hN, nc, tw]; nlinarith
  rw [SharpSAT, post]
  dsimp only
  rw [ha, ht]
  obtain ⟨c, hc⟩ : 2 ^ tw φ ∣ 2 ^ (reduce q.k φ).numCols * a :=
    Dvd.dvd.mul_right (pow_dvd_pow 2 hle) a
  rw [hc, Nat.mul_add_mod, card_hit_mod φ _ hN]

end Red

/-- **Theorem 12** (first claim, `k` a parameter): for every ranking function among
`r^asc_Max`, `r_Sum`, `r_Lex` and every fixed `k ≥ 1`, `EXP⟨r, e^k_top⟩` on `{0, 1}`-matrices with
the uniform distribution is #P-hard under metric reductions. -/
theorem main : MainStatement := by
  intro q
  refine (CookLevin.SharpSAT_sharpPHard.sharpPMetricHard).trans ?_
  exact ⟨Red.reduce q.k, Red.post, Red.reduce_poly q.k, Red.post_poly, Red.sharpSAT_eq q⟩
