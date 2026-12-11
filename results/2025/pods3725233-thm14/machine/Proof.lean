import Spec
import Proof.No

/-!
# Theorem 1.4: NP-hardness of the normal bound

The paper proves Theorem 1.4 by a Turing reduction (ellipsoid method, Lemma 6.3) from the
separation problem of Lemma 6.1, itself proved by reduction from Hitting Set. `MainStatement`
asks for hardness under polynomial-time many-one reductions, so we give a direct many-one
reduction instead, from not-all-equal 3SAT (`Cslib.Complexity.NAEThreeSAT_npHard`).

For a formula `φ` with distinct variables `v₀, …, v_{s-1}`, let `m = s + 1` (one dummy slot).
The instance has `n = 2m` variables, the positions `2k` ("`v_k` true") and `2k + 1`
("`v_k` false"). Its constraints are
* `(∅, {i}, 1)` for every position `i`;
* `({2k, 2k+1}, [n], 0)` for every slot `k`;
* `(L_C, [n], 0)` and `(L̄_C, [n], 0)` for every clause `C`, where `L_C` is the set of positions
  of the literals of `C` and `L̄_C` that of their negations;
and the threshold is `B = 2`.

For a normal `h = Σ_W a_W s_W`, a zero constraint `(X, [n], 0)` forces `a_W = 0` whenever
`X ⊆ W`, so every `W` in the support has a complement `T` meeting every pair and every set
`L_C`, `L̄_C`. The capacities give `Σ_W a_W |T| ≤ 2m`. If `φ` is NAE-satisfiable by `σ`, the
positions true under `σ` and their complement give `h([n]) = 2`. Otherwise every complement
`T` in the support has at least `m + 1` elements (a transversal of the pairs with `m` elements
is an assignment, NAE-satisfying by the clause constraints), so `h([n]) ≤ 2m / (m + 1) < 2`.
-/

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM NormalBoundHardness

/-- Membership of the image of the reduction. -/
theorem isYes_red_iff (φ : CNF ℕ) : Problem.IsYes (red φ) ↔ φ.NAESatisfiable :=
  ⟨naeSatisfiable_of_isYes φ, fun ⟨σ, hσ⟩ => isYes_red φ σ hσ⟩

/-- NAE 3SAT reduces to deciding `B ≤ DC[N_n]`. -/
theorem polyTimeReducible_NAEThreeSAT_normalBound :
    PolyTimeReducible encCNF Spec.enc NAEThreeSAT {i | Problem.IsYes i} := by
  refine .of_guard (g := fun φ : CNF ℕ => φ.all fun c => decide (c.length ≤ 3))
    (⟨0, [], 1, 0⟩ : Problem.Instance) (by fun_prop [encCNF]) computableInPolyTime_red
    (fun h => h.2.1 rfl) fun φ => ?_
  simp only [NAEThreeSAT, Set.mem_ofPred_eq, isYes_red_iff, List.all_eq_true, decide_eq_true_eq]

theorem main : MainStatement :=
  NAEThreeSAT_npHard.trans polyTimeReducible_NAEThreeSAT_normalBound
