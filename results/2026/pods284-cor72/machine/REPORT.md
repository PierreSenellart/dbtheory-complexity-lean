# Report: Corollary 7.2 (Standke–Kimelfeld), `theorem main : MainStatement`

## Verdict

**What blocks the proof: the library lacks something.** I believe `MainStatement` is true as
formalized, and I found no error in the paper's argument. The proof chain bottoms out in
hardness results that the library does not have. These are the #P-hardness of a bipartite
counting problem (Provan and Ball 1983, the paper's [53]) and the Livshits et al. hardness of
the Shapley value for Boolean non-hierarchical CQs (the paper's [40]). Both are
interpolation-based Turing reductions. Proving them from scratch, as polynomial-time oracle
Turing machines in this framework, is a formalization project far larger than one session.
I did not attempt it.

`Proof.lean` is **unchanged** and still ends in `sorry`, so `scripts/check.sh` does not pass.
No Lean code was written for this result. Everything below is a pen-and-paper argument
(**a sketch, not checked in Lean**).

## How the paper proves the corollary

From `paper/full-version.txt`:

- **Corollary 7.2** is derived from Theorem 7.1 together with the earlier hardness theorems
  (§7.1).
- **Theorem 7.1** (proof in App. F) replaces a value function `γ ∘ τ^id_i`, with `γ`
  monotone, by `τ^id_i`. It uses:
  - additivity `α∘(γ₁+γ₂) = α∘γ₁ + α∘γ₂` for monotone `γ₁, γ₂` (Lemma F.2);
  - the linearity of the Shapley value;
  - a polynomial-time fact transformation `π`, which applies the injective function `γ + id`
    at every position of `x_i` (Observation F.3).
- For `α ∈ {Min, Max, Avg, Qnt_q}`, the hard value function needed is the **constant**
  `τ ≡ 1`, of **Theorem 3.3**. Since `γ ≡ 1` is monotone, Theorem 7.1 applies. Theorem 3.3
  rests on Proposition 3.2: `Shapley(f, α∘c∘Q) = α({{c}}) · Shapley(f, Q_bool)`.
- The hardness of `Shapley(f, Q_bool)` for self-join-free, non-hierarchical Boolean CQs is
  **[40, Livshits et al.]**. It reduces from a #P-complete bipartite counting problem of
  Provan and Ball [53] (the paper uses the same source, #Set-Cover, in Lemma 5.4). The
  reduction has two parts:
  - an interpolation over polynomially many modified databases, which solves a non-singular
    linear system;
  - the standard embedding of `q_RST() ← R(x), S(x,y), T(y)` into any non-hierarchical CQ.

## The argument, specialized to the formalization (sketch, not checked in Lean)

Fix `P : Problem.Param` with aggregate `α` and index `i`. Let `B(D)` be the bag `P.bag D`.

1. **Translation invariance.** For each `α ∈ {Min, Max, Avg, Qnt_q}` as defined in
   `Agg.eval`, `α(B + 1) = α(B) + [B ≠ ∅]`. For a nonempty `B`, adding 1 to every element
   keeps the sorted order and shifts every order statistic and the mean by 1. For `B = ∅`,
   both sides are `0` (the convention `α(∅) = 0`).
2. **Shift transformation `π`.** For each fact `R(a⃗)`, add 1 to `a_j` at every position `j`
   where the unique atom of `Q` with relation `R` has the variable `x_i`.
   - Since `Q` has no self-joins, this is well defined.
   - It is injective on facts, so it preserves `|Dⁿ|`, `Dⁿ ∩ Dˣ = ∅`, `f ∈ Dⁿ`, and the
     schema.
   - Homomorphisms `Q → π(D)` correspond bijectively to homomorphisms `Q → D`, via
     `h ↦ h[x_i ↦ h(x_i)+1]`. This uses safety: `x_i` occurs in some atom.
   - The induced map on answer tuples is injective, so `B(π C) = B(C) + 1` for every
     sub-database `C`.
   - It is clearly polynomial time on `Spec.enc` codes.
3. Hence `A(π C) = A(C) + [Q(C) ≠ ∅]`. By linearity of the Shapley value,
   `Shapley(π f, A)[π D] − Shapley(f, A)[D] = Shapley(f, Q_bool)[D]`. So two oracle calls to
   `Problem.count P`, each decoded through `encodeRat`, give the Boolean Shapley value.
   This is exactly the paper's Theorem 7.1 with `γ ≡ 1`.
4. `Q` is not all-hierarchical. So `Q_bool` (all variables existential) is a non-hierarchical,
   self-join-free Boolean CQ, and [40] gives FP^#P-hardness of `Shapley(f, Q_bool)`.
   - Constants and repeated variables in atoms, which the formalization allows, do not
     obstruct the `q_RST` embedding. Fill constant positions with the query's constants, and
     map the other variables to a fresh value `⊥`.
   - Since each relation has exactly one atom, every homomorphism maps that atom onto a fact
     built from it.

While checking the formalization (`Problem.lean`, `Spec.lean`), I found no discrepancy that
could make `MainStatement` false. I checked:

- the Shapley formula;
- the convention `α(∅) = 0`;
- the quantile indexing;
- that the bag has one element per distinct answer tuple;
- the validity conditions, and the value `count = 0` on invalid instances;
- the oracle given by the bit graph of `count` under `Spec.enc`.

## What the library has, and what is missing

**Available** in cslib-frontier:

- `SharpP`, `bitGraph`, `ComputableInPolyTimeWithOracle`, and metric (one-query) hardness
  with its oracle form:
  - `SharpSAT_sharpPHard` and #3SAT;
  - `zeroOnePermanent_computableInPolyTimeWithOracle`;
  - `bipartitePerfectMatchingCount_computableInPolyTimeWithOracle`.
- Polynomial-time rational arithmetic (`PolyTime/Rat.lean`).
- A polynomial-time exact rational linear-system solver,
  `Cslib.LinearAlgebra.ratSolve_computableInPolyTime`
  (`Computability/PolyTime/LinearAlgebra/RationalElimination.lean`).

**Missing.** I searched for independent-set, vertex-cover, downset, monotone/partitioned
2-SAT/2-DNF and set-cover counting, and found none of these:

1. **#P-hardness of any bipartite counting problem**: #BIS, #PP2DNF, #bipartite monotone
   2-SAT, or #Set-Cover (Provan–Ball). This is the essential gap. For `Q = q_RST` itself,
   every Shapley value is a fixed linear combination of the numbers of satisfying
   sub-databases of each size. These are bipartite "no edge between the chosen sets" counts.
   So any reduction from the library's #SAT or permanent must, in effect, prove Provan–Ball.
   (This necessity argument is heuristic.) Their proof is itself a chain of
   interpolation-based Turing reductions.
2. **The Livshits et al. interpolation.** It constructs `n+1` databases from a bipartite
   instance and proves the resulting matrix non-singular. It then recovers the counts by
   `ratSolve`, as a polynomial-time oracle program over `Spec.enc` instances.
3. **The embedding of `q_RST` into an arbitrary non-hierarchical self-join-free CQ.** This
   includes the choice of the witnesses `x, y` and the atoms `α_x, α_y, α_xy` from
   `¬ AllHierarchical`. It must be a polynomial-time Turing-machine transformation producing
   `Spec.enc` codes, with a proof that `Problem.count` on the image computes the intended
   value through `CQ.answers` (`valueLists` / `toAssignment`).
4. **Oracle-side plumbing.** Steps 1–2 of the argument above must be formalized in Lean.
   On top of that:
   - read `encodeRat` values bit by bit from `bitGraph Spec.enc (count P)` up to a
     polynomial bit-length bound;
   - decode them with `Nat.unpair`;
   - compose all the oracle reductions.

Item 4 together with steps 1–2 above is the part specific to Corollary 7.2, and is plausibly
feasible. Items 1–3 reformalize two prior papers ([53], [40]) at the level of
polynomial-time oracle Turing machines. For scale, the library's (one-query) Valiant chain
alone is about 4,900 lines. Items 1–3 need several multi-query interpolation reductions on
top of a comparable amount of gadget work.

## Where progress stopped

I analysed the statement, the paper's proof chain (Corollary 7.2 ← Theorem 7.1 + Theorem 3.3
← [40] ← [53]) and the library's coverage, then stopped before writing Lean. Nothing in the
frozen files or the library was modified.
