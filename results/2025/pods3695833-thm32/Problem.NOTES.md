# Notes on Problem.lean

The formalized problem is the decision variant of DiversityComputation[δ_W]
(paper, Section 2 "Diversity problems", and Theorem 3.2), restricted to the setting of
Theorem 3.2: `S` is a set of tuples of arity 5 and the distance is the Hamming distance.

## Definitions and their source in the paper

- `Problem.Tuple` (`Fin 5 → ℕ`): a tuple of arity 5 over the set D of data values
  (Section 2, "Conjunctive queries"; Theorem 3.2 "tuples of arity 5").
- `Problem.dist`: the Hamming distance between two tuples, "the number of positions in
  which the two tuples differ" (Introduction); Mathlib's `hammingDist`.
- `Problem.distToSet`: `d(a, S) := min_{b ∈ S} d(a, b)` (Section 2, "Diversity setting").
- `Problem.weitzman`: the Weitzman diversity function, Equation (1):
  `δ_W(S) := max_{a ∈ S} (δ_W(S ∖ {a}) + d(a, S ∖ {a}))` with base case `δ_W({a}) := 0`.
  It is defined by recursion on the cardinality of `S`, exactly following Equation (1).
- `Problem.Instance`: an input of DiversityComputation[δ_W] (a finite set `S ⊆ U`, here a
  `Finset` of 5-tuples) together with the threshold `th` of the decision variant.
- `Problem.size`: sum of the binary lengths of all 5·|S| components of the tuples in `S`,
  plus the binary length of `th` (each number counts for at least one bit).
- `Problem.IsYes`: `S` is non-empty and `δ_W(S) ≥ th`.

## Modelling choices

- **Decision variant.** The paper defines DiversityComputation[δ] as a functional problem
  (output δ(S)) and states that its NP-hardness results refer to the decision variant
  "deciding if the diversity δ(S) is above a given threshold th". The proof of Theorems 3.1
  and 3.2 (Appendix A) uses this as `δ_W(S) ≥ th`, so "above" is formalized as `≥`.
- **Threshold type.** The threshold is a natural number. With the Hamming distance all
  distances, hence all values of δ_W, are natural numbers, so a non-negative rational
  threshold `q` is equivalent to the natural threshold `⌈q⌉`; the paper's own thresholds
  (`th = 4(n − k) + 5(k − 1)`) are natural numbers.
- **Data values.** The paper fixes an abstract (countably infinite) set D of data values;
  data values are modelled as natural numbers, written in binary for the size.
- **Non-emptiness.** The paper takes `S ∈ finite(U)`, the *non-empty* finite subsets.
  Rather than putting a proof field in `Instance`, the empty set is allowed as data and is
  a no-instance: `IsYes` requires `S.Nonempty`.
- **Conventions outside the paper's domain.** `distToSet a ∅ = 0` and `weitzman ∅ = 0` are
  conventions for inputs on which the paper does not define these functions; they never
  matter for a yes-instance (on a non-empty `S`, the recursion only evaluates `d(a, S ∖ {a})`
  when `|S| ≥ 2`, where `S ∖ {a}` is non-empty, and stops at singletons).
- **Set of tuples.** `S` is a `Finset`, so it is a set (no duplicates), as in the paper.
