# Notes on `Problem.lean`

The file formalizes the decision variant of the problem `DiversityComputation[δ_W]`.
Theorem 3.1 of the paper is about this problem. The theorem itself is not stated.

## Correspondence with the paper

- **`Problem.Instance`**: an input of `DiversityComputation[δ_W]`, as defined in
  Section 2 under "Diversity problems". It has three parts:
  - the finite set `S`, given as `{0, …, n-1}`, where `n = table.length`;
  - the metric `d` restricted to `S`, given as an `n × n` look-up table of non-negative
    rationals. Each rational is a pair `(numerator, denominator)` of naturals;
  - the threshold `th = thNum / thDen`.

  Section 2 says that the decision variants ask "if the diversity δ(S) is above a given
  threshold th".
- **`Instance.dist`, `Instance.th`**: decode the table entries and the threshold into
  values in `ℚ`.
- **`IsMetric`**: the paper's definition of a metric, `d : U × U → Q≥0`. It requires:
  - `d(a,b) = 0` iff `a = b`;
  - symmetry;
  - the triangle inequality.

  It also requires non-negativity, because the codomain is `Q≥0`.
- **`weitzman`**: the Weitzman diversity function, Equation (1):
  `δ_W(S) = max_{a∈S} (δ_W(S∖{a}) + d(a, S∖{a}))`. Here
  `d(a, T) = min_{b∈T} d(a, b)` (Section 2), and the base case is `δ_W({a}) = 0`. The
  function is defined by well-founded recursion on `|S|`.
- **`IsYes`**: the instance is well formed, the table is a metric, and `δ_W(S) ≥ th`.
  The paper uses `≥` in the proof of Theorem 3.1: "G has an independent set of size k
  iff δ_W(S) ≥ th".
- **`size`**: the sum of the following:
  - `n`;
  - the binary lengths (`Nat.size`) of every numerator and denominator in the table,
    plus 2 per entry for separators;
  - the binary lengths of `|thNum|` and `thDen`, plus 2.

## Modeling choices

1. **Decision variant.** The paper defines `DiversityComputation[δ]` as a function
   problem: output `δ(S)`. Section 2 says that its NP-hardness results refer to the
   decision variant "deciding if the diversity δ(S) is above a given threshold th". The
   proof of Theorem 3.1 uses the condition `δ_W(S) ≥ th`. So the threshold `th` is part
   of the input, and the question is `δ_W(S) ≥ th`.
2. **The metric is part of the input.** Theorem 3.1 does not fix `d`: the reduction
   builds a new metric for each graph. So the instance includes `d`. Section 2 mentions
   the option of giving "the metric as given by a look-up table", and that is the
   encoding used here. Only the values of `d` on `S × S` are given, for two reasons:
   - `δ_W(S)` depends only on these values.
   - Any rational metric on a finite `S` extends to a rational metric on a countably
     infinite universe `U` (for example, put every other point at a large constant
     distance).

   The identity of the elements of `U` does not matter, since diversity functions are
   closed under isomorphism. So `S` is represented as `{0, …, n-1}`.
3. **Number representation.**
   - Distances are in `Q≥0`, as the paper says. Each is a pair of naturals
     `(p, q)`, read as `p/q`.
   - The paper does not give a domain for the threshold. It is taken to be any rational
     `thNum / thDen`, with `thNum ∈ ℤ` and `thDen ∈ ℕ`.
   - All numbers are measured in binary, since the paper says nothing about unary
     encoding.
4. **Validity conditions are in `IsYes`, not in `Instance`.** An input is a
   no-instance if it violates any of the following:
   - `S` is nonempty (the paper says S "cannot be empty");
   - the table is square (`n` rows, each of length `n`);
   - every denominator, including `thDen`, is positive;
   - the table defines a metric (`IsMetric`).
5. **`δ_W(∅)`.** The paper leaves `δ_W(∅)` undefined. The Lean function returns `0` on
   `∅`, but this value is never used: `S` is nonempty, and the recursion only reaches
   sets with at least one element. The base case is written as "`|S| ≤ 1` gives `0`",
   which matches `δ_W({a}) = 0`.
