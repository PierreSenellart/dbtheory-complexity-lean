# Notes on `Problem.lean`

The source is Theorem 9 of *The Importance of Parameters in Ranking Functions* (Standke,
Tziavelis, Gatterbauer, Kimelfeld): "The problem PREC⟨rSum⟩ is FP^#P-hard, if the input matrix
M is encoded in binary". The setting is restricted to Π being the uniform distribution on
{0,1}^m, as in the task. The problem formalized is computing the number of weight vectors
u ∈ {0,1}^m that the precedence probability counts, i.e. that probability times 2^m.

## Definitions and what they formalize

- `Instance`: the input of PREC⟨rSum⟩ (Section 4.1, "Input: Matrix M with two rows,
  distribution Π"). M ∈ M_{2×m} is a matrix over the rationals (Section 2, "Mn×m … over the
  rational numbers"). It is stored as the list of its m columns, each column a pair
  `(M[1][j], M[2][j]) : ℚ × ℚ`. Π is fixed to the uniform distribution on {0,1}^m, so it is
  determined by m and is not stored separately.
- `bitLength`, `ratSize`, `size`: the encoding size. Section 2 says: "every number is
  represented as a pair (a, b), standing for the rational number a/b, where a and b are integers
  in a binary representation", and Theorem 9 assumes M is encoded in binary. Each entry costs
  its numerator's binary length plus one sign bit, plus its denominator's binary length. Each
  column also costs one unit for its (constant-size) distribution entry in Π.
- `numCols`, `matrix`: the number m of columns and M seen as a 2 × m matrix.
- `weighted`: M ∘ u (Section 3, "Computing SHAP scores"): the jth column of M is multiplied by
  the jth weight, i.e. M′ = diag(w)·M in the paper's notation.
- `sumScore`: the Sum score of a row, which is the sum of its entries (Section 2, "Ranking
  functions").
- `rSum`: the ranking function rSum (Section 2). It orders rows by Sum score, and ties are broken
  by row index: "if the rows i and i′ are tied by the ordering and i < i′, then we give
  precedence to the ith row". It is defined for any number of rows. The position of a row (here
  0-based) is the number of rows that precede it.
- `weightVector`: a weight vector u ∈ {0,1}^m, coerced to rationals.
- `count`: the number of u ∈ {0,1}^m with s(1) < s(2), where s = rSum(M ∘ u). This matches the
  goal of PREC⟨r⟩, "Compute P_{u∼Π}[s(1) < s(2)] where s stands for r(M ∘ u)". Under the uniform
  distribution on {0,1}^m that probability equals `count / 2^m`.

## Modeling choices

1. **Direction of rSum.** The paper says the direction does not matter for Sum and writes
   rSum "as standing for" one of rSum^asc / rSum^dsc, saying the other is equivalent. In the
   PDF layout the superscripts come in the order "asc", then "dsc", so we read rSum as
   rSum^asc: increasing score, so a lower Sum comes first. With the index tie-breaking, row 1
   therefore precedes row 2 exactly when Sum(t1 ∘ u) ≤ Sum(t2 ∘ u).
2. **Positions are 0-based.** The paper uses positions in [n]. Shifting every position by one
   does not change whether s(1) < s(2).
3. **Matrix representation.** Storing M as a list of columns (pairs) means every instance is a
   well-formed 2-row matrix. So there is no ill-formed input, and no case where `count` is set
   to 0. The case m = 0 is allowed: the single empty weight vector is counted when row 1
   precedes row 2, which holds because both sums are 0 and the tie goes to row 1.
4. **Entries are arbitrary rationals.** This follows the paper's general definition of
   matrices over ℚ. The entries are not restricted to integers or naturals. Lean's `ℚ` is used,
   which is a normalized pair of numerator and denominator.
5. **Weights.** {0,1} is modeled as `Fin 2`, and a weight is used as the rational 0 or 1.
6. **Size.** A number n ≥ 0 has binary length `Nat.log 2 n + 1`, so 0 counts as one digit.
   A rational costs 1 (sign) + bitLength |num| + bitLength den. Each column adds 1 for its part
   of the uniform distribution Π. In the paper's encoding, Π lists the pairs (0, 1/2) and
   (1, 1/2) for each column, which is a constant size per column. This changes the size only by
   a constant factor relative to the paper's encoding.
