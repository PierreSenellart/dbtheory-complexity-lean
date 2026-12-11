# Notes on `Problem.lean`

Paper: Standke, Tziavelis, Gatterbauer, Kimelfeld, *The Importance of Parameters in Ranking
Functions*. Result: Corollary 11, the problems EXP⟨r_Sum, e⟩ for
e ∈ {e_kτ, e_Ham, e_pos, e^k_top}, with the matrix M encoded in binary, here for Π the uniform
distribution on {0,1}^m.

## Definitions and what they formalize

| Lean | Paper |
|---|---|
| `Param` | The fixed effect function e (Section 3, "Effect functions"): `kendallTau` = e_kτ, `hamming` = e_Ham, `position` = e_pos, `topK k` = e^k_top with fixed k. The ranking function r_Sum is fixed by the corollary, and the distribution is fixed by the task. |
| `Instance` | The input of EXP⟨r, e⟩ (Section 3): the matrix M, plus the row number i that the paper adds to the input for local effects ("when the effect function e is local, then the input also includes the row number i"). Π is not stored because it is fixed to the uniform distribution on {0,1}^m, and m is given by M. |
| `Instance.matrix` | M ∈ M_{n×m} as a list of n rows. Each entry is a pair (a, b) of integers standing for a/b, following the representation in Section 2 ("every number is represented as a pair (a, b) … a and b are integers in a binary representation"). |
| `natBits`, `intBits`, `size` | Binary encoding length: every integer a, b of every entry costs its bit length plus a sign bit. Each row adds 1 as a delimiter, and the row number i is counted in binary. |
| `numRows`, `numCols` | n and m. |
| `ratOf`, `entry` | The rational value a/b of an entry, M[a][j]. |
| `score` | The Sum score ∑_j w_j · M[a][j] of a row of M ∘ w (Section 3, "M ∘ w … multiplying the jth column by w_j"). |
| `rank` | r_Sum(M ∘ w)(a), meaning the position in {1,…,n} of row a (Section 2, "Ranking functions"). The paper says "we simply write r_Sum as standing for r^asc_Sum", so rows are ranked by increasing Sum. Ties go to the lower row index ("if the rows i and i′ are tied … and i < i′, then we give precedence to the ith row"). |
| `onesWeight`, `pi0` | π₀ := r(M), the original order (Section 3, "Effect functions"). |
| `weightOf`, `piU` | u ∈ {0,1}^m (`Fin m → Fin 2`) and π = r(M ∘ u). |
| `kendallTau` | e_kτ(π): the number of pairwise disagreements between π and π₀. |
| `hamming` | e_Ham(π) := ∑_i 1[π(i) ≠ π₀(i)]. |
| `count` | A natural number N equivalent to the value E_{u∼Π}[e(r_Sum(M ∘ u))] with Π uniform on {0,1}^m (problem EXP⟨r, e⟩, Section 3). See below. |

## The natural number and the rational value

Write m for `numCols I`, i for the 1-based `row`, and π_u for r_Sum(M ∘ u). Each u ∈ {0,1}^m has
probability 2^{-m}, so the value is V = 2^{-m} ∑_u e(π_u). For each parameter, `count` is N:

- **e_kτ**: N = ∑_u e_kτ(π_u), so V = N / 2^m.
- **e_Ham**: N = ∑_u e_Ham(π_u), so V = N / 2^m.
- **e_pos**: e_pos(i, π) = π(i) − π₀(i) can be negative. N = ∑_u π_u(i) (sum of the 1-based
  positions of row i), so V = N / 2^m − π₀(i) and N = 2^m · (V + π₀(i)).
- **e^k_top**: e^k_top(i, π) = 1[π(i) ≤ k] − 1[π₀(i) ≤ k]. N = #{u ∈ {0,1}^m | π_u(i) ≤ k}, so
  V = N / 2^m − 1[π₀(i) ≤ k] and N = 2^m · (V + 1[π₀(i) ≤ k]).

Both directions run in polynomial time given the instance:
- m and the number 2^m (m + 1 bits) come straight from the input.
- π₀(i) and 1[π₀(i) ≤ k] need only the n row sums of M with all weights 1. These are sums of
  binary rationals, compared with each other, which takes polynomial time.
- After that, each direction is one multiplication or division by 2^m and one addition or
  subtraction of an integer of at most log n bits.

## Modeling choices

1. **Direction of r_Sum.** Ascending, as the paper's convention says (r_Sum stands for r^asc_Sum).
   Ties go to the lower row index.
2. **Kendall's tau.** The paper's formula is printed as
   ∑_{1≤i<j≤n} 1[π₀(i)<π₀(j) ∧ π(i)>π(j)]. Its prose says the effect "determines the number of
   pairwise disagreements (swaps) between π and the original order", and the paper cites the
   standard Kendall tau distance between permutations.
   - Read literally with i < j, the formula skips pairs with π₀(i) > π₀(j) ∧ π(i) < π(j). It
     then agrees with the standard distance only when π₀ is the identity.
   - I used the standard distance: the same indicator summed over all ordered pairs (i, j) of
     rows. Each disagreeing unordered pair is counted exactly once.
   - On the paper's worked example (π₀ = identity) the two readings agree.
3. **The distribution is not part of the instance.** Π is fixed to the uniform distribution on
   {0,1}^m, as the task requires. It is determined by m, so it is neither stored nor counted in
   `size`.
4. **Π_u ranges over all of {0,1}^m**, including u = 0, where all scores are 0 and the order is
   the row order.
5. **Original order.** π₀ = r(M), the ranking of M itself (all weights 1), as in Section 3
   ("original order π₀ := r(M)").
6. **Row number i.** It is 1-based, as in the paper ([n] = {1,…,n}). It is part of `Instance` for
   every parameter, because `Instance` cannot depend on `Param`. The global effects e_kτ and
   e_Ham ignore it. It is still counted in `size`, which adds only its binary length.
7. **k.** k is in the fixed part, as the task requires, and ranges over k ≥ 1 (`ℕ+`), as in the
   paper's treatment of e^k_top in Corollary 11 ("k ≥ 1").
8. **Positions are 1-based** (π(i) ∈ {1,…,n}), as in the paper. This matters for the number
   N of e_pos.
9. **Malformed inputs give `count` = 0.** These are:
   - rows of different lengths;
   - an entry with denominator b = 0;
   - for e_pos and e^k_top, a row number outside {1,…,n}.

   An instance with no rows has m = 0, and `count` is 0 for every effect.
10. **Rationals.** Entries are unreduced pairs (a, b) of integers with b ≠ 0, matching the
    paper's encoding. Negative denominators are allowed. Entries may be arbitrary rationals: the
    corollary only requires M to be encoded in binary.
11. **Size.** Σ over rows of (1 + Σ over entries (a, b) of (1 + bits|a|) + (1 + bits|b|)),
    plus bits(i). Here bits(x) is the length of the binary representation of x (1 for x = 0).

## Check

On the paper's worked example (Section 3), with entries negated so that ascending Sum gives the
example's descending order, `count` returns:
- 6 for e_kτ, i.e. V = 6/4 = 3/2;
- 13 for e_pos with row 4, i.e. V = 13/4 − 4 = −3/4;
- 6 for e_Ham.
