# Report: `MainStatement` (Theorem 4.1 (2)) was not proved

**What blocks the proof: the library lacks something.** It has no hardness notion
for counting problems under polynomial-time *Turing* reductions, meaning several
oracle calls followed by polynomial-time post-processing. That notion is what
"FP^#P-complete" means in the paper and in the result it cites ([40], Livshits,
Bertossi, Kimelfeld, Sebag). The only notion available, and the one `MainStatement` uses,
is `SharpP.OneCallHard`. This is hardness under *one-call* reductions: one first-order
interpretation, **one** oracle call, and a fixed arithmetic `PostTerm` applied to the
answer.

So `MainStatement` is strictly stronger than the paper's theorem. The paper's proof does
not establish it. I could not find any other proof, and I do not know whether it is true. I
do **not** claim that `MainStatement` is false, and I do not claim that the paper is wrong.

`Proof.lean` is unchanged and still contains `sorry`. `scripts/check.sh` does not pass.

## 1. Every case comes down to the Shapley value of a Boolean CQ

Fix a case `(Q, α)`. If `Q` is Boolean (`arity = 0`), the type `Fin 0 → ℕ` has a single
element, so every `τ` is a constant `c`. Then `aggQuery α Q τ D` is:
- `α({{c}})` if `Q(D) ≠ ∅`;
- `0` otherwise.

So the computed quantity is `α({{c}}) · Shapley(f, Q)` (paper, Prop. 3.2). For
`α = CDist` this is exactly `Shapley(f, Q)`, and no choice of schema or `τ` changes that.
Such cases are in `Case`: for example `Q() ← R(x), S(x,y), T(y)` is safe, has no
self-joins, and is not all-hierarchical.

`MainStatement` therefore requires at least the following. The function
`(Dⁿ, Dˣ, f) ↦ encodeRat(Shapley(f, Q))`, for a non-hierarchical Boolean self-join-free
CQ `Q`, must be one-call #P-hard. Concretely, for some one-call #P-hard source problem
`C` (for example #PP2DNF or #BIS from the library), we need:
- a first-order interpretation `I` that builds a *well-formed binary encoding* of a
  database;
- a fixed `PostTerm` `post`;

such that `C(A) = post.eval A (encodeRat(Shapley(f, Q)[I(A)]))` for every `A`.

## 2. The paper's proof uses many oracle calls

Theorem 4.1 (2) is proved by Theorem 3.3:
- take `τ ≡ c` with `α({{c}}) ≠ 0`;
- then `Shapley(f, A) = α({{c}}) · Shapley(f, Q_bool)`. Up to the decoding issues in §3,
  this step is a one-call reduction.

It then cites [40] for the FP^#P-hardness of `Shapley(f, Q_bool)` when `Q_bool` is not
hierarchical. That hardness proof, and every hardness proof for Shapley values in this
paper (Lemma D.2, `paper/full-version.txt` around l. 1650, "Solving the linear system";
Lemma E.2, around l. 1846), uses interpolation:
1. Build databases `D_0, …, D_m` by adding `r` dummy facts.
2. Call the oracle once on each.
3. Recover the counts `Z_j` by inverting a full-rank matrix whose entries are
   `(r + j − 1)!`-type factorial ratios.

This is a polynomial-time Turing reduction with `m + 1` calls and Gaussian elimination
over ℚ. It cannot be expressed as a `OneCallReduction`.

The library says the same about its own notion (`DescriptiveComplexity/Counting/Reduction.lean`,
module docstring). The one-call closure of #P "is not given that name [FP^#P]: that it is
the same class would need one oracle call to suffice, and a polynomial-time computation
after the call to be replaceable by a post-processing term, and neither is proved here."
`grep` finds no multi-call reduction, no Turing-reduction hardness notion, and no
Shapley-value material anywhere in the library.

## 3. Why no one-call reduction was found (an informal sketch, not checked in Lean)

A one-call proof would need a new hardness argument, not a formalization of the
paper's. I looked for one and hit three obstacles, each serious on its own:

1. **Decoding the answer.** The oracle returns `Nat.pair (encodeInt p) q` for
   `Shapley = p/q` in lowest terms. Inverting `Nat.pair` needs `⌊√N⌋`.
   - A `PostTerm` has only `+ * ∸ / %`, polynomial definable cardinalities, and `2^poly`.
     The exponent must be a `PolyTerm` of the instance, so it cannot depend on the oracle's
     answer. I see no fixed term computing `⌊√N⌋`: Newton's method or digit-by-digit
     extraction need a number of steps that grows with the input.
   - Without the square root, the unpairing works only if one component is known in
     advance. That means the denominator is known and `Shapley < 1/2`, or the numerator is
     known and `Shapley ≥ 1/2`.
2. **Lowest terms and factorials.**
   `Shapley(f) = (Σ_{C ∈ 𝒜} |C|!(n−1−|C|)!) / n!`, where `𝒜` is the family of coalitions
   in which `f` is pivotal.
   - The reduced denominator `q` depends on the hard count modulo the primes up to `n`. So
     it cannot be fixed in advance.
   - Rebuilding the integer `n!·Shapley = p·(n!/q)` needs `n!`. The known
     arithmetic-term formulas for `n!` use powers with exponentially large exponents, which
     `PostTerm` does not allow.
3. **One coalition size is not enough.** The factorial weights would collapse to a single
   known value only if every pivotal coalition had the same size. But a CQ has witnesses of
   bounded size, so `𝒜` is the family of coalitions that contain no witness and that `f`
   completes. Such families contain sets of widely varying sizes.

   Dummy players, the device of [40], change the weights only through a *family* of
   instances. That is the interpolation again, with many calls.

I know of no published one-call (metric) #P-hardness result for Shapley values of CQs.
I also could not build one in which a single answer, in this encoding, reveals a #P-hard
count through a fixed post-processing term.

## 4. Even with a reduction, the formalization would be very large

This is effort, not a logical block. A one-call reduction would also need:
- an ordered first-order interpretation that writes a database for an *arbitrary*
  non-all-hierarchical CQ `Q` into the vocabulary `shapleyDb`, including:
  - positions with a strict linear order;
  - relation names and constants in binary, including the constants occurring in `Q`;
  - arities in unary;
  - `endo`/`exo` marks;
  - the target fact;
- proofs that the output satisfies `wfSentence` and is a `Valid` instance;
- a Mathlib `TM2` machine witnessing `IsEfficientlyComputable` for the constant `τ`.

## 5. What would unblock it

Either of these would let the paper's proof go through:
- a counting-hardness notion under polynomial-time Turing reductions (FP^#P-hardness) in
  the library;
- a `MainStatement` that uses such a notion.

Under the current `OneCallHard`, a proof would need a genuinely new one-call hardness
result for Shapley values of non-hierarchical Boolean CQs, with an answer decodable from
`encodeRat` by a fixed `PostTerm`. Whether such a result exists is open. I have neither a
proof nor a refutation.
