# Report: Lemma 21 (Shapley value in the positive CNF game), proof stage

**Outcome: not proved.** `Proof.lean` is unchanged and still contains `sorry`, so
`scripts/check.sh` does not pass.

**What blocks the proof: the library lacks something.** It has no notion of a
reduction that makes several oracle calls. `MainStatement` asks for *one-call*
hardness. That is strictly stronger than what the paper proves, and the paper's
proof does not fit the one-call format. I have **not** shown that `MainStatement`
is false. I believe it is out of reach with the library's one-call reductions,
for the reason sketched in §3. That argument is a sketch on paper, not checked in
Lean. Only the numeric facts in §3 were spot-checked with a short Python script.

## 1. What the formal statement requires

`MainStatement := SharpP.OneCallHard (Spec.problem.restrict Spec.wfSentence)`.

A one-call reduction `D ≤ᶜ[≤] C` (`Counting/Reduction.lean`) has two parts:
- one relativized first-order interpretation, which builds **one** instance;
- a fixed `PostTerm` (`Counting/Post.lean`), applied to the oracle's answer.

A `PostTerm` is built from the answer, polynomial terms (numerals, definable
cardinalities, `+`, `*`), `2^(polynomial term)`, and `+ * - / %`. The library
says explicitly that this is a restricted metric (1-Turing) reduction. It has no
multi-call or Turing reduction for counting problems: I searched `Counting/` and
`ROADMAP.md`.

## 2. What the paper proves, and why its proof does not fit

The paper's proof of Lemma 21 (full version, Appendix C) works as follows:
- From a positive CNF ϕ on m variables, it builds m + 1 formulas ϕ̂_0, …, ϕ̂_m.
  The formula ϕ̂_j adds j + 1 fresh variables to every clause.
- It makes **m + 1 oracle calls**, one Shapley value per formula.
- It solves an (m+1)×(m+1) linear system whose matrix has entries (m+j−k)!·k!.
  The system is invertible by [5].
- It returns 2^m − Σ_k s̄_k.

This is a polynomial-time Turing reduction, which is the sense of FP^#P-hardness
used in the paper. It does not fit the formal statement in two ways:
- it makes m + 1 calls, which is not a fixed number;
- solving the linear system is not expressible as one fixed `PostTerm`.

So the paper's result can hold while the formal statement stays unprovable by
this route. The formal statement is a strengthening that the paper does not
claim.

## 3. Why a one-call reduction seems out of reach (sketch, not checked in Lean)

Take any well-formed instance built by a reduction. Let N + 1 be its number of
players, and let 𝓕 be the set of coalitions C ⊆ V \ {p} for which p is pivotal.
The oracle's answer is

  Λ = Σ_{C ∈ 𝓕} |C|! (N − |C|)! = (N+1)! · Shapley.

Let L = lcm(1, …, N+1) and G = (N+1)!/L. Three facts hold.

1. **Every term of Λ is a multiple of G.** We have j!(N−j)! = (N+1)!/((N+1)·C(N,j)),
   and (N+1)·C(N,j) divides L, by the identity lcm_j C(N,j) = L/(N+1). So
   Λ = G·I with I an integer, 0 ≤ I ≤ L ≈ e^{N+1}.
2. **G is much larger than L.** log₂ G ≈ N log₂ N, while log₂ L ≈ 1.44·N. The
   Python check gives, for N = 40: G has 107 bits and L has 58. For N = 59: 190
   bits against 84.
3. **The unknown factor G can't be separated out.** The count X of the source
   (up to 2^m, with m ≤ N) is carried by I. To read X off Λ = G·I, the
   post-processing must in effect know G. Consider the usual digit-splitting
   trick: write Λ = F·2^T + F·X and recover X as (Λ mod 2^T)/(Λ div 2^T). This
   requires G ≤ F < 2^T ≤ I ≤ L, which contradicts G ≫ L. The same argument
   rules out every split at a computable modulus that leaves the scale factor
   unknown.
   - **Every 2-adic trick fails too.** Every weight is divisible by
     2^{N − 2 log₂ N}.

So a one-call reduction would need a `PostTerm` that computes G, or N! up to a
factor of size about e^N. G is a factorial-like quantity: (N+1)! divided by
something much smaller. `PostTerm` can compute balanced factorial ratios, such
as binomial coefficients C(M, j) for polynomial M (through
(1 + 2^k)^M = ⌊2^{K(M+1)}/(2^K − 1 − 2^k)⌋ mod 2^K). The known closed-form
arithmetic terms for n! (Prunescu–Sauras-Altuzarra, Shamir) need intermediate
numbers with exponentially many bits, for example C(2^{n²}, n). A `PostTerm` only
allows `2^(polynomial)`. I found no polynomial-bit fixed term for n!, and I do
not expect one to be easy to find. This is the step where progress stopped. It is
a belief, not a proof: I have not shown that n! cannot be written as a
`PostTerm`.

A second, independent obstacle: even if N! were available, a single Shapley value
is one positive linear functional of the pivotal-set size profile. A nonnegative
weight cannot reproduce the evaluation at 1/2 that model counting needs (a short
positivity argument). Reading the m + 1 unknowns s̄_k out of one number would
need weights exactly in geometric progression, and the integrals
∫ t^a (1−t)^b (·) that this game family produces do not give that.

## 4. What would unblock it

- **Option 1: weaker statement.** Restate the lemma as hardness under
  polynomial-time Turing reductions. The library would first need a multi-call
  counting reduction: a polynomial number of first-order-defined instances,
  combined by a polynomial-time computation. The paper's interpolation argument
  could then be followed directly.
- **Option 2: keep the one-call statement.** This needs a new idea that the paper
  does not provide, namely a polynomial-bit `PostTerm` for factorials (or for G),
  plus a single-game encoding that separates the s̄_k.
