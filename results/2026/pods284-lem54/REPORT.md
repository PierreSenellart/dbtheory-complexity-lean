# Report: Lemma 5.4 (Standke & Kimelfeld): `MainStatement` not proved

**Outcome.** I stopped without a proof. `Proof.lean` is unchanged and still has its `sorry`,
so `scripts/check.sh` does not pass.

**What blocks the proof.** Of the categories in the task, this one fits best: **the library
lacks something.** The library has no multi-call (Turing) reductions between counting problems,
and the paper's proof needs many oracle calls. Beyond that, I am **genuinely stuck**. I could
not find a one-call reduction to replace the paper's argument, and I have no argument that
`MainStatement` is false.

I do not claim that `MainStatement` is false, and I do not claim that the paper's result or
proof is wrong. As far as I can see, the paper's argument is correct for the notion of
hardness it uses: FP^#P-hardness under polynomial-time Turing reductions.

## 1. What `MainStatement` asks for

```lean
def MainStatement : Prop :=
  ∀ q, SharpP.OneCallHard ((Spec.problem q).restrict (Spec.wfSentence q))
```

`CountingClass.OneCallHard` is defined in `DescriptiveComplexity/Counting/Reduction.lean`. It
asks that every `#P` problem reduce to the Shapley problem by a **one-call reduction**
`C ≤ᶜ[≤] D`. Such a reduction has two parts:

* one relativized, ordered first-order interpretation, which builds **one** `Spec.shap`
  structure from the source instance;
* a fixed `PostTerm`, which computes the source count from the **single** oracle answer. A
  `PostTerm` may only use `+`, `*`, truncated `-`, `/`, `%`, `2^(polynomial term)`, and
  first-order definable cardinalities.

The library offers no other way to prove `OneCallHard`. I found no counting reduction with
several oracle calls, and the README says: "under one-call reductions … one question is asked
of the oracle".

## 2. Why the paper's proof cannot be transcribed

Both halves of Lemma 5.4 (Appendix D.3 of the full version) use polynomially many oracle calls.

* **Avg ∘ τ_ReLU ∘ Q_xyy (Lemma D.3).** The reduction is from #Set-Cover.
  1. It builds `(n+1)(m+1)` databases `D_{q,r}` and asks the oracle for each
     `Shapley_{q,r}(f, A)`.
  2. By Eq. (9), each answer is `Σ_{j,i} j!(m+r−j)!/(m+r+1)! · Z_{i,j}/(i+q+1)`.
  3. It recovers all the `Z_{i,j}` by inverting the Kronecker product `M ⊗ N` (a factorial
     Hankel matrix and the Hilbert matrix).

  That is a Turing reduction with polynomially many calls, followed by solving a linear
  system.
  - A single answer does not determine `Σ_j Z_{n,j}`. It is one linear form in the
    `(n+1)(m+1)` unknowns `Z_{i,j}`, and its coefficients are rationals of polynomial height.
  - So no post-processing of one call to one `D_{q,r}` can recover the count of set covers.
* **Qnt_q ∘ τ_{>0} ∘ Q_xyy (Lemma D.4).** The paper maps the set-cover game `ν_sc` to the
  database by a utility-preserving bijection. That step is a one-call (even parsimonious)
  step. But the hardness of `Shapley(i, ν_sc)` is imported from [28] (Gilad, Grohe,
  Kimelfeld, Lindner, Standke 2024). That result is FP^#P-hardness under Turing reductions,
  not under one-call reductions. The library does not contain it in any form, so the chain
  has no formalized #P-hard starting point.

The paper itself works with Turing reductions. For example, Section 3: "Proposition 3.2
immediately yields a Turing reduction …".

## 3. Why I could not build a one-call reduction instead

A one-call proof would need a new hardness argument, not found in the paper. I tried to
sketch one and hit three obstacles. None of this was checked in Lean.

1. **Decoding the oracle's answer requires a square root.** The oracle returns
   `Nat.pair (zigzag v.num) v.den` for `v` in lowest terms.
   - Inverting `Nat.pair` uses `Nat.sqrt`, which is not a `PostTerm` operation.
   - The square root could be avoided in one case only: the denominator is known in advance
     and `|v| < 1/2`, or `v` is an integer with a large known offset. Then `c − den²`, or a
     division by a power of two, gives back the numerator.
   - Shapley values carry weights `|C|!(n−|C|−1)!/n!`. Their reduced denominator depends on
     `gcd(numerator, n!·…)`, and that gcd depends on the unknown #P count.
   - To force a known denominator, the constants of the database would have to be multiples
     of numbers like `n!·lcm(…)`. Their binary digits are not definable by an FO(≤)
     interpretation.
   - A simulation of `isqrt` might be possible in principle: with huge powers of two,
     binomial series and digit-packed convolutions. It would be a large development, and I
     did not attempt it.
2. **Mixing of coalition sizes.** For Avg ∘ τ_ReLU, the marginal contribution of `f` is a
   rational function of `|ans(C)|` and of the sum of answer values. That sum is linear in
   the answers present. Using exponentially large constants for the answer values, one call
   can be made to reveal many coefficients at once. But each coefficient is still a sum over
   coalitions weighted by `w_{|C|}` and a function of `|ans(C)|`. I found no construction
   that isolates an unweighted #P-hard count, such as the number of covers, from these
   coefficients.
   - Number-theoretic isolation does not get there either. Taking a remainder modulo a
     prime `q+n+1` isolates the full-coverage terms, but the moduli available are only
     polynomially large, while the counts are exponential.
   - The same weighting problem appears for Qnt, whose utilities lie in `{0, ½, 1}`.
3. **Output constants must be written in binary by FO formulas.** In `Spec.shap`, every
   constant is given by its numerator and denominator bits, laid along the order `le`. An
   FO(≤) interpretation can write only simply patterned numbers, such as powers of two or
   numbers of all ones. It cannot write factorials or general binary arithmetic.

So a proof of `MainStatement` would be a new one-call #P-hardness result for these Shapley
problems. The paper has none, and I do not know whether one exists. It would also need
substantial new library-level arithmetic (an `isqrt` term, packed-digit extraction) and a large
interpretation that writes binary constants.

## 4. Status of the files

* `Problem.lean`, `Spec.lean`, their notes, and the library are untouched.
* `Proof.lean` is untouched and still contains `sorry`, so `scripts/check.sh` will report
  `sorry is used`.
* No auxiliary files were added.
