# REPORT: `MainStatement` (Theorem 4.2, s = 3, r = 2) not proved

**Outcome.** I stopped without proving `theorem main : MainStatement`. `Proof.lean` is unchanged,
with `main` still a `sorry`. `scripts/check.sh` builds everything and then prints
`CHECK FAILED: sorry is used`.

**What blocks the proof.** The paper's proof has a gap that I could not repair. The main gap is
**membership in NP**. The paper calls it "straightforward" but gives no argument, and under
the paper's own definitions it needs a small-solution theorem that the paper does not supply
and that I could not prove. The hardness half (Proposition 7, ⇐ direction) is also only a
sketch, and one of its steps is wrong as written (§2). On top of this, both halves need
Turing-machine-level polynomial-time certificates for the custom encoding `Spec.enc` (§3).

I do **not** claim that `MainStatement` is false, and I found no evidence that it is. Everything
below is argued by hand; none of it was checked in Lean.

## 0. The formalization looks faithful

I looked for a loophole that would make `MainStatement` false as formalized, for example every
instance being a yes-instance. I found none.

- **Each step is determined.** Fix a tree `t`, a root position `ν` and a well-formed
  transformation `ρ`. Then at most one `t'` satisfies `Transforms ρ t t'` with that `ν`:
  - the context is fixed by `SameContext`;
  - every head node is either a fixed label or a variable that occurs in the body
    (`Transformation.WellFormed`);
  - conditions 2(i)/2(ii) then fix the head's labels and subtrees from the body match.

  So from `t` at most `|t|³·2³` trees are reachable in 3 steps with a fixed `Γ`. Two fixed
  transformations cannot explain arbitrary pairs, and `{i | IsYes i}` is not trivial.
- **The ⇒ direction of the reduction works under the formal semantics.** Take a satisfying
  assignment α. Then `Γ = {ρ_α, ρ_swap}` explains every pair:
  - `ρ_swap` is `x(y,z) ⇝ x(z,y)`, where node variables match leaves only;
  - for a clause pair, apply `ρ_α` at the root, then `ρ_swap` at most twice;
  - for the two `T_S` pairs, apply `ρ_swap` once.

## 1. Membership in NP: the main gap

`MainStatement` needs `{i | IsYes i} ∈ NP Spec.enc`, which means:
- a certificate whose length is a polynomial in `|Spec.enc i|`;
- a verifier that is `ComputableInPolyTime` on `encPair Spec.enc encBits`.

The paper says only "Membership in NP is straightforward for these cases" (full-version.txt
l. 335, and l. 832 for another problem). The "straightforward NP algorithm" of Appendix B
(l. 1451) guesses `Γ` and the steps, but **nothing bounds the size of the transformations in
`Γ`**.

**What is bounded.** If `ρ ∈ Γ` is applied as the first step of some derivation, its body
matches injectively in an input tree `tᵢ`, so `|body| ≤ max |tᵢ|`. If `ρ` is applied as the
last step of some derivation, `|head| ≤ max |tᵢ⋆|`. The paper uses only this observation, and
only for `s = 1` (l. 1474–1475).

**What is not bounded.** With `s = 3` and `Γ = {A, B}`, the derivations can be, for instance:
- `A·B·A`, with `B` used only in the middle: nothing bounds `B`'s body or head;
- `A·B` and `A·A·B`, with `A` never last and `B` never first: nothing bounds `A`'s head or
  `B`'s body.

Such solutions can contain arbitrarily large transformations. For example
`A : X ⇝ c^M(X)` and `B : c^L(Y) ⇝ Y` together delete `L − M` nodes labelled `c`, for any `M`.
A large `head(B)` in `A·B·A` can also be thrown away by tree variables of `A`'s body that
`A`'s head does not use.

For fixed `s`, intermediate trees are polynomial *in the size of `Γ`*: they grow by at most a
factor `|head|` per step. But the size of `Γ` is exactly the quantity left unbounded. The
paper's conclusion (l. 909–917) names this phenomenon as the obstacle to membership in NP in
general, says "We conjecture that it is never necessary to construct large intermediate
trees", and leaves membership open. For `s = 3, r = 2` the same question appears, in the form
"are large transformations ever needed?", and the paper does not answer it.

**My repair attempt.** A repair needs a theorem of the form: if some `Γ` works, then some `Γ'`
of size polynomial in the input works. I tried pruning the parts of a large head that later
bodies "see" only through tree variables: subtrees that are deleted, or compared for equality
through a repeated tree variable. Two things broke the argument:
1. One pattern is used across many pairs, with different offsets between the roots of
   consecutive steps. A region that is irrelevant in one pair can be inspected in another.
2. A repeated tree variable compares two *instantiated* pattern regions. These can be equal
   for a particular binding even when the pattern regions differ, for example `Y` against a
   constant subtree. So replacing each pruned pattern region by a fresh constant can break an
   equality the derivation used.

I believe small solutions exist, but I could not prove it, and the paper gives no argument.

## 2. Hardness (Proposition 7, ⇐ direction): a sketch, with one incorrect step

The reduction itself is from 3SAT. The library provides `EUThreeSAT_npComplete` (exactly
three distinct variables per clause), which matches the paper's WLOG assumptions. But the
⇐ direction (a solution set gives a satisfying assignment, Appendix A.2.1.2) is not a proof
that can be formalized as written:

- **Observation 2′ (l. 1152–1172) is wrong as stated.** It argues that `ρ↓` and `ρ↑`, which
  have small heads or small bodies, "both can copy at most three different labels". Tree
  variables copy whole subtrees. Applied at the root of `d(s₁, s₂)`, the transformation
  `x(Y₁,Y₂) ⇝ e(Y₁,Y₂)` (3-node body, 3-node head) copies every label of `s₁` and `s₂`,
  arbitrarily many distinct `a_{C,i}, b_{C,i}`. A sound replacement probably counts the leaves
  `a_{C,i}` that must at some step get a newly created, `e`-labelled parent: each step can do
  this for only a bounded number of them. I did not carry this out in full.
- **Claim 19 (l. 1218–1285)** says "We only provide a rough sketch".
- **The final case analysis (l. 1363)** assumes that `ρ₁` is applied exactly once to each
  clause pair, without ruling out `ρ₁` twice.
- **Freedoms of the semantics that the sketch does not handle:**
  - `ρ₂` written with tree variables also swaps spine nodes, which changes the alignment for
    a later `ρ₁`;
  - fresh labels may appear in intermediate trees;
  - a step may be applied at any root `ν`;
  - a pattern node labelled by a node variable must match a node with the same number of
    children (only tree variables can match any node).

I think these can be repaired, but each needs a rigorous case analysis over the
intermediate trees that the paper does not give.

## 3. Machine-level obligations (effort, not a mathematical obstruction)

Even with §1 and §2 settled on paper, `MainStatement` also needs:

- **A reduction certificate.** The map `f` from 3SAT instances must satisfy
  `ComputableInPolyTime f encEU Spec.enc` (with `encEU` the library's encoding of 3SAT
  instances). `Spec.enc` is a custom prefix code: binary labels in a frame, preorder
  continuation bits, written with `Coding.Budget.fix`. It is not built from the library's
  encodings that `fun_prop`/`polytime` understand, so its certificate would have to be built
  from machine-level combinators.
- **A verifier certificate.** The verifier must parse `Spec.enc` and certificates for `Γ` and
  the derivations. It must check `IsMatch`, `SameContext`, `Transforms` and `ExplainsIn` over
  all positions, as a certified polynomial-time function.

## Where progress stopped

- I read the statement files, their notes, the paper's proof (Theorem 4, Proposition 7,
  Appendix A.2, Appendix B, Conclusion), and the library's `NP`, `NPComplete` and
  `PolyTimeReducible` APIs, its NP-completeness example and its encoding infrastructure.
- I checked that the project builds and that the only failure is the `sorry`.
- I wrote no Lean proof. The first missing piece, the small-solution theorem of §1, is a
  mathematical gap that I could not close. Without it the NP-membership half cannot even be
  stated with a polynomial certificate bound. The hardness half would additionally need the
  rigorous ⇐ argument of §2.
