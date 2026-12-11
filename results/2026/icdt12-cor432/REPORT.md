# Report: Corollary 4.3 (2), `MainStatement` — stopped, not proved

## Verdict

I stopped without proving `MainStatement`. Of the listed causes, the one that applies is
**the library lacks something**. It lacks much more than one missing lemma, so the practical
result is that I am **stuck because of scale**, not because of a mathematical obstacle.

* I believe `MainStatement` is **true as formalized**. I found no counterexample, and I give
  sketches of both directions below.
* I believe the paper's result is true.
* The paper does not really give a proof of item 2 itself. Its proof is "Theorems 4.1 and
  4.2, together with known results [1, 51, 35, 53]", plus Appendix A for the EXP-hardness of
  `dbSAT^Datalog`. The two complexity facts that do all the work are cited:
  - EXP membership of (semi-positive) Datalog satisfiability;
  - EXP-hardness of Datalog evaluation over a fixed 2-element instance (Prop. A.2, cited
    from [26]).
* The DescriptiveComplexity library contains none of this. It has no Datalog syntax or
  semantics, no Datalog complexity results, and no tools for reading the binary-encoded word
  structures that `Spec` uses.

`Proof.lean` is unchanged and still contains `sorry`, so `scripts/check.sh` does not pass.

## What was checked in Lean

`Proof/DbSat.lean` is not imported by `Proof.lean`, so the build does not see it. Checked with
`lake env lean Proof/DbSat.lean`, it compiles with no `sorry`. Its theorems depend only on
`propext`, `Classical.choice` and `Quot.sound`.

* `Problem.isYes_iff_sat` is the part of the proof the paper actually carries out
  (Theorems 4.1/4.2). It says `IsYes q x` holds iff the input is well formed and some finite
  set `J` of well-formed facts satisfies `InAnswer x.query J x.tuple`. So `MA_dec` is
  satisfiability with the tuple fixed. The repair is `(J \ I, I \ J)`.
* `Problem.empty_schema_yes` shows that with `Σ = []` there are still safe Datalog programs.
  The example is `ans(x) :- x = 0`, which is a yes-instance. The formalization counts
  equality atoms as positive literals that cover variables (Problem.NOTES.md, item 5). So
  the paper's remark in the proof of Thm A.3, "otherwise, no safe programs can be written",
  does not hold here. This does not make the statement false (see the hardness sketch), but
  the case `Σ = []` needs its own argument, because `MainStatement` quantifies over every
  `Σ`.

## Why I believe `MainStatement` is true (sketches, not checked in Lean)

**Hardness, for every `Σ` and both languages.**
1. Start from Datalog evaluation over the fixed instance `{R(0,1)}`. Its EXP-hardness is
   Prop. A.2 (cited) and is the standard simulation of alternating polynomial-space
   machines.
2. Replace the EDB `R` by an IDB symbol defined by the rule `R'(x,y) :- x = 0, y = 1`.
3. The resulting program has no EDB atoms, so its answer does not depend on the instance.
   Hence `IsYes ⟺ well-formed ∧ a ∈ Q(∅)`.
4. This works for every `Σ`, including `Σ = []`, and the program is plain Datalog, so it is
   also sp-Datalog.

This route is simpler than the paper's Theorem A.3.

**Membership.** Use `isYes_iff_sat`. For plain Datalog, monotonicity shows it is enough to
evaluate the program on all facts over the active domain plus a few fresh constants. For
sp-Datalog (negated EDB atoms and `≠`), the paper only cites [35]. One way to get EXP is a
least fixpoint over "types" of IDB goals `S(x₁…x_k)`. A type records:
- the equality partition of the head positions, and which positions are bound to constants;
- the `≠` constraints among visible terms;
- the positive and negative EDB atoms over the head positions and the program's constants.

Atoms on internal variables of different subtrees can never clash. Because `Σ` is fixed (so
EDB arities are bounded), there are `2^poly(n)` types. The fixpoint therefore runs in
exponential time.

## What a Lean proof would need, and where I stopped

I did not attempt the main construction. After surveying the library, I judged it beyond
reach in this setting. For scale: the library's own `APSPACE = EXPTIME` development
(`Exponential/Game*`, `Problems/MachineAltSpace*`) is about 11.6k lines.

1. **Membership (`SOLFPDefinable`).** A least-fixpoint definition over an exponential
   expansion of the *word structure*, together with a proof that it agrees with
   `Spec.parse` and `Problem.Derives`. The definition must:
   - parse chunks;
   - compare binary-coded names between segments (FO(≤) cannot do this; it needs a
     fixpoint);
   - check every clause of `Program.WellFormed`;
   - run the type-based satisfiability fixpoint for sp-Datalog.

   The correctness proof covers assignments `ν : ℕ → ℕ` over all of `Dom`, including
   variables bound only by `x = x`. The other option, an FO reduction to `ATMAcceptSpace`,
   would mean writing and verifying an alternating machine that parses the encoding and runs
   the same algorithm.
2. **Hardness.** An ordered, relativized FO interpretation from `ATMAcceptSpace` (or any
   SO(LFP) problem) into word structures. Its output must be isomorphic to
   `wordStr (ser g x)` for a Datalog program `x` that simulates the machine. Variable names
   must be written in binary inside the word; names `2^i` written as `i` copies of `b0`
   followed by `b1` work in FO(≤). On top of this, it needs:
   - a proof that `parse` reads that word back as the intended program;
   - a proof that the program is `WellFormed`;
   - a proof that `Derives` matches the least fixpoint `AltAcceptsSpace`.

None of these pieces exist in the library, and each is a large development on its own. I
stopped after the survey and the two lemmas above.
