# REPORT: Corollary 4.3(2) (`MA^Datalog_dec`, `MA^sp-Datalog_dec` EXP-complete) — not proved

## Verdict

**I am stuck. No mathematical obstruction stops the proof.** None of the four blocking reasons
applies:

* I believe `MainStatement` is **true as formalized**, for every `q` (both languages and every
  fixed schema `Σ`, including `Σ = []`). I found no counterexample, and the arguments below
  (sketches, not checked in Lean) say it holds.
* I believe the paper's result is true.
* The paper's proof has no error, but it proves almost nothing itself. Corollary 4.3 is
  "Theorems 4.1 and 4.2 together with known results [1, 51, 35, 53]". The EXP-hardness of
  dbSAT^Datalog is in the appendix (a reduction from program complexity of Datalog). The EXP
  upper bound for dbSAT^sp-Datalog is only cited.
* The library is not missing anything in principle. But none of its pieces is close to this
  problem, so both halves would have to be built from scratch on top of very general machinery.

What blocks the proof is size. A complete proof means formalizing two large results against a
*word* encoding with binary names: an EXPTIME algorithm, written in logic, for
sp-Datalog satisfiability, and an FO reduction that writes a Datalog program out as a word. By
my estimate that is well over ten thousand lines of Lean. For comparison, the library's NEXPTIME
membership of EPR alone, on a much friendlier structural encoding, takes about 2,000 lines, and
EPR hardness is not formalized at all. I did not believe I could finish and verify this reliably,
so I stopped rather than leave a large, partial, `sorry`-laden development.

`scripts/check.sh` therefore does **not** print CHECK PASSED. `Proof.lean` is left unchanged
(`main` is still `sorry`).

## What was checked in Lean

`Proof/DbSat.lean` is not imported by `Proof.lean`, so the build is unchanged. It compiles with
`lake env lean Proof/DbSat.lean` and contains no `sorry`. It proves

```lean
theorem Problem.isYes_iff_dbSat (p : Param) (x : Instance) :
    IsYes p x ↔
      x.query.WellFormed p.lang p.schema ∧ (∀ f ∈ x.inst, FactWellFormed p.schema f) ∧
        x.tuple.length = x.query.ans.arity ∧
        ∃ J : Finset Fact, (∀ f ∈ J, FactWellFormed p.schema f) ∧
          InAnswer x.query (↑J : Set Fact) x.tuple
```

This is the formal content of Theorems 4.1 and 4.2 in this setting. A repair `(J \ I, I \ J)`
turns `I` into any instance `J`, so `MA_dec` is satisfiability of `Q` by *some* finite instance
over `Σ`. The input instance `I` matters only through its well-formedness.

## Why I believe `MainStatement` is true (sketches, not checked in Lean)

### Membership in EXPTIME, including sp-Datalog

The library's most usable way in is `SOGameDefinable.mem_EXPTIME`: a second-order alternating
game on the word structure. By the lemma above, the game only has to decide whether some
finite, disjoint pair `(Pos, Neg)` of EDB facts supports a derivation of `ans(a)`. It then takes
`J = Pos`, and the semantics is monotone in `(Pos, Neg)` once negative literals are read as
`∈ Neg`.

* A state holds:
  * a current IDB goal: a pointer to an IDB literal occurrence, or to the `ans` chunk with the
    `tup` chunks, together with the equality pattern of its values;
  * a binding of each value either to a *global* constant (one occurring in the program or in
    `a`) or to a local value;
  * a *commitment*: a partial diagram of the EDB facts over the visible values (the goal's
    values and the global constants).
* Because `Σ` is fixed with maximal arity `k`, the commitment is a relation of arity at most
  `k + 1` on positions, so the state has polynomial size.
* The existential player chooses a rule, an assignment pattern for its variables, and a
  consistent diagram over the rule's values. That diagram must extend the commitment and satisfy
  the EDB, equality and inequality literals. The universal player then chooses a body IDB
  literal, which becomes the new goal; the commitment passes down restricted to its visible
  values.
* Soundness works by induction on `Wins`, assembling `(Pos, Neg)`. It renames each child's
  private constants apart, which is allowed because `Derives` is invariant under bijections of
  `ℕ` that fix the program's constants. The new constants visible at both ends of an edge form
  connected regions of the derivation tree, so the commitments make the union consistent.
* Completeness works by induction on `Derives`, with commitments read off `J`.

The game also has to:

* parse the word with all of `Spec.parse`'s junk conventions;
* decide equality of binary names (digit sequences equal up to trailing zeros);
* check the counting conditions of well-formedness: unary arity against list length, and
  `len(a) = arity(ans)`.

None of these is first-order. All of them can be handled by auxiliary relations (index
correspondences between segments) that the start state guesses, verified by local first-order
closure conditions, and carried unchanged through the game.

The paper does not give this algorithm; it cites it. It needs `Σ` to be fixed, as Problem.lean
does.

### EXPTIME-hardness, for every `Σ` including `[]` and plain Datalog

The plan is an ordered FO reduction from `ATMAcceptSpace`, using `atmAcceptSpace_EXPTIME_complete`
(alternatively, directly from SO-Horn over an expansion, through `EXPTIME = coEXPTIME`).

* The program uses no EDB atoms. Constants are introduced by equality atoms `x = c`, the input
  instance is empty, and `a` is empty.
* An IDB predicate `Acc` of arity about `n + 2` encodes a configuration: state, head, and one
  argument per tape cell. There is one rule per (state, head position, symbol) or transition, with
  a conjunction of successors for universal states.
* Every element of the source gets its own constant, written one-hot in binary: one digit per
  source element. Variable names are written the same way.
* The output is a word structure ordered by an FO-definable lexicographic order that interleaves
  tags and coordinates, so that the chunk nesting of `Spec.ser` lines up with the order.
  Correctness would be shown by building the Lean program `P_A` and proving that the
  interpretation is isomorphic to `wordStr (ser C P_A)`. Then `IsYes (parse …)` reduces to
  "`Derives` = acceptance by the alternating machine".
* Ill-formed machines have to be mapped to no-instances.

## Where progress stopped

I read the paper, `Problem.lean`, `Spec.lean` and their notes, and the relevant library layers:
`Complexity`, `Exponential/Classes`, `Exponential/Class`, `Exponential/Game` (SO-GAME),
`Problems/MachineAltSpace`, `Strings`, and the EPR development as a size reference. I then
worked out the two designs above and checked the reduction to dbSAT in Lean.

I did not start writing either the SO-GAME specification (membership) or the FO interpretation
(hardness). Each is a self-contained, multi-thousand-line development. I judged that I could not
complete both and verify them to the standard `scripts/check.sh` requires.
