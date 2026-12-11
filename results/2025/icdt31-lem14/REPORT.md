# Report: `MainStatement` cannot be proved, because it is false

## Verdict

**The paper's result itself is false** as the paper states it. Lemma 14 fails for connected
datalog^○_lm queries that use a **nullary (0-ary) EDB relation**. The paper allows these
explicitly: "a relational schema Σ is a finite set of relation symbols R with associated arities
m ≥ 0", `paper/full-version.txt` l. 228. Connectedness is defined on the Gaifman graph of the
*variables* (l. 351–354), so a nullary atom does not affect it. `Problem.lean` follows the paper
on both points (`TAtom.args` may be `[]`; `IsConnected` only looks at variables). So
`MainStatement` is false as well, and this is not a formalization artifact.

**The falsity is checked in Lean.** `theorem Counterexample.not_mainStatement : ¬ MainStatement`
is in `Proof/Counterexample/NotMain.lean`. It depends only on `propext`, `Classical.choice` and
`Quot.sound`, and there is no `sorry`. To check it:

```
lake build Proof.Counterexample.NotMain
# then, with a file containing
#   import Proof.Counterexample.NotMain
#   #print axioms Counterexample.not_mainStatement
lake env lean that_file.lean
```

`Proof.lean` itself is unchanged and still contains `sorry`, because `main : MainStatement`
cannot be proved. `scripts/check.sh` therefore does not pass.

## The counterexample

Relation symbols: `G` (IDB, unary), `R` (EDB, binary), `P` (EDB, **nullary**). The program π:

```
r₁ :  G(X) ← R(X, Y) ∧ P()
r₂ :  G(X) ← R(X, Y) ∧ G(Y)
```

The goal is `G`. There are no temporal operators, so this is plain datalog, which is a special
case of datalog^○_lm.

* **It is a legitimate parameter** (`Counterexample.q : Problem.Param`). Arities are consistent
  and rules are safe. Each body has at most one IDB atom, every head is unary, and `G` is an
  IDB. Both bodies are connected: the variables are `X` and `Y`, linked by `R(X, Y)`, and `P()`
  has no variables.
* **It is vertically unbounded** (`Counterexample.verticallyUnbounded`, proved in Lean against
  `Problem.VerticallyUnbounded`). Let `B₁` and `B₂` be the bodies of `r₁` and `r₂`. `B₂` is
  vertical and `B₁` is horizontal (an initialisation body). For each `k`, take
  `w_k = {B₂}^{k+1} {⊥, B₁}`.
  * `w_k` is correct, over Ω, and of height `k + 1`.
  * `D_{w_k}` contains `R(X, Y₁)` and `P()` at time 0, so `D_{w_k}, π, 0 ⊨ G(X)` by `r₁` and
    `w_k ∈ Accept(π, G)`.
  * The only prefix of `w_k` with height `k` is `{B₂}^k`. Its database contains no `P()` atom,
    so the empty enrichment is a model and the prefix is in `NotAccept(π, G)`.
* **Its answering problem is first-order definable.** Here `D, π, ℓ ⊨ G(d)` holds iff
  `∃y R(d, y) ∈ D_ℓ` and `P() ∈ D_ℓ` (`Counterexample.certainAnswer_iff`, for any database). The
  recursive rule `r₂` never helps, because every derivation ends with `r₁`, which needs `P()` at
  the same moment ℓ. On well-formed structures, `Spec.wellFormed q ⊓ Spec.problem q` is
  therefore defined by the single first-order sentence `wfSentence q ⊓ psi`
  (`Counterexample.target_fo`). One step of this uses the fact that `timeIdx` is injective on
  the time points of a finite well-formed structure (`Counterexample.timeIdx_inj`).
* **A first-order definable problem is not LOGSPACE-hard** under the library's reductions
  (`Counterexample.not_mainStatement`). Suppose it were.
  * By `cofinalHard_iff`, EVEN, which is FO(DTC)-definable (`even_dtcDefinable`), would reduce
    to it by some `f : EVEN ≤ʳᶠᵒ[≤] (wellFormed q ⊓ problem q)`.
  * Pulling the sentence back through the relativized interpretation of `f`
    (`RelFOInterpretation.realize_pullRel`) would make EVEN FO(≤)-definable.
  * That contradicts `even_not_foDefinable`.

At the paper's level the same holds without the library: the query is in AC⁰, and under
AC⁰/FO reductions an L-hard problem in AC⁰ would put PARITY ∈ L into AC⁰. That is
unconditionally false.

## Where the paper's argument breaks

* **The definition of vertical unboundedness.** It looks only at *prefixes* of an accepted word.
  A nullary atom contributed by a letter far down the word is a global fact. A *shallow*
  derivation can use it (here `r₁` at `X`) even though no prefix of small height contains it. So
  a query can be vertically unbounded while every certain answer has a derivation of height 0.
* **The proof of Lemma 14 (Appendix D).** The "no" direction of the reduction says: if no
  variable of the expansion `w` is mapped to `p_{|V|−1}`, the homomorphism lands in the
  `ξυ^m` part. With nullary atoms this fails. The `P()` atom of `D_w` can be mapped to the `P()`
  of the copy of `D_{ζγ}` attached at `p`, with no variable mapped there. In the example the
  pumping gives `ξ, υ ∈ {B₂}*` and `ζγ ∋ B₁`. The copy of `D_{ζγ}` always supplies `P()` at time
  0, so `D_G, π, 0 ⊨ G(s₀)` holds whether or not `s` and `p` are connected.

## Possible repairs, and what a proof would then need (not attempted)

Excluding nullary relations would remove the counterexample. So would counting nullary atoms
against connectedness, or requiring every body atom to contain a variable. Under any of these the
lemma is plausibly true. A formal proof would still need:

* **Regularity of `Accept(π, G)`** (Corollary 12, via Lemma 11). The paper only sketches it, using
  |π|-cut models, neighbourhood legality and LTL satisfiability for the infinite timelines, and
  nothing like it is in the library. It is the key ingredient of the pumping step.
* **A relativized ordered FO reduction from an L-complete problem in the library**, such as
  REACHd. The paper reduces from *undirected* reachability, which is not available here. A
  deterministic graph would first have to be turned into a forest, by deleting the out-edge of
  the target, so that the connected-component argument works.
* **A consistent choice of times for the layers of the υ-gadgets.** The paper's
  "`i · width(υ)`" for the X end and "`(i + 1) · width(υ)`" for the Y end are inconsistent unless
  `ℓ_υ = width(υ)`; the per-layer time step must be `ℓ_υ`.

Since `MainStatement` as stated is false, I did not try this.
