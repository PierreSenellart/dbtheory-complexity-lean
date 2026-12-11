# Report: `MainStatement` cannot be proved

**Verdict: the paper's result itself is false.** Lemma 6, second sentence ("if M does not
halt, (π_M, G) is NL-hard") fails for the paper's own construction (17)–(25). There is a
2-counter machine `M1` that never halts, and for it the query `(π_{M1}, G)` is first-order
rewritable: it has bounded depth and is in AC⁰ in data complexity. `Problem.lean` reads
rules (17)–(25) faithfully, so `MainStatement`, which quantifies over every non-halting `M`,
inherits the error. `Proof.lean` is unchanged (`main` is still `sorry`), and
`scripts/check.sh` prints `CHECK FAILED: sorry is used`.

What is checked in Lean and what is only a sketch is marked below. The Lean part is in
`Counterexample/Counterexample.lean`. That file is not a build target. Check it with
`lake env lean Counterexample/Counterexample.lean`. It compiles with no `sorry`, and its
results depend only on `propext`, `Classical.choice` and `Quot.sound`.

## The counterexample machine

`M1` has one state `s₀` and the **total** transition function

    Θ(s₀, α, 0) = (s₀, +1, 0),     Θ(s₀, α, +) = (s₀, −1, 0)      (α ∈ {0, +}).

Its computation is `(s₀, m, 0)` at step `m`. So it never halts and its counters stay
non-negative. **Lean:** `run_M1`, `m1_param : M1.CountersNonneg ∧ ¬ M1.Halts`, and
`q1 : Param`.

The second row of Θ is never used, but it is a legitimate part of a machine. Because Θ is
total, the paper's clause "for all ε₁, ε₂ when Θ(sᵢ,α,β) is not defined" plays no role
here.

## Where the construction breaks

The left rule (23), `Sᵢ(X) ← ♢*NE₁^{ε₁}(Y) ∧ ♢^α U₁(X,Y)`, is generated "for each
transition Θ(sᵢ,α,β) = (sⱼ,ε₁,ε₂)". It tests α but never β. For `M1` this gives both

* `S₀(X) ← ♢*NE₁^{+1}(Y) ∧ ♢^α U₁(X,Y)`, from the transitions with β = 0, and
* `S₀(X) ← ♢*NE₁^{−1}(Y) ∧ ♢^α U₁(X,Y)`, from the transitions with β = +.

Rules (19)–(21) derive `NE₁^{ε}(Y)` exactly when the U₁-time difference at `Y` is not ε. So
for any chain `X →U₁ Y →U₁ Z` with both times `≥ ℓ`, one of `NE₁^{+1}(Y)` and
`NE₁^{−1}(Y)` holds from `ℓ` on. That fires (23) and gives `S₀(X)` at `ℓ`. This happens
whatever the timing is, including on chains that correctly encode the computation of `M1`.
**Lean:** `base_of_two`.

As a result, `S₀` never needs more than one application of (24).

## Checked in Lean: the query for `M1` is first-order rewritable

`entails_G_iff (D) (ℓ) (d) : Entails (piM M1) D ℓ .G d ↔ Gc D d ℓ`

Here `Gc` is a fixed first-order condition over the temporal database (EDB atoms, the order
on timestamps, and `ℓ`):

    G(d)@ℓ  ⟺  S(d) ∧ ∃y (U₁(d,y)@ℓ ∧ U₂(d,y)@ℓ)
    S(x)    :=  Base(x) ∨ ∃y (T(x,y)@ℓ ∧ ∃t≥ℓ U₁(x,y)@t ∧ ∃t≥ℓ U₂(x,y)@t ∧ Base(y))

`Base` is the set of violations given by the bodies of (17)–(23). It is EDB-only.

* **⇐:** every model contains the atoms (`model_rv`, `model_ne`, `model_base`, `model_sc`,
  `model_G`).
* **⇒:** the explicit interpretation `Istar` is a model of `π_{M1}` and `D`
  (`istar_model`, a check of all 42 rules of `piM M1`).

## Checked in Lean: the paper's reduction fails on a concrete graph

Take nodes `v₀ = v_s, v₁, v₂, v₃ = v_t`, edges `v₀ → v₁ → v₂`, and n = 3. `v_t` is not
reachable (`not_reach`).

`DG` is the database D_G built exactly as in the proof of Lemma 6(ii), with `a_k = k` and
`b_k = 0`. Even so, `DG_yes : IsYes q1 DG` holds. So
`paper_reduction_fails : ¬ReflTransGen gEdge 0 3 ∧ IsYes q1 DG`.

The derivation that makes it a yes-instance:

1. `U₁((v₀,0),(v₁,1))` at time 0 and `U₁((v₁,1),(v₂,2))` at time 1 give `NE₁^{−1}((v₁,1))`.
2. Rule (23) for `(s₀, 0, +)` then gives `S₀((v₀,0))`.
3. Rule (25) then gives `G((v₀,0))`.

The paper leaves exactly this direction (⇐) "to the reader".

## Sketch (not checked in Lean): why this refutes NL-hardness

1. **In the paper's own setting.** A query whose certain answers are given by a fixed FO(<)
   formula over the temporal database is in AC⁰ for data complexity. NL is not contained in
   AC⁰: PARITY is in L ⊆ NL but not in AC⁰ (Furst–Saxe–Sipser, Ajtai). So `(π_{M1}, G)` is
   not NL-hard under AC⁰/FO reductions, which are the reductions the paper uses (Section 4:
   "modulo reductions computable in AC⁰").
   * The point of Lemma 6 is that a non-halting machine gives a query outside AC⁰, which is
     what makes membership in AC⁰ undecidable. `M1` contradicts exactly that.
2. **For `MainStatement` at `q1`.** By `entails_G_iff`, transported along `Spec`'s
   `FactMap` lemmas, `wellFormed q1 ⊓ problem q1` amounts to two things on a structure:
   * binary and unary arithmetic: `startV`, `timeV`, `nTime` and the ranks `tRank`;
   * a fixed FO formula over `SFact`.

   That is decidable in deterministic logspace. Logspace is closed under the library's
   relativized ordered FO reductions. So `NL.Hard (wellFormed q1 ⊓ problem q1)` would give
   REACH ∈ L, i.e. NL = L. A Lean proof of `MainStatement` would therefore settle NL = L.
3. **Why there is no full Lean refutation.** One would need a separation the library does
   not have. Its lower bounds are Ehrenfeucht–Fraïssé results for FO(≤), such as EVEN and
   PARITY not being FO(≤)-definable. Those do not apply to `problem q1`, which uses binary
   arithmetic and counting through `tRank` and `binNum`.

## Other problems in the proof of Lemma 6(ii)

These do not affect the verdict, but they would have blocked a formal proof even for
machines where (23) does not collapse.

* **The reduction is not first-order.**
  * D_G places the U₁/U₂ atoms of level k at times a_k and b_k, the counter values after k
    steps of M. The map k ↦ (sₖ, aₖ, bₖ) can be computed in logspace.
  * But for a general M it is not FO(≤)-definable. For example, a machine whose counter
    alternates 0, 1, 0, 1, … needs parity of k.
  * The library's NL-hardness is under FO reductions, so the paper's reduction cannot be
    used as written.
* **A corner case.** If v_s = v_t and v_t has no outgoing edge, then v_t is reachable, but
  rule (25) needs `U₂((v_s,0), Y)` at time 0. D_G only gives v_t U₁ self-loops, so G fails.
  This is repairable, for example by also adding a U₂ self-loop at time 0.

## About the formalization

On the point that matters, `Problem.lean` is faithful:

* `rules23` generates both rules of (23) for every `(sᵢ, α, β)`, with the left rule testing
  only α and the right rule only β, as printed in the paper. Problem.NOTES.md, items 3–5,
  describes this.
* `M1` uses a total Θ, so the counterexample also does not depend on the reading of the
  "undefined Θ" clause.

The error is in the paper's construction, not in the formalization.
