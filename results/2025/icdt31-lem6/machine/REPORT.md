# Report: Lemma 6 (second sentence) cannot be proved — the paper's result is false

**Category: the paper's result itself is false.** The construction of `(π_M, G)` (rules
(17)–(25)) has a flaw in rules (23). For some non-halting 2-counter machines `M`, the query
`(π_M, G)` is first-order rewritable, so it is in AC⁰, and in particular in L. For such an `M`:

* NL-hardness under AC⁰/FO reductions is impossible outright, because NL ⊄ AC⁰ (parity is in
  L ⊆ NL and not in AC⁰).
* NL-hardness under logspace reductions, which is how `MainStatement` is stated, would imply
  NL = L.

So `MainStatement` cannot be proved without proving NL = L, and it is false if NL ≠ L. The
formalization (`Problem.lean`, `Spec.lean`) follows the paper's rules faithfully; the failure is
in the paper's construction, not in the formalization.

`Proof.lean` is unchanged, so `scripts/check.sh` does not pass.

## The flaw

Rules (23) are generated "for each transition Θ(sᵢ, α, β) = (sⱼ, ε₁, ε₂), and for all ε₁, ε₂
when Θ(sᵢ, α, β) is not defined":

    Sᵢ(X) ← ♢*NE₁^{ε₁}(Y) ∧ ♢^α U₁(X, Y)        Sᵢ(X) ← ♢*NE₂^{ε₂}(Y) ∧ ♢^β U₂(X, Y)

The left rule's body tests only the sign `α` of counter 1. It does not test `β`, even though it is
generated once per pair `(α, β)`. So if `Θ(sᵢ, α, β')` is undefined for even one `β'`, the program
contains `Sᵢ(X) ← ♢*NE₁^{ε}(Y) ∧ ♢^α U₁(X, Y)` for every `ε`. The same holds for the right rule
with `α` and `β` swapped.

`NE₁^ε(Y)` is derived for every `ε` other than the actual time difference between an incoming and
an outgoing `U₁` edge of `Y`. So at least two of the three `ε` always fire as soon as `Y` has both
an incoming and an outgoing `U₁` edge. The "state" atom `Sᵢ` is then derived from a purely local
pattern, whatever comes later along the chain.

## Concrete counterexample

`M₀` has one state `s₀`:

* `Θ(s₀, 0, 0) = Θ(s₀, +, 0) = (s₀, +1, 0)`;
* `Θ(s₀, 0, +)` and `Θ(s₀, +, +)` are undefined.

From `(s₀, 0, 0)` it runs `(s₀, 0, 0) → (s₀, 1, 0) → (s₀, 2, 0) → …` forever. So it does not
halt, and its counters stay non-negative: it is a legal value of `Problem.Param`.

**Collapse.** The only recursive rule is (24). Suppose `S₀(x)` is derived at `ℓ` through two steps
of rule (24), `x → y → z`. Then `U₁(x, y)` holds at some `τ₀ ≥ ℓ` and `U₁(y, z)` at some
`τ₁ ≥ ℓ`. So `NE₁^ε(y)` holds at `min(τ₀, τ₁) ≥ ℓ`, for some `ε` chosen by comparing `τ₀` and `τ₁`.
Rule (23, left) for the undefined `Θ(s₀, α, +)` then gives `S₀(x)` directly, with `α = 0` if
`τ₀ = ℓ` and `α = +` otherwise.

So a derivation never needs more than one step of rule (24). Bottom-up evaluation reaches its
fixpoint at stage 5, on every database. `G(d)` at `ℓ` is therefore expressed by a fixed
existential formula over the database: it uses a bounded number of objects and timestamps, with
`<` on timestamps.

**The paper's reduction fails concretely.** Take the graph with arcs `v₀ → v₁ → v₂` and an
isolated target `t = v₃`, so `t` is not reachable from `s = v₀`. The paper's database `D_G` still
entails `G((s, 0))` at time `0`, by the collapse at `(v₀,0) → (v₁,1) → (v₂,2)`.

## What was checked in Lean

`Counterexample.lean` compiles against `Problem.lean` with `lake env lean Counterexample.lean`.
It contains no `sorry`, and its theorems use only `propext`, `Classical.choice` and `Quot.sound`
(they are printed by `#print axioms`). It checks the following:

* `M0`, with `M0_nonneg` and `M0_not_halts`, so that `q0 : Problem.Param` is a legal parameter.
* A generic bottom-up evaluation:
  * `Unf prog D k` is stage `k`;
  * every model contains every stage (`unf_le_model`);
  * a stage closed under one more round is a model, and entailment is membership in it
    (`entails_iff_of_fix`).
* The rules of `piM M0` sort into four syntactic kinds (`kind_all`, by `decide`).
* The collapse lemma (`collapse`), and that stage 5 is a fixpoint (`unf_fix`).
* `entails_iff_unf`: for every `D`, `ℓ`, `P` and `d`, `Entails (piM M0) D ℓ P d ↔ Unf (piM M0) D 5 P ℓ d`.
* `isYes_q0_iff`: the same characterization of `IsYes q0`.
* `isYes_DG`: the paper's database `D_G` for the graph above is a yes-instance, even though `t`
  is not reachable from `s`. So the reduction in the proof of Lemma 6 (ii) maps a no-instance of
  reachability to a yes-instance.

## What is a sketch, not checked in Lean

These steps are standard but were not formalized:

* **The problem for `q0` is in L, and in AC⁰.** `Unf … 5 .G` is a fixed unfolding of the
  finitely many rules of `π_{M₀}`, five levels deep, and it does not depend on `D`. It is a fixed
  positive existential first-order formula. All the time quantifiers that matter range over
  `tem(D)`. A logspace machine can evaluate it by enumerating a constant number of objects and
  timestamps (each `O(log n)` bits) and checking facts in the encoded input. The other conditions
  of `IsYes` (at least two slices, `ℓ ∈ tem(D)`, `d ∈ Δ_D`) are also in logspace.
* **The consequence for `MainStatement`.** Suppose the problem is in L, has a yes-instance
  (`isYes_DG`) and has a no-instance (for example an instance with one slice). Then it is NL-hard
  under logspace many-one reductions if and only if NL = L. So `MainStatement` at `q0` is
  equivalent to NL = L, an open problem.

## Likely repair (not checked)

Make each rule (23) test both signs, for example
`Sᵢ(X) ← ♢*NE₁^{ε₁}(Y) ∧ ♢^α U₁(X, Y) ∧ ♢^β U₂(X, Y′)`, or test both signs on the same successor.
Then a rule (23) fires only for the sign pair actually present at `X`. This changes the paper's
construction, and so the statement fixed in `Problem.lean`.

## What was tried towards the proof

I first planned the paper's reduction: from directed reachability (`Cslib.Complexity.STCON`, which
is NL-complete in the library) to `IsYes q`, via the database `D_G`. The writer would be a
logspace counter program proved correct with `CounterProgram.computableInLogSpace_of_reachesOut`.
For the reverse direction, I set out to build a counter-model.

That counter-model check showed that the rules (23) generated for a different `β` fire on objects
that cannot reach `t`, which led to the counterexample above. One small extra gap in the paper's
`D_G`: when `s = t` and `t` has no outgoing arcs, `G((t, 0))` needs a `U₂` self-loop that the paper
does not add. This one is easy to repair; the flaw in rules (23) is not.
