# Report: `MainStatement` (Corollary 26) was not proved

**What blocks the proof: the paper's proof has an error I could not repair.** Corollary 26 is
derived from Theorem 25 ("uniform one-boundedness of full-deds is EXPTIME-hard") and
Theorem 23 ("`q ∈ CQ¬_HT` iff `ded(q)` is uniformly one-bounded"). The soundness direction of
Theorem 23 (one-bounded ⇒ `CQ¬_HT`) is false for deds, and the paper's reduction fails exactly
there. It maps yes-instances of the source problem to queries outside `CQ¬_HT`. I have a
concrete counterexample, checked in Lean against the definitions of `Problem.lean`
(`report/Counterexample.lean`). I do not claim that Corollary 26 is false. Whether `CQ¬_HT`
membership is EXPTIME-hard is still open as far as I can tell. `MainStatement` itself looks like
a faithful formalisation of the corollary. I found no fault in `Problem.lean` or `Spec.lean`.

`Proof.lean` is left unchanged (still `sorry`), so `scripts/check.sh` does not pass.

## The paper's argument

Section 6.1 and Appendix A (proof of Theorem 25) take an instance `⟨t, D, a⟩` of full-tgd fact
entailment (sirup combined complexity, EXPTIME-hard by Gottlob–Papadimitriou). They build the
full-ded

    t₂ = d₁ ∧ … ∧ d_|D| ∧ LHS(t) → RHS(t) ∨ a

and claim that `t₂` is uniformly one-bounded iff `⟨t, D⟩ ⊨ a`. Corollary 26 then follows by
Theorem 23, applied to the query `q₂` with `ded(q₂) = t₂`:

    q₂() :- d₁ ∧ … ∧ d_|D| ∧ LHS(t) ∧ ¬RHS(t) ∧ ¬a.

## Counterexample (checked in Lean)

Take predicate `P` (name `0`), constants `A, B, C, D` (`0..3`) and variables `x, y, z`.

* `t : P(x,y) ∧ P(y,z) → P(x,z)`
* `D = {P(A,B), P(B,C), P(C,D)}`
* `a = P(A,D)`

Then:

1. **`⟨t, D⟩ ⊨ a`** (`entailed`). Every database that contains `D` and satisfies `t` contains
   `P(A,D)`. This is a yes-instance of the source problem.
2. **`t₂` is uniformly one-bounded, as the paper argues.** Every model of `t₂` that contains `D`
   contains `a` (`t2_models_contain_a`), and `D' ∪ {a}` is always a model
   (`t2_insert_a_model`). So for `D' ⊇ D` the only minimal model is `D' ∪ {a}`, and its only new
   atom `a` lies in `RHS(t₂)[σ]` for every trigger `σ`. For `D' ⊉ D`, `t₂` never fires. The
   paper's own proof of Theorem 25 reaches the same conclusion. Definition 20 is applied here as
   "every atom of `M \ D'`", the reading that matches the tgd definition in Section 2. Read
   literally, "every atom of `M`" would require the atoms of `D'` to come out of a chase step
   too, and almost nothing would be one-bounded.
3. **Yet `q₂ ∉ CQ¬_HT`** (`q2_not_InCQHT`, Lean, standard axioms only). Here
   `q₂() :- P(A,B) ∧ P(B,C) ∧ P(C,D) ∧ P(x,y) ∧ P(y,z) ∧ ¬P(x,z) ∧ ¬P(A,D)` (safe, `q2_safe`).
   The witness is `q₁() :- P(A,B) ∧ P(B,C) ∧ P(C,D) ∧ ¬P(A,D)` (safe, `q1_safe`):
   * `q₁ ⊑ q₂` (`contained`). If `P(A,C)` is in the database, use `x,y,z ↦ A,C,D`. Otherwise
     use `x,y,z ↦ A,B,C`.
   * There is no homomorphism `q₂ ⇝ q₁` (`not_hom`). `¬P(x,z)` must go to `¬P(A,D)`, which
     forces `y ↦ B`, and then `P(B,D)` is not an atom of `q₁`.
   * `q₁` contains no contradiction `P(x) ∧ ¬P(x)` (`no_contradiction`).

So `t₂` is one-bounded while `q₂ ∉ CQ¬_HT`. This refutes Theorem 23 (soundness direction).
It also shows the reduction of Theorem 25 / Corollary 26 sends a yes-instance
(`⟨t,D⟩ ⊨ a`) to a query outside `CQ¬_HT`.

To re-check: `lake build Problem && lake env lean report/Counterexample.lean`. It prints only the
`#print axioms` lines, each with `[propext, Classical.choice, Quot.sound]`.

## Where the paper's proof goes wrong (sketch, not in Lean)

In the soundness proof of Theorem 23 (Appendix A), the models are built by picking one RHS atom
for each homomorphism from `LHS(ded(q₂))` into `freeze(q₁)`. The proof claims that, "since
`ded(q₂)` is one-bounded, we do not need to look for new homomorphisms triggering the ded". That
is not true for deds. Definition 20 only constrains the *minimal* models. A branch of the chase
that is not minimal can still create new triggers. In the example, choosing `P(x,z)` for both
initial triggers gives `D ∪ {P(A,C), P(B,D)}`. That set violates `t₂` through
`x,y,z ↦ A,C,D`, and every completion of it contains `P(A,D)`. So the "partial models" the proof
builds need not be models. For tgds (one negated atom) there is only one branch and the argument
holds, so Corollary 24 and the `CQ1¬_HT` results are not affected by this flaw.

More generally (sketch): suppose `a ∉ D`, `⟨t,D⟩ ⊨ a`, and `a` cannot be derived in one step.
Then the same argument shows that `q₁ = D ∧ ¬a` witnesses `q₂ ∉ CQ¬_HT`. Now suppose
`⟨t,D⟩ ⊭ a`, with the Proposition 31 preprocessing giving some `b ∈ chase(t,D)` that one step
cannot derive. Then `q₁ = D ∧ ¬a ∧ ¬b` witnesses `q₂ ∉ CQ¬_HT`. So the reduction's answer is
driven by whether `a` can be derived in a single step, which is an NP question, not by
entailment. Simple fixes of this construction therefore do not work.

## Why I did not attempt a different proof

* A correct proof of Corollary 26 would need a new EXPTIME-hardness argument for the actual
  problem, which is not one-boundedness in the paper's sense for deds. I don't know of one; this
  would be research, not a repair.
* Even with a correct reduction, the library's only EXPTIME-hard problem is `ATMAcceptSpace`
  (bounded-space alternating Turing machines), besides `EXPTIME_hard_of_solfpDefinable`. The
  library has nothing on sirup or Datalog combined complexity. That hardness (Gottlob and
  Papadimitriou 2003) would first have to be built as an ordered, relativised first-order
  reduction into the binary-name query encoding of `Spec.lean`. That is a very large
  formalisation in its own right. It is a secondary obstacle: it would only matter once a correct
  paper-level reduction exists.
