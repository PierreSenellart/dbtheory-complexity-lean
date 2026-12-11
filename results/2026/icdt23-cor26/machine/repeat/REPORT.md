# Report: `MainStatement` (Corollary 26) was not proved

**What blocks the proof:** the paper's proof has an error that I could not repair.

The hardness reduction behind Corollary 26 (Theorem 25 together with Theorem 23) is wrong. It
sends instances where the fact *is* entailed to queries that are *not* in `CQ¬_HT`. Theorem 23
is false in the direction the proof uses ("ded(q) uniformly one-bounded ⇒ q ∈ CQ¬_HT").

I do not claim that Corollary 26 itself is false, and I do not claim that `MainStatement` is
false. I don't know whether `CQ¬_HT` membership is EXPTIME-hard. I found no other proof. The
formalization in `Problem.lean` / `Spec.lean` looks faithful to Definition 3, and none of the
problems below come from the formalization.

`Proof.lean` is unchanged and still contains `sorry`, so `scripts/check.sh` does not pass.

## 1. The paper's argument

Corollary 26 follows from Theorem 25 and Theorem 23 (`q ∈ CQ¬_HT` iff `ded(q)` is uniformly
one-bounded). Theorem 25 reduces fact entailment for a single full tgd (EXPTIME-hard,
Gottlob–Papadimitriou):

* **Input:** a full tgd `t = L → n`, a ground database `D = {d₁,…,d_k}` and a ground atom `a`.
  By Proposition 31, `⟨t, D⟩` can be assumed to derive some atom that needs more than one
  chase step.
* **Output:** the ded `t₂ = d₁ ∧ … ∧ d_k ∧ L → n ∨ a`. At the level of queries, this is the
  query

  `q₂() :- d₁ ∧ … ∧ d_k ∧ L ∧ ¬n ∧ ¬a`.

* **Claim:** `t₂` is one-bounded (so `q₂ ∈ CQ¬_HT`) iff `⟨t, D⟩ ⊨ a`.

## 2. The error: entailed instances are mapped to no-instances

**Claim.** Suppose `⟨t, D⟩ ⊨ a`, with `a ∉ D`, and `a` cannot be derived in one chase step
from `D`: there is no `σ` with `L[σ] ⊆ D` and `n[σ] = a`. Then `q₂ ∉ CQ¬_HT`.

**Witness query.** Take `q₁() :- d₁ ∧ … ∧ d_k ∧ ¬a`. It is ground, so it is safe.

* **`q₁ ⊑ q₂`.** Let `M` be a database with `D ⊆ M` and `a ∉ M`. The chase `chase(D, t)`
  lies inside every `t`-closed superset of `D`, and it contains `a`. So `M` is not closed
  under `t`: there is a ground `σ` with `L[σ] ⊆ M` and `n[σ] ∉ M`. Together with `D ⊆ M` and
  `a ∉ M`, this `σ` makes `q₂` true in `M`.
* **No homomorphism `q₂ ⇝ q₁`.** Such a homomorphism would send `¬n` to the only negated atom
  of `q₁`, which is `¬a`, and `L` into `D`. Then `a` would be derivable from `D` in one step.
* **No contradiction query maps to `q₁`.** Its positive and negated atoms are disjoint,
  because `a ∉ D`.

So Definition 3 fails for `q₂`.

**Why `t₂` is still one-bounded (Definition 20).** For any database `D' ⊇ D`, every model of
`⟨t₂, D'⟩` contains `a`. Either the model contains `a` directly, or it is closed under `t`
and therefore contains `chase(D, t) ∋ a`. And `D' ∪ {a}` is itself a model. So the universal
model set is `{D' ∪ {a}}`, and `a ∈ RHS(t₂)[σ]` for every trigger `σ`. When `D' ⊉ D`, `t₂` is
never triggered. So `t₂` is uniformly one-bounded, as Theorem 25's proof says, but `q₂` is not
in `CQ¬_HT`. Theorem 23 (soundness) is therefore false.

**Where Theorem 23's proof goes wrong.** It says: "since ded(q2) is one-bounded, we do not
need to look for new homomorphisms triggering the ded". Definition 20 only constrains the
*minimal* models. Here the minimal model `D ∪ {a}` is ruled out by the denial for `¬a`, and
the remaining models (closed under `t`) need multi-step chase atoms.

**This cannot be fixed by strengthening Proposition 31.** For the reduction to be correct, an
entailed `a` would always have to be derivable from `D` in at most one step. Checking that is
an NP problem (a homomorphism test). That would put an EXPTIME-hard problem in NP.

**The non-entailed side also gives no-instances.** On the example below with `a = S(3)`, the
query is not in `CQ¬_HT`, as Theorem 25 intends. So the image of the reduction does not
separate the two answers.

## 3. Concrete counterexample, checked in Lean

File: `counterexample/Counterexample.lean`. Check it with
`lake env lean counterexample/Counterexample.lean`. It uses only `propext`,
`Classical.choice` and `Quot.sound`. It imports `Problem` only and states everything with
`Problem.IsYes`, `Contained`, `Hom` and `contradictionQuery`.

The setup:

* **Tgd:** `t : R(x,y) ∧ S(x) → S(y)`.
* **Database:** `D = {S(0), R(0,1), R(1,2)}`, where `0,1,2,3` are constants.
* **Chase:** `D ∪ {S(1), S(2)}`. `S(2)` needs two steps, so Proposition 31's assumption holds.

The two cases:

* **`a = S(2)`, entailed (a yes-instance).** The reduction gives
  `q₂ :- S(0) ∧ R(0,1) ∧ R(1,2) ∧ R(x,y) ∧ S(x) ∧ ¬S(y) ∧ ¬S(2)`.
  `Counterexample.not_yes_entailed : ¬ IsYes (q₂ 2)`, witnessed by
  `q₁ :- S(0) ∧ R(0,1) ∧ R(1,2) ∧ ¬S(2)`.
* **`a = S(3)`, not entailed (a no-instance).**
  `Counterexample.not_yes_not_entailed : ¬ IsYes (q₂ 3)`, witnessed by
  `q₁' :- S(0) ∧ R(0,1) ∧ R(1,2) ∧ ¬S(2) ∧ ¬S(3)`.

The general claim in §2 and the one-boundedness of `t₂` are a sketch, not checked in Lean.
Definition 20 is not formalized here.

## 4. Why I did not attempt another proof

* **No correct reduction is known to me.** A proof of `MainStatement` needs a correct
  polynomial-time reduction from an EXP-hard problem. As §2 shows, the paper does not supply
  one. Finding one is an open research question as far as I can tell.
* **My own attempts did not work.** I looked at `q₂` of the form `D ∧ L ∧ ¬n ∧ ¬e`, with
  ground "escape" atoms `e`. Membership for such queries reduces to one-boundedness of the
  tgd on supersets of `D`. That has polynomial-size witnesses (Σ₂ᴾ-style, like Theorem 29),
  so it cannot give EXPTIME-hardness unless EXP ⊆ Π₂ᴾ.
* **The library has no usable source problem.** It has nothing on Datalog, tgds or the chase.
  Its only EXP-hard problems are bounded halting and bounded termination of Turing machines
  (`CslibFrontier/Computability/Complexity/Problems/BoundedHalting.lean`). Even a correct
  reduction would mean a full generic Turing-machine simulation inside query containment,
  implemented as a polynomial-time machine in the library's framework.

## Files

* `REPORT.md`: this report.
* `counterexample/Counterexample.lean`: the Lean check of §3. It is not part of the Lake
  library and is not imported by `Proof.lean`.
* `Proof.lean`: unchanged.
* `Problem.lean`, `Spec.lean`, the notes and the library: not modified.
