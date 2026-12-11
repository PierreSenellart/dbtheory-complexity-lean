# Report: `MainStatement` (Theorem 3.21 / Corollary 4.12, DOLLA FC-Datalog is PSPACE-complete)

**Status: not proved.** `Proof.lean` is unchanged (`main` is still `sorry`), so
`scripts/check.sh` does not print CHECK PASSED. I did not change `Problem.lean`,
`Spec.lean`, their notes, or the library.

## What blocks the proof

**The paper's proof has gaps that I could not repair in Lean.**

* **Hardness:** the paper's construction is not a DOLLA program. I can repair this on
  paper but have not done so in Lean.
* **Membership:** the paper's way of checking whether a program is DOLLA is wrong (both
  counterexamples are checked in Lean). The correct check needs a decision procedure for
  satisfiability of word equations over all words. Neither the paper nor the library
  provides one. In that sense **the library also lacks something**: there is nothing on
  word equations.

On top of this, a full formalization is very large, and I stopped before starting it
(details at the end).

**I do not claim that `MainStatement` is false.** I believe it is true, and I found no
counterexample. Every obstacle below is either a gap in the paper's argument or missing
infrastructure.

## 1. Hardness: the program the paper uses is not OLLA (gap, repairable on paper)

The paper proves Corollary 4.12 (Theorem 3.21 of the conference version) by reusing "the
construction in the proof of Lemma 3.15", saying that it "is both an OLLA FC-Datalog
program and deterministic". That is not true.

* The construction uses equations such as `h ≐ aⁱ`, `h' ≐ aⁱ⁺¹`, `cᵢ ≐ [c]` and
  `cⱼ ≐ ♭`. Their right-hand side contains only letters, and no OLLA form
  (Definition 4.1) has that shape. Lean-checked: `Problem.not_ollaEq_letters` in
  `report/Counterexamples.lean` shows that `¬ P.OllaEq ρ x (ls.map Term.lit)` for every
  nonempty `ls`.
* In the initialization rule `Ans() ← C_{q0}(h, c₁, …, c_k), h ≐ [h0], …`, the symbol
  `Ans` appears in no rule body. So `C_{q0}` is not mutually recursive with `Ans`, and
  `h` and the `cⱼ` are neither top nor bottom variables. Every OLLA equation has a top or
  bottom variable on its left (Lean-checked: `Problem.ollaEq_lhs`). So the equations of
  this rule are not OLLA either, even when `[h0] = ε`.

**Repair (sketch, not checked in Lean).** Take `w = a` (so `Σ = {a}`) and encode a tape
symbol `s` one-hot: bit `(i, t)` is `a` if cell `i` holds `t`, and `ε` otherwise. Use one
relation `C_{q,i}` per state `q` and head position `i`. Its arguments are the bits plus a
variable `e` that is always `ε`. The rules are:

* **Initialization:** `Ans() ← C_{q0,1}(e', b'…)`, `u ≐ e'·a`, `u ≐ b'·a` (for the blank
  bits), and `b' ≐ e'`-style copies for the other bits. These are form 2 and form 3
  equations.
* **Transition**, for `(q, s) → (q', s', d)` at position `i`:
  `C_{q,i}(e, x…) ← C_{q',i+d}(e', y…)` with:
  * `e' ≐ e`;
  * `x_{i,s} ≐ e'·a`, and `x_{i,t} ≐ ε` for `t ≠ s`;
  * `y_{i,s'} ≐ e·a`, and `y_{i,t} ≐ e` for `t ≠ s'`;
  * `y_{j,t} ≐ x_{j,t}` for `j ≠ i`.
* **Acceptance:** `C_{Ω,1}(e, x…) ← e ≐ ε, x_{j,t} ≐ ε / …` (blank tape).
* **Never-firing rules:** `C_{q,i}(e, x…) ← Ans(), u ≐ u·a·z, e ≐ e, x ≐ x` and
  `Ans() ← C_{q,i}(y…), u ≐ u·a·z, y ≐ u`. They are unsatisfiable on every word because
  of the lengths. Their only job is to put all symbols into one strongly connected
  component, so that every body atom is recursive and the bottom variables are the
  intended ones.

This program is:

* **OLLA:** it uses only right and ε equations.
* **Locally deterministic:** every bottom variable occurs in an equation.
* **Globally deterministic on all words:** two rules with the same head read different
  symbols, so some `x_{i,t}` must be `ε` in one rule and nonempty in the other.

Each rule is first-order definable from a `DTMAcceptSpace` instance. Formalizing it means
writing a relativized ordered FO interpretation whose output is a token string in the
format of `Spec.lean`, and proving that this string parses to the intended program. That
is a large but routine piece of work, and I did not do it.

## 2. Membership: checking that a program is DOLLA (error in the paper, gap I could not close)

`Problem.IsYes` makes "`P` is a Boolean DOLLA program over `Σ`" part of the yes-instances
(Problem.NOTES.md, items 1 and 4). Determinism is quantified over **all** words in `Σ*`.
So membership in PSPACE requires deciding local and global determinism.

The paper's proof of the upper bound only says that it "follows directly from
Lemma 3.13", which evaluates a program that is already known to be linear. For checking
that a program is DOLLA, the paper offers Proposition 4.11 (via Lemma 4.10 and profiles),
which claims a polynomial-time test. That test is wrong:

* **Counterexample to Lemma 4.10, "only if" direction** (Lean-checked:
  `Problem.P₁_isDolla`). With `Σ = {a, b}`, `R` of arity 2 and `T` of arity 1, take
  `ρ : R(x₁,x₂) ← R(y,y), x₁ ≐ x₂, x₁ ≐ y a` and
  `χ : R(x₁,x₂) ← R(y,y), T(x₁), x₂ ≐ y b`.
  * The program is **guarded**: `x₁ ≐ x₂` comes with `x₁ ≐ y a`.
  * Its profiles are `(x₁ ↦ a, x₂ ↦ ⊥)` and `(x₁ ↦ ⊥, x₂ ↦ b)`, which are **not in
    conflict**.
  * Yet it is **globally deterministic** for every word: `ρ` forces `θ(x₂)` to end with
    `a`, and `χ` forces it to end with `b`.

  So the profile test wrongly rejects a DOLLA program. The error is that the profiles
  ignore `x ≐ x'` equations, which carry constraints from one top variable to another.
* **Counterexample to the local test of Proposition 4.11** (Lean-checked:
  `Problem.P₂_isDolla`, `Problem.ρ₂_rejected_by_prop_4_11`). Take
  `ρ : R(x,v) ← R(x,x), T(v)`. This rule is DOLLA, but `v` (and also `u`) is a top
  variable that occurs in no pattern equation and is not a bottom variable. The test
  requires every top variable to occur in an equation or among the bottom variables, so
  it rejects the rule. The test is sufficient but not necessary.
* The phrase "rules without contradicting pattern equations" is not made precise. Whether
  a rule's equations can be satisfied depends on the word: for example, `u ≐ ε` only holds
  on `ε`.

**What a correct check needs (sketch, not in Lean).** For an OLLA rule, every bottom
variable that is in `top(ρ)` or occurs in some pattern equation is determined by the top
tuple (cancellation in `x ≐ y a`, `x ≐ a y`, `y ≐ x a`, …). From this, `LocallyDet` holds
iff, for every rule, either every bottom variable is determined in this sense, or `pe(ρ)`
has no solution on any nonempty word over `Σ`. `GloballyDet` holds iff, for every pair of
distinct rules with the same head, `pe(ρ) ∪ pe(χ)` (with the two rules' variables renamed
apart and their top tuples identified) has no solution on any word over `Σ`.

Both conditions therefore come down to **satisfiability over all words** of a system of
one-letter word equations:

* `v = ε`, `v = v'`, `v = v'a`, `v = av'`;
* "`x a` is a prefix (or `a x` a suffix) of `u`";
* "every variable is a factor of `u`".

A system of this kind is a word-equation system: "factor of `u`" is `u = p·x·s`, and the
restriction to letters `< sigma` is harmless, because a morphism that fixes the program's
letters preserves solutions. Satisfiability of word equations is in PSPACE (Plandowski
2004; Jeż's recompression). So the problem should be in PSPACE, and I believe
`MainStatement` is true.

However, neither Mathlib nor the library has any decision procedure for word equations.
The paper's own argument for this step is the flawed one above. I also found no simpler
argument that I could formalize. The natural route is a polynomial small-model property:
if a system is satisfiable at all, it is satisfiable by a word of polynomial length, which
an SO(TC) walk could then guess. That needs a periodicity analysis of cycles in the
equation graph (Fine–Wilf style) together with the prefix and factor constraints. It is a
genuine combinatorial theorem that I could not establish.

## 3. Size of the remaining formalization (for context)

Even with the two gaps above closed on paper, proving `MainStatement` against
`Spec.wellFormed ⊓ Spec.problem` needs all of the following:

* **(a) Parsing in logic.** An SO(TC) specification (`SOTCDefinable`) that reads the
  instance from the token string. Variables and letters are binary digit strings, so
  comparing them needs guessed offset-alignment relations checked inductively in FO.
  Relation symbols and arities are unary runs. This part must be proved correct against
  `Spec.parse`.
* **(b) Syntactic DOLLA conditions.** First-order checks of the syntactic DOLLA conditions
  (linearity and `MutRec` via a step-indexed reachability relation, OLLA forms, `Fresh`,
  `NoLeftRightMix`), plus the semantic determinism decision of §2.
* **(c) Evaluation.** A walk that evaluates the least fixed point of a linear program with
  lower-stratum atoms. This needs a stack of depth at most the number of strata, and
  proofs of soundness and completeness against `Problem.Accepts`. Facts have unbounded
  arity, so they cannot be stored as a fixed-arity relation.
* **(d) Hardness.** The hardness interpretation of §1, together with proofs that its
  output parses to the intended program, that the program is DOLLA, and that it accepts
  exactly when the machine accepts.

I estimate this at tens of thousands of lines, on top of the unproved word-equation
result. I stopped at this point rather than start a formalization I could not complete.

## Files

* `report/Counterexamples.lean`: the Lean-checked facts cited above (`ollaEq_lhs`,
  `not_ollaEq_letters`, `P₁_isDolla`, `P₂_isDolla`, `ρ₂_rejected_by_prop_4_11`). Check it
  with `lake env lean report/Counterexamples.lean`. It compiles without `sorry`, and its
  theorems depend only on `propext` and `Quot.sound`. The file is not part of the `Run`
  library, so `lake build` does not compile it.
