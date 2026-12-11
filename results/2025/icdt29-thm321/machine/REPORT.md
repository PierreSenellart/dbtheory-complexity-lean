# Report: `MainStatement` (Theorem 3.21 / Corollary 4.12) not proved

`Proof.lean` is unchanged, so `scripts/check.sh` does not pass. I stopped because of the
following.

**What blocks the proof: the paper's proof has an error / gap that I could not repair.**

`MainStatement` requires a PSPACE decider for `Problem.IsYes`. As formalized (Problem.NOTES.md,
item 1), `IsYes` includes "`P` is DOLLA", and DOLLA includes *semantic* local and global
determinism over **all** words of `Σ*` (item 4). The upper bound therefore needs an algorithm
that decides DOLLA membership. The paper supplies one only through Proposition 3.20 / 4.11
(conference / full numbering), which rests on the local-determinism test stated before
Definition 3.18 / 4.9 and on Lemma 3.19 / 4.10 (profiles). Both are incorrect for OLLA programs
as defined in the paper (Definition 3.15 / 4.3, read per rule, as in Problem.NOTES.md item 9).
Two counterexamples below are **checked in Lean**. A correct procedure has to decide
satisfiability of systems of OLLA pattern equations, and these systems contain one-variable
word equations of the form `p·Z = Z·q`. I found no argument for that which I could formalize,
and the paper gives none.

The hardness half has a separate gap (the reduction of Lemma 3.15 does not produce OLLA
programs). I believe that gap can be repaired; a sketch is below.

I do **not** claim that `MainStatement` is false. I expect it is true: deciding DOLLA membership
reduces to polynomially many satisfiability questions for word equations with constants. Factor
constraints `x ⊑ u` can be written as `u = p·x·s`, and `Σ`-membership is a regular constraint.
These questions are in PSPACE by Plandowski's theorem (with regular constraints, by
Diekert–Gutiérrez–Hagenah). Those results are far beyond Mathlib and cslib-frontier, and the
paper does not use them.

## 1. Counterexample to the profile criterion (Lemma 3.19 / 4.10) — checked in Lean

File `report/Lemma410.lean`, checked with `lake env lean report/Lemma410.lean`: no errors, no
`sorry`.

Over `Σ = {0, 1}`:

```
Ans() ← R(u)
ρ :  R(x) ← R(y), x ≐ y·0        (pro_ρ(x) = 0)
χ :  R(x) ← R(y), x ≐ 1·y        (pro_χ(x) = 1)
```

Proved in Lean:
- `wellFormed`: the program is well formed and Boolean.
- `isOlla`: the program is OLLA under the formal definition. Each rule has one equation, so
  "not in both a left and a right OLLA equation" holds per rule. The program is also guarded,
  since it has no `x ≐ x'` equation.
- `not_globallyDet`: the program is **not** globally deterministic. On `w = 10`, both rules
  apply with top tuple `(x, u) = (10, 10)`, using `y = 1` and `y = 0` respectively.

The profiles `0` and `1` are in conflict, so Lemma 3.19 / 4.10 would declare the program
globally deterministic. Its proof assumes that `x = y·a` and `x = b·y'` with `a ≠ b` are
contradictory, but `x = b·…·a` satisfies both.

The prose before the lemma ("depending on whether x is used in left or right OLLA pattern
equations **for rules with this head relation symbol**") suggests that the authors meant the
left/right restriction to apply per relation symbol. Definition 3.15 / 4.3 states it per rule,
and so does the formalization. Even under the per-symbol reading, Section 2's point stands.

## 2. Counterexample to the local-determinism test — checked in Lean

File `report/Conjugacy.lean`, checked with `lake env lean report/Conjugacy.lean`: no errors, no
`sorry`.

```
Ans() ← R(u, u, u)
ρ :  R(X, X₂, X₃) ← R(Y, Y₂, F),  X ≐ a·Y,  X₂ ≐ X,  X₂ ≐ Y₂·b,  Y ≐ X₃,  Y₂ ≐ X₃
```

Proved in Lean, for all letters `a, b`:
- `wellFormed`, `isOlla`: the program is well formed, Boolean and OLLA. The only left OLLA
  equation and the only right OLLA equation share no variable.
- `F_free`: the bottom variable `F` is not a top variable and occurs in no equation.
- `pe_imp`: the equations imply `a·X₃ = X₃·b`.
- `locallyDet`: if `a ≠ b`, the program **is** locally deterministic, because `ρ` never applies.
- `not_locallyDet`: if `a = b = 0`, it is **not** locally deterministic (witness `w = 0`).

No two of the five equations contradict each other (each pair is satisfiable). The paper's
test only discards rules containing "two pattern equations φ₁ and φ₂ that contradict each
other". It then requires every bottom variable to occur in an equation, so for `a ≠ b` it
wrongly reports that the rule is not locally deterministic.

Repairing the test means deciding whether the whole system `pe(ρ)` is satisfiable over a
non-empty word. For global determinism, the same question arises for `pe(ρ) ∧ pe(χ)` with the
top tuples identified. Longer chains of the same shape give `p·Z = Z·q` for arbitrary words
`p, q` (solvable iff `p` and `q` are conjugate). Several such cycles constrain one component,
components interact through the factor and prefix/suffix constraints relative to `u`, and the
alphabet is unbounded (`sigma` is in binary).

A formal PSPACE bound would need either:
- a polynomial small-model theorem for these systems, after which the existential could be
  bounded with `Cslib.Complexity.setOf_exists_mem_PSPACE`; this needs Fine–Wilf-style
  periodicity arguments carried out jointly across components, or
- a verified decision procedure.

I did not find a proof of either that I could carry out. This is the point where I stopped.

## 3. Hardness: the reduction of Lemma 3.15 is not OLLA (gap; repair sketched, not checked)

Corollary 4.12 says that the program built in Lemma 3.15 "is both an OLLA FC-Datalog program and
deterministic". It is not OLLA:
- Its equations `h ≐ aⁱ`, `h' ≐ aⁱ⁺¹` and `cᵢ ≐ a^[c]` have right-hand sides of up to `n`
  letters and no variable. The OLLA forms allow at most one letter, together with a
  bottom/top variable (`h ≐ a` already fails).
- In the initialization rule `Ans() ← C_q0(h, c⃗), h ≐ …, c_j ≐ ♭`, the symbol `C_q0` is not
  mutually recursive with `Ans`. So `bottom = ()`, and the equations constrain variables that
  are neither top nor bottom variables.

**Repair (sketch, not checked in Lean).** Reduce from `Cslib.Complexity.TQBFCNF` (PSPACE-hard
in the library) with `Σ = {0}` and `w = 0`, encoding bits as `ε` (0) and `0` (1).
- Relations `C_q(b₁…bₙ, j₁…jₙ)` hold the assignment bits and scratch slots, one relation for
  each control state `q` of the standard iterative evaluator. The states are: descend to
  level `i`, check clause `k`, return true/false from level `i`.
- Each transition is a rule `C_q(x⃗, s⃗) ← C_q'(y⃗, t⃗)` built only from these equations:
  - bit tests `xᵢ ≐ ε` (bit 0) and `xᵢ ≐ tᵢ·0` (bit 1);
  - copies `yᵢ ≐ xᵢ`;
  - writes `u ≐ yᵢ·0` (bit 0) and `yᵢ ≐ u` (bit 1);
  - `tᵢ ≐ u` for unused scratch slots, and `sᵢ ≐ sᵢ` so that every head variable occurs in
    the body.
- The rule `Ans() ← C_start(u, …, u)` passes `u` directly, so no equation is needed.
- The accepting state has a single exit rule.
- To make every `C_q` mutually recursive, add rules whose bodies contain the contradictory
  pair `u ≐ ε, u ≐ t·0`.

The resulting program has no left OLLA equations. Every bottom variable is fixed by an
equation, and rules with the same head are separated by a `≐ ε` versus `≐ t·0` test on some
bit. That separation holds for every word, which is what the formal (all-words) determinism
requires.

The library has what the hardness half would need: `TQBFCNF_pspaceHard`,
`PSPACEHard.trans`, and `fun_prop` for polynomial-time list constructions, as used in
`GeneralizedGeography.computableInPolyTime_reduce`. It would be a large but routine
development. Without the upper bound it does not give `MainStatement`, so I did not do it.

## 4. Other parts of the upper bound (not attempted)

Apart from Section 2, the upper bound would need two more pieces:
- polynomial-time deciders for the syntactic conditions: well-formedness, letters, linearity,
  OLLA forms, and the left/right condition, which all involve the transitive closure for
  `MutRec`;
- a polynomial-space evaluator for `Accepts` on OLLA programs.

For the evaluator, the natural route is the library's
`Cslib.Reachability.exists_polyBounded_space_savitch` (Savitch with a polynomial-time edge
test), run over goal stacks of depth at most (#relation symbols) × (body size). This handles
non-recursive body atoms; in OLLA rules, the only existential variables in equations are the
fresh `z` of forms (4a)/(4b), which a prefix/suffix test decides.

Neither piece is blocked, but both are large. They are moot without Section 2.

## Files

- `REPORT.md`: this report.
- `report/Lemma410.lean`, `report/Conjugacy.lean`: the Lean-checked counterexamples. They import
  only `Problem` and are not part of the `Run` library. Check them with `lake env lean <file>`.
- `Proof.lean`: unchanged (still `sorry`).
