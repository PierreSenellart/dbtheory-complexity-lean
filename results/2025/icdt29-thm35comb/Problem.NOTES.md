# Notes on `Problem.lean`

The problem formalized is the model checking problem of the paper ("given a Boolean
FC-Datalog program P and a word w, is w ∈ L(P)?", end of Section 2), restricted to linear
programs (Definition 3.2 of the published version / Definition 3.4 of the full version), in
the combined-complexity setting: both the program and the word are part of the input
(Theorem 3.5 of the published version, Theorem 3.12 of the full version).

## Correspondence between definitions

| Lean | Paper |
|---|---|
| `Word` (`List ℕ`) | words `w ∈ Σ*` (Section 2); terminals are encoded as natural numbers |
| `Sym`, `Pattern` | patterns `α ∈ (Σ ∪ Ξ)*`; variables of `Ξ` are encoded as natural numbers |
| `Atom.eq x α` | pattern equation `x ≐ α` with `x ∈ Ξ` |
| `Atom.rel R ys` | relation atom `R(y₁,…,y_ar(R))` with `yᵢ ∈ Ξ` |
| `patternVars`, `Atom.vars` | `Var(α)`, and `Var(φ)` (`{x} ∪ Var(α)` for a pattern equation, `{y₁,…,yₖ}` for a relation atom) |
| `Rule` | rule `R(x₁,…,x_ar(R)) ← φ₁,…,φₘ` |
| `Rule.bodyVars` | `V := ⋃ᵢ Var(φᵢ)` |
| `Program` | `P = (u, R, Φ)` (Definition 2.1): `univ` = `u`, `relations` = `R` with arities (pairs `(R, ar(R))`), `ans` = the symbol `Ans`, `rules` = `Φ` |
| `Program.HasArity`, `Rule.WellFormed`, `Program.WellFormedBoolean` | the syntactic conditions of Definition 2.1 (`Ans ∈ R`; each symbol has one arity; heads use a symbol of `R` with the right number of arguments; `m ≥ 1`; every head variable occurs in some `Var(φᵢ)`; relation atoms use symbols of `R` with `ar(R)` arguments) plus Booleanness `ar(Ans) = 0` |
| `Program.Calls` | the relation `R → R'` ("some rule has head symbol `R` and `R'` appears in its body") |
| `Relation.TransGen P.Calls` | its transitive closure `→⁺` |
| `Program.MutuallyRecursive` | `R →⁺ R'` and `R' →⁺ R` |
| `Program.RuleLinear`, `Program.Linear` | Definition 3.2 / 3.4 (linear rule, linear program) |
| `applySubst` | the image `θ(α)` of a pattern under a substitution (terminals fixed, homomorphism) |
| `Derives P w R t` | `t ∈ R` in the structure `⟦P⟧(w)` obtained by the "filling up" fixed-point semantics |
| `Accepts` | `w ∈ L(P)`, i.e. `⟦P⟧(w) = {()}` for a Boolean program |
| `Instance` | an input pair `(P, w)` |
| `IsYes` | `P` is a Boolean linear FC-Datalog program and `w ∈ L(P)` |
| `size` | encoding length of `(P, w)` |

## Modeling choices

1. **Input restrictions in `IsYes`.** `Instance` carries data only. The conditions that
   the input is a well-formed Boolean FC-Datalog program (`Program.WellFormedBoolean`) and
   that it is linear (`Program.Linear`) are conjuncts of `IsYes`. An input that violates them
   is a no-instance.
2. **Encoding of symbols.** Terminals, variables and relation symbols are natural numbers.
   The output symbol `Ans` and the universe variable `u` are given explicitly in the program
   (`ans`, `univ`). The paper calls the output symbol `Ans`.
3. **Alphabet.** The paper fixes a finite terminal alphabet `Σ` but does not say whether it is
   part of the input. Here terminals are arbitrary natural numbers, so the alphabet is in
   effect the finite set of terminals that occur in the instance. This does not change
   semantics. A pattern that contains a terminal not occurring in `w` can never be mapped to
   a factor of `w`, so a larger alphabet has no effect. Each terminal counts toward `size`
   with the binary length of its code.
4. **Fixed-point semantics.** The paper defines `⟦P⟧(w)` by starting from empty relations
   and adding, for every rule and every `w`-substitution satisfying its body, the head tuple,
   until the relations stabilize. `Derives` is the inductive (least-fixed-point) definition
   of the same relations. A tuple is in `R` iff it is produced by some rule with head symbol
   `R` and some `w`-substitution `θ` such that:
   - `θ(u) = w` and `θ(x) ⊑ w` for every `x ∈ V`;
   - every pattern equation `x ≐ α` of the body holds, i.e. `θ(x) = θ(α)` and both are
     factors of `w`;
   - for every relation atom `R'(y⃗)` of the body, `θ(y⃗)` is already in `R'` and every
     `θ(yᵢ)` is a factor of `w`.

   A substitution is represented by its values on variables (`ℕ → Word`), since it is a
   homomorphism that fixes terminals. Under a `w`-substitution, the variables in `V` are
   mapped to factors of `w`, which are terminal words.
5. **Pattern equations with `x ∈ Var(α)`.** The paper says that w.l.o.g. one may assume that
   in `x ≐ α` the variable `x` does not occur in `α`. This is a w.l.o.g. assumption and not
   part of the definition, so such atoms are allowed, with their literal semantics.
6. **Bodies and rule sets as lists.** `Φ` is a finite set and a body is a sequence
   `φ₁,…,φₘ`. Both are represented as lists. Repeated rules have no effect on the
   semantics. For linearity, "at most one atom in the body" counts body positions. A body
   that lists the same mutually recursive relation atom twice therefore counts as having two
   such atoms.
7. **Head arguments.** Head arguments are variables (as in Definition 2.1), and repetitions
   are allowed. The constant arguments that appear informally in some proofs of the paper
   (e.g. `Q₀(ε,…,ε)`) are not part of the syntax of Definition 2.1. They are expressible
   with extra pattern equations.
8. **Relation symbols without rules, unused declarations.** `relations` may declare symbols
   that are never used. Their arities must still be unique (the first components of
   `relations` are pairwise distinct).
9. **Size.** `numSize n = ⌊log₂ n⌋ + 1` is the binary length of `n`. `size` is the sum, over
   every number in the instance, of its binary length, plus one per symbol/atom/rule
   constructor (and one for the instance). This includes every terminal and variable of
   every pattern, the variables and symbols of relation atoms and heads, the declared
   `(symbol, arity)` pairs, `u`, `Ans`, and every letter of `w`. This is the standard length
   of a reasonable encoding of `(P, w)`. In particular the word contributes at least `|w|`,
   and the program at least its number of symbols.
