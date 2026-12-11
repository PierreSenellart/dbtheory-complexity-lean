# Notes on `Problem.lean`

The problem is the model checking problem of FC-Datalog under the combined-complexity view
(Section 2 of the paper and Theorem 3.1). The input is a Boolean FC-Datalog program `P` and
a word `w`. The question is whether `w ∈ L(P)`.

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Letter`, `Word` | terminal symbols `Σ` and words `w ∈ Σ*` (Preliminaries) |
| `Var` | the countably infinite variable set `Ξ`, with `Σ ∩ Ξ = ∅` |
| `PSym`, `Pattern` | patterns `α ∈ (Σ ∪ Ξ)*` |
| `patternVars`, `atomVars` | `Var(α)`, `Var(φ)` (for `x ≐ α` this is `{x} ∪ Var(α)`) |
| `Atom` | FC-Datalog atoms: a pattern equation `x ≐ α` or a relation atom `R(y₁,…,y_ar(R))` with `yᵢ ∈ Ξ` |
| `Rule` | rules `R(x⃗) ← φ₁,…,φ_m` |
| `Program` | Definition 2.1, `P = (u, R, Φ)`, with the distinguished symbol `Ans` |
| `Program.HasArity`, `AtomWF`, `RuleWF`, `IsBooleanProgram` | the syntactic conditions of Definition 2.1: `R` is finite and each symbol has one arity; `Ans ∈ R`; `m ≥ 1`; every head variable occurs in some `Var(φᵢ)`. "Boolean" means `ar(Ans) = 0` |
| `Subst`, `applySubst` | pattern substitutions: homomorphisms that fix terminals. Each is given by its values on variables |
| `IsWSubst` | `w`-substitutions: `θ(u) = w` and `θ(x) ⊑ w` for all `x ∈ Ξ` (full version). `<:+:` is Mathlib's factor (infix) relation |
| `AtomHolds` | `(w, θ) ⊨ φ`. For `x ≐ α`: `θ(x) = θ(α)` and both are factors of `w`. For a relation atom: the tuple is in the current `R` and its entries are factors of `w` |
| `step`, `stage`, `eval` | the incremental "filling up" construction of `⟦P⟧(w)`. All relations start empty. Each round adds `θ(x⃗)` to `R` for every rule and every satisfying `w`-substitution, and rounds repeat until the relations stabilize. `eval` is the content of `Ans` in the union of all stages |
| `Accepts` | `w ∈ L(P)`: `⟦P⟧(w) = {()}` (Accept), i.e. the empty tuple is in `Ans` |
| `Instance` | a pair (program, word). Both are input (combined complexity) |
| `IsYes` | `P` is a Boolean FC-Datalog program and `w ∈ L(P)` |
| `size` | the encoding length of the instance |

## Modeling choices

1. **Encoding of symbols.** Terminals, variables and relation symbols are natural numbers.
   Patterns use a separate constructor for terminals and for variables, so `Σ` and `Ξ` are
   disjoint as the paper requires.
2. **Alphabet.** The paper fixes a finite alphabet `Σ`. Here a letter is any natural number,
   so the alphabet of an instance is the finite set of letters that appear in it. The
   semantics depends only on the letters that actually occur, because variables range over
   factors of `w`. The paper's problem for a fixed `Σ` is the restriction of this one to
   instances whose letters are the codes of the letters of `Σ`. Each letter costs its binary
   length in `size`, which is a constant for a fixed `Σ`.
3. **Relation symbols and arities.** `R` is a list of `(symbol, arity)` pairs. `Ans` is the
   field `ans`. `Φ` is a list of rules; duplicate rules do not change the semantics.
4. **Input conditions moved into `IsYes`.** The paper's input is a *Boolean FC-Datalog
   program*. `Instance` carries raw data only, so an input that is not such a program is a
   no-instance. These conditions are checked by `Program.IsBooleanProgram`:
   - the symbol names in `rels` are distinct, so each symbol has a single arity;
   - `(ans, 0) ∈ rels`, i.e. `Ans ∈ R` and `ar(Ans) = 0`;
   - for every rule, the head symbol is in `R` and the number of head arguments equals its
     arity;
   - for every rule, the body is nonempty (`m ≥ 1`);
   - for every rule, each relation atom in the body uses a symbol of `R` with the right
     number of arguments;
   - for every rule, each head variable occurs in `Var(φᵢ)` for some body atom.
5. **No restriction that `x` does not occur in `α`.** The paper says that, w.l.o.g., in a
   pattern equation `x ≐ α` the variable `x` does not occur in `α`. This is stated as a
   simplifying assumption, not as part of the definition of an atom. So it is not imposed:
   such equations are allowed and get the general semantics.
6. **Universe variable.** `u` is an ordinary variable that every `w`-substitution maps to
   `w`. It may appear anywhere in a rule (head, pattern equations, relation atoms), or
   nowhere (Remark 2.4).
7. **Fixed-point semantics.** In each round, all rules fire at once on the relations of the
   previous round, and the previous contents are kept. The paper's process is described rule
   by rule, but it is monotone, so the stabilized result is the same: the least fixed point.
   It is reached after finitely many rounds because the universe is finite. Acceptance is
   stated as "the empty tuple belongs to `Ans` at some stage", which equals membership in
   the stabilized relation.
8. **Size.** Each natural number `n` (letter, variable, relation symbol, arity) costs
   `bits n = ⌊log₂ n⌋ + 1`, the length of its binary representation (1 for `0`). The size of
   an instance adds these up over all occurrences in the program (universe variable, the
   declarations in `R`, `Ans`, every rule head and argument, every atom and pattern symbol)
   and in the word, plus 1 for each rule and each atom. The paper gives no numbers in unary
   for this problem.
