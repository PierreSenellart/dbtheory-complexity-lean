# Notes on Problem.lean

Target: Theorem 3.5 of the ICDT 2025 paper (Theorem 3.12 of the full version),
expression-complexity part: the model checking problem "given a Boolean FC-Datalog
program P and a word w, is w ∈ L(P)?" restricted to **linear** programs, with the
word `w` fixed (`Param`) and the program `P` as the measured input (`Instance`).
There is one decision problem `IsYes p` for each value `p : Param`.

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Param` (`alphabetSize`, `word`) | The fixed finite terminal alphabet Σ and the input word w ∈ Σ* that defines the universe (Section 2). |
| `Param.w` | The word w, with its letters seen as natural numbers. |
| `Sym` | A symbol of a pattern α ∈ (Σ ∪ Ξ)*: a terminal or a variable. |
| `Atom` | FC-Datalog atom (Section 2): pattern equation `x ≐ α` (x ∈ Ξ, α ∈ (Σ ∪ Ξ)*) or relation atom `R(y₁,…,y_ar(R))` with yᵢ ∈ Ξ. |
| `Rule` | A rule `R(x₁,…,x_ar(R)) ← φ₁,…,φₘ` (Definition 2.1). |
| `Program` / `Instance` | An FC-Datalog program `P = (u, R, Φ)` (Definition 2.1), including the distinguished output symbol Ans. |
| `numSize`, `Sym.size`, `Atom.size`, `Rule.size`, `size` | The usual size of a program's encoding (see below). |
| `patVars`, `Atom.vars` | `Var(α)`; `Var(x ≐ α) = {x} ∪ Var(α)`; `Var(R(y⃗)) = {y₁,…}`. |
| `AtomWF`, `IsBooleanProgram` | The syntactic conditions of Definition 2.1, plus "Boolean" (`ar(Ans) = 0`) and "over Σ". |
| `DependsOn` | The relation `R ⇝ R'`: some rule has head symbol R and R' in its body (Section 3.1). |
| `MutuallyRecursive` | `R ⇝⁺ R'` and `R' ⇝⁺ R` (transitive closure, `Relation.TransGen`). |
| `Atom.IsMutRecWith`, `Rule.IsLinear`, `IsLinear` | Definition 3.2: a rule is linear if at most one atom of its body has a relation symbol that is mutually recursive with the head symbol; P is linear if all its rules are. |
| `applySubst` | The image θ(α) of a pattern under a substitution (homomorphism that fixes terminals). |
| `Derived` | The structure ⟦P⟧(w): the relations obtained by the "filling up" fixed-point process, using w-substitutions and the satisfaction relation `(w, θ) ⊨ φ` of Section 2. |
| `Accepts` | w ∈ L(P) for Boolean P: ⟦P⟧(w) = {()}, i.e. the empty tuple is in Ans. |
| `IsYes` | Yes-instances: P is a Boolean FC-Datalog program over Σ, P is linear, and w ∈ L(P). |

## Modeling choices

1. **Alphabet.** The paper fixes a finite terminal alphabet Σ without naming it. We take
   Σ = {0, …, k−1} and put `k = alphabetSize` into `Param` along with the word
   (`word : List (Fin k)`). So there is one problem for each pair (Σ, w). `k = 0` is allowed;
   then the only word is ε.
2. **Variables and relation symbols** are natural numbers. Ξ = ℕ is countably infinite, as
   the paper requires. Σ and Ξ are kept disjoint by the constructor tags `Sym.term`/`Sym.var`.
3. **Finite sets as lists.** The set of relation symbols R is a list of pairs
   (symbol, arity). The rule set Φ is a list of rules. The body of a rule is a list of atoms
   (the sequence φ₁,…,φₘ). Repeated rules in Φ do not change the semantics.
4. **Restrictions on the input are in `IsYes`, not in `Instance`.** An `Instance` is raw
   data. An input that is not a Boolean FC-Datalog program over Σ, or not a linear one, is a
   no-instance. The conditions checked (`IsBooleanProgram`, `IsLinear`) are:
   - each relation symbol is declared with exactly one arity (`Nodup` on the symbols);
   - Ans is declared, with arity 0 (the program is Boolean);
   - every rule head and every body relation atom uses a declared symbol, with as many
     arguments as its arity;
   - every rule body is nonempty (m ≥ 1);
   - every head variable occurs in `Var(φᵢ)` for some body atom φᵢ;
   - every terminal that occurs in a pattern belongs to Σ (it is `< k`);
   - linearity (Definition 3.2).
5. **The "w.l.o.g." remark of Section 2**, that in a pattern equation `x ≐ α` the variable x
   does not occur in α, is *not* imposed. The paper presents it as a without-loss-of-generality
   simplification, not as part of the syntax, and the semantics is defined for such
   equations as well.
6. **"At most one atom"** in Definition 3.2 is counted by position in the body. If the same
   recursive relation atom is written twice, that counts as two atoms.
7. **Semantics.** The paper defines ⟦P⟧(w) as the result of repeatedly adding all derivable
   tuples, starting from empty relations, until nothing changes. `Derived` is the
   corresponding inductive (least fixed point) definition, so the two define the same
   relations.
   - A w-substitution is a map θ : Ξ → Σ* with θ(u) = w and θ(x) ⊑ w for *every* variable
     x. The full version says this; the conference version only requires it for the
     variables of the rule body, which is equivalent because unused variables can be sent
     to ε.
   - Factor-hood ⊑ is `List.IsInfix` (`<:+:`).
   - The factor conditions in `(w, θ) ⊨ φ` are stated explicitly, even though they follow
     from θ being a w-substitution.
8. **Size.** `size` is the length of a straightforward encoding of the program:
   - each variable, relation symbol, arity and terminal letter counts as the length of its
     binary representation (`numSize n = max 1 (Nat.size n)`);
   - each pattern symbol, atom, rule and the program itself adds one unit for its
     delimiter or tag.

   The paper gives no number in unary in a program. Its only unary number is the space
   bound k of the source problem in Definition 3.14, which is not part of this problem.
