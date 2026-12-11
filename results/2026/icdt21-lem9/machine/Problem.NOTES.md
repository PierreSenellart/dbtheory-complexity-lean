# Notes on `Problem.lean`

The problem is the one in Lemma 9 of Gottlob, Manna, Pieris and Ricioppo, ICDT 2026:
**satisfiability of CCQ=**. The input is a conditional conjunctive query with equality
`Q = {ū | Φ}` over a schema `S`. The question is whether `Q` is *satisfiable*, i.e. whether
"there is a database D such that Q(D) ≠ ∅" (Section 4.1, just before Lemma 9).

## Correspondence with the paper

| Lean declaration | Paper |
|---|---|
| `Term` | Terms of the paper that may occur in queries: constants of `C` and variables of `V` (Sec. 2, "Basic Vocabularies"). Nulls and functional terms cannot occur in queries, so they are left out. |
| `Atom` | Relational atom `R(t̄)` (Sec. 2, "Relational Atoms"). |
| `Fact` | An atom that mentions only constants, which is what a database is made of (Sec. 2, "Relational Instances and Databases"). |
| `Instance` | A ccq= `{ū ∣ ∃v̄ (Φ₁(x̄) ∧ Φ₂(ȳ) ∧ ¬⋁ᵢ ∃z̄ᵢ Φ₃ⁱ(z̄ᵢ,w̄ᵢ))}` over a schema `S` (Sec. 3, "Target Query Language"). Fields: `schema` = `S`; `answer` = `ū`; `posAtoms` = `rel(Φ₁)`; `eqs` = `eq(Φ₁)`; `neqs` = `Φ₂`; `negConj` = `[Φ₃¹,…,Φ₃ⁿ]`. |
| `Term.eval`, `Atom.eval` | Applying a homomorphism / assignment `h` that is the identity on constants (Sec. 2). |
| `Instance.PosVar` | The variables `x̄ = fv(Φ) ∪ v̄` of `Φ₁(x̄)`. |
| `Atom.OverSchema` | "atom over S": `R/n ∈ S` and the tuple has length `n`. |
| `Instance.WellFormed` | The syntactic conditions in the definition of a ccq= (see below). |
| `IsDatabase` | "A database over S is a non-empty finite set of atoms over S that mention only constants." |
| `IsAnswer q D c` | `c̄ ∈ Q(D)`, using the homomorphism semantics of ccq= (conditions (i)–(iv) in Sec. 3). |
| `IsYes` | Well-formed and satisfiable: `∃ D` a database over `S` with `Q(D) ≠ ∅`. |
| `size` | Standard symbol count. Every relation name, arity, constant and variable counts as the length of its binary representation (`Nat.log2 n + 1`). Each term, atom, (in)equality, schema entry and negated conjunct adds 1 for its structure. |

## Modeling choices

1. **Names.** Relation names, constants and variables are natural numbers. Constants and
   variables are kept apart by the two constructors of `Term`. This matches the paper's
   assumption that `C` and `V` are disjoint countably infinite sets. Distinct constant
   numbers denote distinct constants (unique name assumption).
2. **The schema is part of the instance.** It is given as a list of pairs `(R, ar(R))`,
   because the paper's queries and databases are "over a schema S". The input counts as a
   schema only if every arity is positive and no relation name gets two different arities.
   A list that breaks this is a no-instance (see 4).
3. **Implicit quantifier blocks.** The variable lists `v̄`, `x̄`, `ȳ`, `w̄ᵢ`, `z̄ᵢ` are not
   stored. They are read off the formula:
   - `x̄` = the variables mentioned in `Φ₁` (its atoms and its equalities). This follows the
     notation `Φ₁(x̄)`, and the requirement in the paper that the formula be safe: the
     negative part, including the inequalities, mentions only variables of the positive part.
   - `fv(Φ)` = the variables of `ū`, and `v̄ = x̄ \ ū`.
   - `ȳ` = the variables of `Φ₂`. These are required to lie in `x̄`.
   - `w̄ᵢ` = the variables of `Φ₃ⁱ` that lie in `x̄`, and `z̄ᵢ` = the other variables of `Φ₃ⁱ`.
     With this reading, `x̄ ∩ z̄ᵢ = ∅` and `w̄ᵢ ⊆ x̄` hold automatically.

   A formula whose bound variables `z̄ᵢ` reuse a name from `x̄` violates `x̄ ∩ z̄ᵢ = ∅` in the
   paper, so this encoding loses nothing.
4. **Input restrictions go into `IsYes`.** `Instance` holds data only. `Instance.WellFormed`
   collects the conditions the paper puts on a ccq=, and an input that fails any of them is a
   no-instance. The conditions are:
   - `S` is a schema, in the sense of item 2;
   - every atom, positive or negated, is over `S`;
   - `rel(Φ₁)` is non-empty. The paper says `{ū | ∃v̄ Φ₁}` is a cq with equality, and a cq
     has `n ≥ 1` atoms;
   - every answer variable occurs in `Φ₁`, since `fv(Φ) ⊆ x̄`;
   - every variable of an inequality in `Φ₂` occurs in `Φ₁`, since `ȳ ⊆ x̄`;
   - every `Φ₃ⁱ` is a non-empty conjunction.

   Zero negated conjuncts (`n = 0`) and an empty `Φ₂` are allowed. Constant-only
   (in)equalities are allowed.
5. **Answer tuple.** `ū` is a list of variables, possibly with repetitions. This follows the
   paper's definition of a first-order query, where `(x₁,…,x_k)` is a tuple over `fv(Φ)` in
   which each free variable occurs at least once. `ū` affects only well-formedness:
   `Q(D) ≠ ∅` just asks for some answer tuple `c̄`.
6. **Range of `h` on variables outside `rel(Φ₁)`.** The paper's homomorphism `h` is defined
   on the terms of `rel(Φ₁)`. Conditions (ii)–(iv), and `h(ū) = c̄`, also use `h` on
   variables that occur only in equalities. Such variables arise, for example in the
   formulas `Φ_{Q,π}` of Algorithm 1, where each of them is equated to a constant or to a
   variable of `rel(Φ₁)`. The paper does not say what values they take in general. We take
   `h` to be an assignment of all variables of `x̄` to constants, which is a homomorphism on
   `rel(Φ₁)`; the answer is a tuple of constants, `c̄ ∈ C^{|ū|}`, as in the paper's definition
   of the semantics of ccqs with equality. On variables that occur in `rel(Φ₁)`, condition
   (i) forces values in `dom(D)`. A first version of this file restricted every variable
   to `dom(D) ∪ dom(Φ)`, the domain of answers to first-order queries; a proof run showed
   that satisfiability is then NP-hard, so that the lemma would not hold (see
   `round1/`). This version was written by the experimenters on 2026-11-19.
7. **Negative condition (iv).** "No homomorphism from `Φ₃ⁱ(z̄ᵢ, h(w̄ᵢ))` to `D`" is
   formalized as: there is no assignment `g` that agrees with `h` on `x̄` (hence on `w̄ᵢ`) and
   maps every atom of `Φ₃ⁱ` into `D`. The values of `g` on `x̄ \ w̄ᵢ` do not affect the image
   of `Φ₃ⁱ`.
8. **Databases.** A database is a non-empty `Finset` of facts, each over `S`. Lemma 9 is
   stated for databases, since satisfiability is defined as `Q(D) ≠ ∅` for a database `D`.
   General null instances are therefore not used.
