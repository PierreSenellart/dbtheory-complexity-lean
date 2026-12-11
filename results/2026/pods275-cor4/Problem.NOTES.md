# Notes on Problem.lean

Paper: Marcinkowski, Ostropolski-Nalewaja, *Bag Semantics Query Containment: The CQ vs. UCQ
Case and Other Stories*. Formalized result: Corollary 4 (Section 3), the problem
"Given are Boolean CQs φ_s and φ_b. Is (φ_s ∨ φ_s) ≤^nt_∀ φ_b?".

## Definitions and their source in the paper

| Lean | Paper |
|---|---|
| `Term` | Terms of queries: variables and constants. The paper allows constants in the signature (Sec. 2, Sec. 4.1); `mars`/`venus` are the constants ♂, ♀ used in the definition of non-trivial structures (Sec. 2, following [12]). |
| `Atom`, `CQ` | Boolean conjunctive queries: conjunctions of atoms, all variables implicitly existentially quantified (Sec. 2: "All queries in this paper are Boolean. We never explicitly write the existential quantifiers"). |
| `CQ.vars` | `var(Φ)`, the set of variables appearing in the query (Sec. 2). |
| `Structure` | "Structure": a finite relational structure over a signature with relations and constants (Sec. 2). Facts are plain sets, not multisets (bag-set semantics, Sec. 2). |
| `Structure.NonTrivial` | Non-trivial structure: ♂, ♀ are in the signature and `D ⊨ ♂ ≠ ♀` (Sec. 2). |
| `Term.eval`, `Satisfies`, `Hom` | `Hom(ϕ, D)`: the functions `h : var(ϕ) → V(D)` that are homomorphisms from `canonical structure(ϕ)` to `D` (Sec. 2). Constants of the canonical structure are sent to their interpretation in `D`. |
| `CQ.apply` | `ϕ ➋ D = |Hom(ϕ, D)|` (Sec. 2). |
| `UCQ.apply` | For `Φ = ϕ₁ ∨ … ∨ ϕ_j`, `Φ ➋ D = Σ_j ϕ_j ➋ D` (Sec. 2). |
| `Instance` | The two Boolean CQs `φ_s`, `φ_b` of Corollary 4. |
| `size` | Total symbol count of the two queries, numbers in binary (see below). |
| `IsYes` | `(φ_s ∨ φ_s) ≤^nt_∀ φ_b`: `Ψ_s ➋ D ≤ Ψ_b ➋ D` for every non-trivial `D` (Sec. 2, definition of `≤^nt_∀`), with `Ψ_s` the UCQ `φ_s ∨ φ_s`, written as the two-element list `[φ_s, φ_s]`. |

## Modeling choices

- **Signature.** The paper leaves the signature implicit ("Given are Boolean CQs"). Relation
  symbols are natural numbers; an atom carries its argument list, and its arity is the length of
  that list. A relation name used with two different arities is in effect treated as two
  distinct symbols (a symbol is the pair (name, arity)), so every input is a well-formed pair of
  queries and no well-formedness condition is needed. Structures likewise hold facts
  `(R, tuple)` with tuples of any length.
- **Constants.** Ordinary constants are indexed by natural numbers (`Term.const c`). ♂ and ♀ are
  two separate term constructors, and the queries may use them, as the queries in the paper do
  (e.g. the proof of Corollary 5). A structure interprets every constant symbol (`constVal : ℕ → V`).
  Only the finitely many constants that occur in the queries affect the counts, so this matches
  structures over the queries' signature extended by ♂, ♀.
- **Vertices and active domain.** Structures are quantified with vertex set `Fin n` for every
  `n`, which covers every finite structure up to isomorphism. The paper takes `V(D)` to be the
  active domain. Every variable of a CQ occurs in some atom, so a homomorphism sends every
  variable into the active domain. Extra isolated vertices therefore do not change `ϕ ➋ D`, and
  quantifying over `Fin n` structures is equivalent to quantifying over active-domain structures.
  Constants may be interpreted by vertices that occur in no fact; this has no effect on any count,
  and for non-triviality only the values of ♂ and ♀ are compared.
- **Homomorphisms.** `Hom φ D` is the set of functions on the finite type `var(φ)`. Such a
  function is a homomorphism iff some total extension `g : ℕ → V` maps every atom (constants
  interpreted in `D`) to a fact. Since atoms mention only variables in `var(φ)`, this is the same
  as the paper's condition. Atoms without variables (only constants) are required to hold in `D`,
  as the canonical structure contains them. The empty CQ has value 1 on every non-trivial structure.
- **Union of two copies.** Convention 7 renames the variables of the disjuncts apart. This does
  not affect `Σ_j ϕ_j ➋ D`, so the UCQ `φ_s ∨ φ_s` is simply the list `[φ_s, φ_s]`, with value
  `2 · (φ_s ➋ D)`.
- **No restriction on inputs.** Corollary 4 places no condition (such as pleasantness, Def. 8)
  on `φ_s`, `φ_b`, so `IsYes` has no extra hypotheses and `Instance` has no proof fields.
- **Size.** A term counts 1 symbol, plus the binary length (`Nat.size`) of its index for variables
  and ordinary constants. An atom counts 1, plus the binary length of its relation symbol, plus the
  sizes of its arguments. The size of an instance is the sum over all atoms of both queries.
