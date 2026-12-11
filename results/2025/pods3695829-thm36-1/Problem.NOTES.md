# Notes on `Problem.lean`

Formalized result: Theorem 3.6 (1) of Calautti, Livshits, Pieris, Schneider, *Below and Above
Why-Provenance for Datalog Queries* (PODS 2024): for each C ∈ {Dat, LDat},
WhyMultiplicity_ALL[C] is NP-complete in data complexity. Following the data-complexity
convention of Section 3.1/3.3, the family is WhyMultiplicity_ALL[Q] for each query Q from C.
The fixed part is (C, Q) and the measured part is (D, t̄, (D′, µ)).

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Pred` | relation name `R/n` with its arity (Section 2, “Relational Databases”) |
| `RAtom` | constant-free relational atom `R(x̄)` used in rules (variables are `ℕ`) |
| `Fact` | fact: an atom with only constants (constants are `ℕ`) |
| `Rule`, `Rule.WellFormed` | Datalog rule `R₀(x̄₀) :– R₁(x̄₁), …, Rₙ(x̄ₙ)`, `n ≥ 1`, safety condition (Section 2.1, Syntax) |
| `Program` | Datalog program: finite set of rules |
| `idb`, `sch`, `edb` | `idb(Σ)`, `sch(Σ)`, `edb(Σ)` (Section 2.1) |
| `Query`, `Query.WellFormed` | Datalog query `Q = (Σ, R)` with `R ∈ idb(Σ)` (Section 2.1, Datalog Queries) |
| `Program.Linear` | linear Datalog program (Section 2.1) |
| `Case`, `Case.Mem` | the classes `Dat` and `LDat` (end of Section 2.1) |
| `Param`, `caseOf` | the fixed part: the class C and a query Q from C |
| `inDom` | `dom(D)` |
| `inBase` | `base(D, Σ)` |
| `RAtom.inst` | applying the mapping `h` to an atom, `Rᵢ(h(x̄ᵢ))` |
| `PTree`, `PTree.label` | finite labeled rooted tree `(V, E, λ)` |
| `IsProofTree` | proof tree, Definition 2.1 (conditions (2), (3) and `λ : V → base(D, Σ)`) |
| `PTree.leaves` | leaf labels, one per leaf; its multiset is `bagsupport(T)` (Section 3.3) |
| `Instance` | input of WhyMultiplicity_ALL[Q]: database `D`, tuple `t̄`, bag `(D′, µ)` given as a set of pairs `(α, k)` |
| `size` | encoding size of the input |
| `IsYes` | QUESTION `(D′, µ) ∈ whymult_ALL(t̄, D, Q)` (Definition 3.5), class `PT = ALL` |

## Modeling choices

- **Constants and variables** are both natural numbers; they are kept apart by using
  separate structures (`RAtom` for rule atoms, whose arguments are variables, and `Fact`,
  whose arguments are constants). This makes rule atoms constant-free by construction.
- **Predicates carry their arity** (`Pred = name + arity`). A schema is therefore implicit:
  two atoms over the same name and different arities are over different predicates. Atom
  well-formedness (`args.length = arity`) is required for rule atoms (in `Rule.WellFormed`),
  for facts of `D` (in `IsYes`), and for labels of proof-tree nodes (in `inBase`).
- **Rule bodies are lists** (the sequence `R₁(x̄₁), …, Rₙ(x̄ₙ)` as written). A node using rule
  σ has exactly one child per body position, as in Definition 2.1(3). A body could contain
  the same atom twice. In that case the reading as a list gives two children, which matters for
  multiplicities. The paper writes rules as expressions, and its ground hypergraph counts
  “the number of times α occurs in the sequence of facts”, which supports the list reading.
- **Linearity** counts body *positions* whose predicate is intensional (at most one). This
  matches the paper's later use (hyperedges of the ground hypergraph of a linear program have
  a single target). It differs from a pure set reading only for rules with literally
  repeated intensional atoms.
- **Programs** are lists of rules, and only membership is used, so they act as finite sets.
- **The mapping `h`** in Definition 2.1(3) is taken total, `ℕ → ℕ`. Only its values on the
  rule's variables matter, so this is equivalent to `h : ⋃ x̄ᵢ → C`.
- **Proof trees** are ordered trees (children form a list). A proof tree in the paper is an
  unordered rooted tree. Any such tree can be ordered so that its children follow the body
  order of the rule used, and the bag of leaf labels does not depend on the order, so the set
  of bagsupports is the same.
- **Root condition (1)** of Definition 2.1 is expressed as `T.label = ⟨R, t̄⟩` in `IsYes`.
  Leaves must be in `D` and all labels in `base(D, Σ)`.
- **Bag equality.** `bagsupport(T) = (D′, µ)` is expressed as: for every fact α, the number of
  leaves labeled α equals µ(α) if α ∈ D′, and 0 otherwise. Since µ is positive, this is
  equivalent to `support(T) = D′` and `µ_T = µ`.
- **Input restrictions put in `IsYes`.** The paper restricts the input as follows. These
  conditions are conjuncts of `IsYes`, so an input that violates any of them is a no-instance:
  - `D` is a database over `edb(Σ)`: each fact has a predicate in `edb(Σ)` and the right arity;
  - `t̄ ∈ dom(D)^{ar(R)}`: right length, and every constant occurs in `D`;
  - the pairs `(α, k)` describe a bag `(D′, µ)` with `D′ ⊆ D` and `µ : D′ → ℕ⁺`: each α is
    in `D`, each `k ≥ 1`, and no α is paired with two different numbers (µ is a function).
- **The database and the bag are lists**, read as finite sets: only membership matters for
  `D`, and a repeated identical pair `(α, k)` denotes the same element of the set of pairs.
- **Restrictions on the fixed part** (well-formed query with `R ∈ idb(Σ)`, and linearity when
  C = LDat) are proof fields of `Param`, since the paper restricts Q to queries from C.
- **Size.** Each natural number (constant, predicate name, arity, multiplicity k) counts as
  the length of its binary representation (at least 1 bit). The paper states that k is encoded
  in binary. A fact costs 1 plus the sizes of its predicate name, arity and constants. The
  instance size is 1 plus the sizes of the facts of `D`, the constants of `t̄`, and the pairs
  `(α, k)` of the bag.
- No complexity statement is made; only the problems are defined.
