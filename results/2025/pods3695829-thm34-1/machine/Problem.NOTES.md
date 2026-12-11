# Notes on `Problem.lean`

Paper: Calautti, Livshits, Pieris, Schneider, *Below and Above Why-Provenance for Datalog
Queries*, PODS 2024. Formalized problems: `WhyMinimal_PT[Q]` (Section 3.2) for
`PT ∈ {ALL, NR, UN}` and `Q` an arbitrary Datalog query (class `Dat`). These are the problems
of Theorem 3.4, item 1. The fixed part is `PT` and `Q`. The measured part is `(D, t̄, D')`.

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Pred` | relation name with arity `R/n` (Sec. 2, "Relational Databases") |
| `Fact`, `Fact.WellFormed` | fact `R(t̄)`, where `t̄` is a tuple of constants of length `ar(R)` |
| `Atom`, `Atom.WellFormed` | constant-free relational atom `R(x̄)` used in rules |
| `Atom.inst h a` | `R(h(x̄))` in Definition 2.1(3) |
| `dom D` | active domain `dom(D)` |
| `Rule`, `Rule.WellFormed` | Datalog rule `R₀(x̄₀) :– R₁(x̄₁),…,Rₙ(x̄ₙ)`, with `n ≥ 1` and every head variable occurring in the body (Sec. 2.1) |
| `Program` | Datalog program: a finite set of rules |
| `preds`, `idb`, `edb`, `sch` | the predicates of `Σ`, `idb(Σ)`, `edb(Σ)`, `sch(Σ)` |
| `DatabaseOver Σ D` | "`D` is a database over `edb(Σ)`" |
| `base D Σ` | `base(D, Σ)` |
| `PTree`, `IsSubtree`, `IsProperSubtree` | finite labeled rooted trees `(V, E, λ)`; `T[v]`; a path from `v` to `u` |
| `Iso` | isomorphism of rooted trees `T ≈ T'` (Sec. 2.2) |
| `IsProofTree` | proof tree (Definition 2.1) |
| `IsNonRecursive` | non-recursive proof tree (Definition 2.3) |
| `IsUnambiguous` | unambiguous proof tree (Definition 2.5) |
| `Case`, `InClass` | the classes `ALL`, `NR`, `UN` (Sec. 3) |
| `support` | `support(T)` (Sec. 3) |
| `IsPTMinimal` | PT-minimal proof tree (Sec. 3.2) |
| `InWhyMin` | `D' ∈ whymin_PT(t̄, D, Q)` (Definition 3.3) |
| `Param` | fixed part: `PT` plus a Datalog query `Q = (Σ, R)` with `R ∈ idb(Σ)` |
| `caseOf` | the class `PT` of the fixed part |
| `Instance` | input `D`, `t̄`, `D'` of `WhyMinimal_PT[Q]` |
| `IsYes` | question `D' ∈ whymin_PT(t̄, D, Q)?` together with the input conditions |
| `size` | standard encoding size of `(D, t̄, D')` |

## Modeling choices

- **Constants, variables, relation names.** The countably infinite sets `C` (constants) and `V`
  (variables) are each represented by `ℕ`. Rule atoms are constant-free, so they hold only
  variables and facts hold only constants, which keeps the two sets disjoint. A predicate is a
  pair (name ∈ ℕ, arity ∈ ℕ). This means `R/n` and `R/m` with `n ≠ m` count as different
  predicates. This is consistent with the paper's "relation name with associated arity".
  The schema `S` over which a program is written is left implicit. Only `sch(Σ)` matters.
- **Well-formedness of the query.** This belongs to the fixed part, so it is stored as proof
  fields of `Param` (`program_wf`, `answer_idb`). Every rule has a non-empty body. All atoms
  respect arities. Every head variable occurs in the body. The answer predicate `R` is in
  `idb(Σ)`. No other restriction is placed on the program, since the class is `Dat`.
- **Input conditions go in `IsYes`.** The paper restricts the input as follows: `D` is a
  database over `edb(Σ)`, `t̄ ∈ dom(D)^{ar(R)}`, and `D' ⊆ D`. `Instance` holds plain data,
  and these conditions are conjuncts of `IsYes`. An input that violates them is therefore a
  no-instance.
- **Trees.** Proof trees are finite trees of an inductive type (`PTree`), and each node carries
  a list of children. The paper's trees `(V, E, λ)` are unordered, so the list order has no
  meaning:
  - In condition (3) of Definition 2.1, the children's labels have to be a *permutation* of
    the instantiated body atoms (`List.Perm`). This matches "children `u₁,…,uₙ`" listed in
    any order. It also forces exactly `n` children, counted with multiplicity.
  - `Iso` is isomorphism of unordered rooted labeled trees. The root labels are equal, and a
    bijection between the children of the two roots pairs each child with an isomorphic one.
    For rooted trees this is equivalent to the paper's definition: a label-preserving
    bijection on nodes that preserves edges in both directions, which must map root to root.
  - Statements about nodes `v` are expressed through the subtrees `T[v]` (`IsSubtree`).
    Every condition in the paper (labels, leaves, non-recursiveness, unambiguity, support)
    depends only on `T[v]`, so this loses nothing.
- **Labels in `base(D, Σ)`.** Definition 2.1 has `λ : V → base(D, Σ)`. Accordingly,
  `IsProofTree` requires every node label to use a predicate of `sch(Σ)`, to have the right
  arity, and to contain only constants from `dom(D)`. The map `h` of condition (3) has type
  `ℕ → ℕ`, i.e. it is total on variables. Only its values on the rule's variables matter, and
  every head variable occurs in the body, so this is equivalent to the paper's `h` defined on
  the body variables.
- **Non-recursive.** "There exists a path from `v` to `u`" is read as a non-empty directed
  path, i.e. `u` is a proper descendant of `v`. The empty path would make the definition
  unsatisfiable.
- **PT-minimality.** `IsPTMinimal pt …` follows the paper word for word. `T` is a proof tree,
  and no proof tree `T'` *in the class PT* has `support(T') ⊊ support(T)`. `InWhyMin` also
  requires `T` itself to be in `PT` (Definition 3.3: "`T ∈ PT` is a PT-minimal proof tree").
  Supports are `Set Fact`s, and `D'` is compared with them through its coercion to a set.
- **Size.** Each natural number `n` counts `⌊log₂ n⌋ + 1` bits, its binary length with at
  least one bit for `0`. A fact costs one symbol plus the bit lengths of its relation name,
  its arity and its constants. The size of an instance is the total size of the facts of `D`
  and of `D'`, plus one symbol and the bit length for each entry of `t̄`, plus one. The paper
  only refers to "the combined size of `D`, `t̄`, and `D'`". This is the usual
  textbook encoding of these objects.
- **Decision problem.** The result concerns decision problems as stated in the paper. No
  optimization or function version is involved.
