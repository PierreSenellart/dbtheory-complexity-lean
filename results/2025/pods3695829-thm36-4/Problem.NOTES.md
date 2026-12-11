# Notes on `Problem.lean`

Source: Calautti, Livshits, Pieris, Schneider, *Below and Above Why-Provenance for Datalog
Queries*, PODS 2024 (Proc. ACM Manag. Data 2(5), Art. 211). Result: Theorem 3.6, item 4:
for each C ∈ {Dat, LDat}, WhyMultiplicity_UN[C] is NP-complete in data complexity. The data-complexity
convention (Section 3.1) is that the query Q from C is fixed, which gives the family of problems
WhyMultiplicity_UN[Q] (Section 3.3).

## Declarations and the paper's definitions they formalize

| Lean | Paper |
|---|---|
| `Atom`, `Fact` | Section 2, “relational atom” (constant-free in rules, Section 2.1) and “fact” |
| `Rule` | Section 2.1, Datalog rule `R₀(x̄₀) :– R₁(x̄₁), …, Rₙ(x̄ₙ)` |
| `Program` | Section 2.1, Datalog program (finite set of rules over a schema S) |
| `Program.sch`, `idb`, `edb` | Section 2.1, `sch(Σ)`, `idb(Σ)`, `edb(Σ)` |
| `Program.arity` | `ar(R)` (Section 2) |
| `Program.ArityConsistent`, `RuleWF`, `WellFormed` | Section 2.1 syntax: rules over a schema, `n ≥ 1`, every head variable occurs in the body |
| `Program.IsLinear` | Section 2.1, linear Datalog programs |
| `Program.FactOverSch`, `FactOverEdb` | “fact over sch(Σ)”, “database over edb(Σ)” |
| `Atom.ground` | `R(h(x̄))` in Definition 2.1(3) |
| `Case` | the two classes `C ∈ {Dat, LDat}` |
| `Query`, `Query.WellFormed`, `Query.InClass` | Section 2.1, Datalog query `Q = (Σ, R)` with `R ∈ idb(Σ)`; classes Dat and LDat |
| `dom` | active domain `dom(D)` (Section 2) |
| `InBase` | `base(D, Σ)` (Section 2.1) |
| `PTree`, `PTree.label`, `PTree.children` | labeled rooted trees `T = (V, E, λ)` |
| `PTree.IsSubtree` | `T[v]`, the subtree rooted at a node `v` |
| `PTree.Iso` | isomorphism `T ≈ T'` of labeled rooted trees (Section 2.2) |
| `PTree.leaves`, `PTree.leafCount` | leaf labels; `μ_T(α)` = number of leaves labeled `α` (Section 3.3) |
| `PTree.LocalOK`, `PTree.IsProofTree` | Definition 2.1 (proof tree) |
| `PTree.IsUnambiguousProofTree` | Definition 2.5 (unambiguous proof tree, class UN) |
| `Param` | fixed part: a class C and a query Q from C |
| `caseOf` | the class C |
| `Instance` | input of WhyMultiplicity_UN[Q]: database D, tuple t̄, bag (D′, μ) |
| `binLen`, `Fact.size`, `size` | encoding size of the instance |
| `ValidInput` | the input restrictions of WhyMultiplicity_UN[Q] |
| `BagSupportEq` | `bagsupport(T) = (D′, μ)` (Section 3.3) |
| `IsYes` | question `(D′, μ) ∈ whymult_UN(t̄, D, Q)` (Definition 3.5 with PT = UN) |

## Modeling choices

1. **Encoding of symbols.** Constants, variables and predicate names are natural numbers
   (the paper uses countably infinite sets C and V). Variables only occur in `Atom`s, and
   constants only in `Fact`s, so the two sets are disjoint by typing.
2. **Schema and arities.** The paper's program is “over a schema S” with a fixed arity per
   predicate. We do not carry S explicitly. We require instead that within Σ every predicate
   is used with one arity (`ArityConsistent`), and define `ar(P)` from the atoms of Σ. Predicates
   of S that do not occur in Σ play no role, since databases are over `edb(Σ)` and the facts in proof
   trees are over `sch(Σ)`.
3. **Programs and bodies as lists.** A program (a finite set of rules) is a list of rules;
   repeated rules make no difference. A rule body is the sequence `R₁(x̄₁), …, Rₙ(x̄ₙ)`, kept as a
   list with repetitions, because Definition 2.1(3) matches the `n` children of a node with the
   `n` body atoms.
4. **Linearity.** “At most one atom in body(σ) over idb(Σ)” is read as follows: at most one
   position of the body sequence carries an intensional predicate. This is the standard
   definition, and the paper's own example `A(x) :– A(y), A(z), T(y,z,x)` is non-linear under
   it. The informal paraphrase “mentions at most one intensional predicate” is not used, since it
   would count that rule as linear. The two readings differ only for bodies that repeat
   intensional atoms.
5. **Proof trees.** Trees are the inductive type `PTree` (a label and a list of children).
   The children order has no meaning: in Definition 2.1(3) the children labels must be a
   *permutation* of the grounded body atoms `Rᵢ(h(x̄ᵢ))`, and tree isomorphism (`PTree.Iso`) is
   unordered. It matches the children bijectively, up to permutation, into pairwise isomorphic
   subtrees, which is exactly a label- and edge-preserving bijection of rooted trees. The map
   `h` is a total function from variables to constants. Only its values on the rule's variables
   matter. Every node label must lie in `base(D, Σ)`, as required by `λ : V → base(D, Σ)`.
   “For all nodes v, u” in Definition 2.5 is expressed with the subtrees `T[v]` (`IsSubtree`).
6. **Bag input.** As the paper states, μ is given as a set of pairs `(α, k)` with `k` a positive
   integer in binary: `Instance.bag : Finset (Fact × ℕ)`, and `D′` is the set of first
   components. The database `D` is a `Finset Fact`, and the tuple `t̄` is a `List ℕ`.
7. **Input restrictions moved into `IsYes`.** The paper restricts inputs to those where
   - D is a database over edb(Σ), with each fact having an extensional predicate and the right arity;
   - t̄ ∈ dom(D)^{ar(R)};
   - D′ ⊆ D, and μ : D′ → ℕ⁺ is a function, i.e. no fact occurs in two pairs and every `k ≥ 1`.

   `Instance` carries data only. These conditions form `ValidInput`, which is a conjunct of
   `IsYes`, so an input that violates any of them is a no-instance.
8. **Bag equality.** `bagsupport(T) = (D′, μ)` is expressed as two conditions: every pair
   `(α, k)` of the bag has exactly `k` leaves of T labeled `α`, and every leaf label of T occurs
   in the bag. Together with `ValidInput`, these mean `support(T) = D′` and `μ_T = μ`.
9. **Fixed part.** `Param` bundles the class `C` (`Case`), a query `Q = (Σ, R)`, and proofs that
   Q is a well-formed Datalog query (`R ∈ idb(Σ)`, rules well formed and arity-consistent)
   that belongs to C (`Dat`: no further condition; `LDat`: Σ linear).
10. **Size.** `size` is the length of a straightforward encoding. Each fact counts one delimiter,
    the binary length of its predicate name, and, for each constant, one delimiter plus its binary
    length. The tuple counts, for each constant, one delimiter plus its binary length. Each bag pair
    counts one delimiter, its fact, and the binary length of `k`. `binLen 0 = 1`. The query is fixed
    and is not counted.
