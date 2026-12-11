# Notes on `Problem.lean`

The formalized problem family is `WhyMultiplicity_NR[Q]` for each Datalog query `Q` from
`Dat` (paper, Section 3.3, the problem `WhyMultiplicity_PT[C]` with `PT = NR`, `C = Dat`,
in its data-complexity version `WhyMultiplicity_PT[Q]` where `Q` is fixed). This is the
problem of Theorem 3.6(2).

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `RAtom` | constant-free relational atom `R(x̄)` (Sec. 2, "Relational Databases" / "Syntax of Datalog Programs") |
| `Rule`, `Rule.atoms` | Datalog rule `R₀(x̄₀) :- R₁(x̄₁), …, Rₙ(x̄ₙ)`, head and body |
| `Fact` | fact = atom with only constants |
| `RAtom.inst h` | `Rᵢ(h(x̄ᵢ))` in Definition 2.1(3) |
| `Param` | Datalog query `Q = (Σ, R)` with `R ∈ idb(Σ)` (Sec. 2.1, "Datalog Queries"); no linearity restriction, i.e. the class `Dat` |
| `Param.body_nonempty`, `Param.safe` | `n ≥ 1` and "each variable in `x̄₀` occurs in `x̄ₖ` for some `k ∈ [n]`" |
| `Param.arity_consistent` | Σ is over a schema, where each relation name has one arity |
| `Param.answer_idb` | `R` is a predicate of `idb(Σ)` |
| `HasArity`, `OverSch` | `R/n ∈ sch(Σ)`, "fact over `sch(Σ)`" |
| `IsIdb`, `IsEdb`, `OverEdb` | `idb(Σ)`, `edb(Σ)`, "database over `edb(Σ)`" |
| `InDom` | active domain `dom(D)` |
| `InBase` | `base(D, Σ)` |
| `PTree`, `PTree.label` | finite labeled rooted tree `T = (V, E, λ)`, label of the root |
| `PTree.leaves` | the multiset of leaf labels; `support(T)` is its set of elements, `μ_T(α)` is the number of occurrences of `α` |
| `Occurs` | "some node of the tree is labeled by the fact" (used for descendants) |
| `IsProofTree` | Definition 2.1 (Proof Tree), conditions (2) and (3) and `λ : V → base(D, Σ)`; condition (1) is the conjunct `T.label = ⟨Q.answer, I.tuple⟩` in `InWhyMultNR` |
| `NonRecursive` | Definition 2.3 (Non-Recursive Proof Tree) |
| `BagSupportEq` | `bagsupport(T) = (D', μ)` (Sec. 3.3) |
| `InWhyMultNR` | `(D', μ) ∈ whymult_NR(t̄, D, Q)` (Definition 3.5 with `PT = NR`) |
| `Instance` | input of `WhyMultiplicity_NR[Q]`: database `D`, tuple `t̄`, bag `(D', μ)` |
| `WellFormed` | the input restrictions "D over edb(Σ)", "t̄ ∈ dom(D)^ar(R)", "bag (D', μ) with D' ⊆ D", "μ : D' → ℕ⁺" |
| `size`, `numSize`, `Fact.size` | standard encoding size of the input |
| `IsYes` | the question `(D', μ) ∈ whymult_NR(t̄, D, Q)?` on a well-formed input |

## Modeling choices

1. **Constants, variables, predicate names** are natural numbers. The paper only requires
   countably infinite disjoint sets `C` and `V`; constants and variables never mix since
   rule atoms (`RAtom`) contain only variables and facts (`Fact`) only constants.
2. **Arity.** A predicate's arity is not stored separately: `Param.arity_consistent` forces
   all occurrences of a predicate in `Σ` to have the same number of arguments, and a fact is
   over `sch(Σ)` (`OverSch`) iff its predicate occurs in `Σ` with the fact's number of
   arguments. The schema `S` beyond `sch(Σ)` plays no role in the problem (D is over
   `edb(Σ)`, and proof-tree labels are in `base(D, Σ)`), so it is not represented.
3. **Program as a `Finset Rule`, rule bodies as lists.** The body is a list so that repeated
   body atoms are kept: in Definition 2.1(3) a node with `n` children uses a rule with
   exactly `n` body atoms, and repetitions matter for multiplicities.
4. **The well-formedness of the query is part of `Param`** (proof fields), since the fixed
   part ranges exactly over the Datalog queries of `Dat`.
5. **Trees.** A proof tree is an inductive `PTree` whose children are given as an ordered
   list. Definition 2.1(3) asks for *some* enumeration `u₁, …, uₙ` of the children matching
   the body atoms; `IsProofTree` requires the list of children to be in body order. Since
   membership in `whymult_NR` is existential over trees and reordering children changes
   neither the leaf multiset nor non-recursiveness, this is equivalent. Two trees are
   identified when they are equal as `PTree`s, which corresponds to the paper's trees up to
   isomorphism; nothing in the problem depends on node identities.
6. **The map `h`** of Definition 2.1(3) is taken as a total map `ℕ → ℕ` from variables to
   constants; only its values on the rule's variables matter, so this is equivalent to a map
   defined on `⋃ x̄ᵢ`. The labels are additionally required to lie in `base(D, Σ)`
   (`InBase`), as the paper's `λ : V → base(D, Σ)` demands.
7. **"Path from v to u" in Definition 2.3** is read as a non-empty path (u a proper
   descendant of v); with the empty path the condition `λ(v) ≠ λ(v)` would be unsatisfiable.
8. **Input format of the bag.** Following the paper ("we assume that μ : D' → ℕ⁺ is given as
   a set of pairs (α, k), where α ∈ D' and k is a positive integer encoded in binary"), the
   bag is a `Finset (Fact × ℕ)`; `D'` is the set of first components and `μ(α)` the second
   component.
9. **Input restrictions are in `IsYes`, not in `Instance`.** `Instance` carries data only. The
   paper's restrictions on the input — `D` is a database over `edb(Σ)`; `t̄ ∈ dom(D)^ar(R)`;
   `D' ⊆ D`; every multiplicity is positive; the set of pairs is the graph of a function
   (no fact with two different multiplicities) — are collected in `WellFormed`, and an input
   violating any of them is a no-instance.
10. **`bagsupport(T) = (D', μ)`** is expressed as: the set of leaf labels of `T` equals `D'`,
    and every `α ∈ D'` labels exactly `μ(α)` leaves.
11. **Size.** Every natural number (constant, predicate name, multiplicity) counts for the
    length of its binary representation (`numSize n = max 1 (Nat.size n)`), each fact counts
    1 plus the sizes of its predicate name and constants, and the size of an instance is
    1 plus the sizes of the facts of `D`, of the constants of `t̄`, and of the pairs `(α, k)`
    of the bag. Multiplicities are in binary, as stated by the paper.
