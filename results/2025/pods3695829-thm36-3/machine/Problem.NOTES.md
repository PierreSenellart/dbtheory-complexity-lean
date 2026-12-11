# Notes on Problem.lean

Paper: Calautti, Livshits, Pieris, Schneider, "Below and Above Why-Provenance for
Datalog Queries", PODS 2024. Target: Theorem 3.6, item 3, `WhyMultiplicity_NR[LDat]`,
in data complexity. This is the family of problems `WhyMultiplicity_NR[Q]` (Section 3.3),
one for each linear Datalog query `Q`.

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Atom`, `Fact` | relational atom `R(t̄)` (Sec. 2); rule atoms are constant-free, so their arguments are variables; facts are atoms with only constants |
| `Rule`, `Rule.WellFormed` | Datalog rule `R₀(x̄₀) :– R₁(x̄₁),…,Rₙ(x̄ₙ)` with `n ≥ 1` and every head variable occurring in the body (Sec. 2.1) |
| `IsIntensional`, `IsExtensional`, `OccursIn` | `idb(Σ)`, `edb(Σ)`, `sch(Σ)` (Sec. 2.1) |
| `IsLinear` | linear Datalog program (Sec. 2.1) |
| `Param` | a linear Datalog query `Q = (Σ, R)` with `R ∈ idb(Σ)` (class `LDat`, Sec. 2.1) |
| `Instance` | the input of `WhyMultiplicity_PT[Q]`: database `D`, tuple `t̄`, bag `(D', μ)` given as a set of pairs `(α, k)` (Sec. 3.3) |
| `size`, `numSize`, `factSize` | size of the input; `k` is in binary, as the paper states (Sec. 3.3) |
| `InDom` | `dom(D)` |
| `InBase` | `base(D, Σ)` |
| `PTree`, `IsProofTree` | proof tree (Definition 2.1); the root condition (1) is in `IsYes` (`T.label = R(t̄)`) |
| `LabelOccurs`, `NonRecursive` | non-recursive proof tree (Definition 2.3) |
| `PTree.leaves`, `BagSupportEq` | `bagsupport(T) = (support(T), μ_T)` and equality with the given bag (Sec. 3.3) |
| `WellFormedInput` | the input restrictions: `D` over `edb(Σ)`, `t̄ ∈ dom(D)^{ar(R)}`, `D' ⊆ D`, `μ : D' → ℕ⁺` |
| `IsYes` | question `(D', μ) ∈ whymult_NR(t̄, D, Q)?` (Definition 3.5, problem `WhyMultiplicity_PT[Q]` with `PT = NR`) |

## Modeling choices

1. **Encoding of symbols.** Constants, variables and predicate names are natural numbers.
   Constants and variables live in different places (fact arguments versus rule-atom
   arguments), so they are disjoint as the paper requires.
2. **Arities.** `Param` has a field `ar : ℕ → ℕ` giving the arity of every predicate name
   (the schema). The atoms of `Σ` must respect it (`arity_consistent`). Facts of `D`,
   the tuple `t̄` and the labels of proof trees are checked against `ar`. The values of
   `ar` outside `sch(Σ)` have no effect.
3. **Programs and bodies as lists.** `Σ` (a finite set of rules) is a `List Rule`.
   Duplicate rules have no effect. A rule body is the *sequence* `R₁(x̄₁),…,Rₙ(x̄ₙ)`,
   because Definition 2.1(3) matches the `n` children of a node to the `n` body atoms.
   Repeated body atoms therefore give repeated children, which matters for
   multiplicities (see rule σ4 in Lemma 5.4).
4. **Linearity.** The paper says "at most one atom in body(σ) over idb(Σ)". This is read as
   *at most one body position* with an intensional predicate (the standard reading).
5. **Proof trees.** Proof trees are finite trees with ordered children (`PTree`). The
   paper's trees `(V, E, λ)` have unordered children, but condition (3) lists them as
   `u₁,…,uₙ` matched to the body atoms, so this changes neither which proof trees exist
   nor their bagsupports. The assignment `h` is a total function `ℕ → ℕ`; only its values
   on the rule's variables matter. Every label must lie in `base(D, Σ)` (predicate in
   `sch(Σ)`, correct arity, constants in `dom(D)`), as in Definition 2.1.
6. **Non-recursiveness.** "A path from v to u" is read as a directed path of length ≥ 1
   from a node to a proper descendant. A path of length 0 would make the condition
   unsatisfiable.
7. **Bag representation.** As the paper specifies, `μ` is given as a finite set of pairs
   `(α, k)` with `k` in binary (`Finset (Fact × ℕ)`). `D` is a `Finset Fact`. `t̄` is a
   `List ℕ`.
8. **Input restrictions are part of `IsYes`.** `Instance` has data fields only. The paper's
   restrictions on the input are checked in `WellFormedInput`, and an input that violates
   them is a no-instance:
   - every fact of `D` has a predicate in `edb(Σ)` and the right arity;
   - `t̄` has length `ar(R)` and only constants of `dom(D)`;
   - every pair `(α, k)` of the bag has `α ∈ D` and `k ≥ 1`;
   - no fact appears with two different multiplicities, so `μ` is a function.
9. **Bagsupport equality.** `bagsupport(T) = (D', μ)` is stated as: every fact `α` labels
   exactly `μ(α)` leaves of `T` if `α ∈ D'`, and no leaf otherwise. Together with
   `k ≥ 1`, this is equality of `(support(T), μ_T)` with `(D', μ)`.
10. **Size.** A number `n` counts `max 1 (Nat.size n)` bits (its binary length). A fact
    counts its predicate name, its constants, and 1. The instance size is the total over
    the facts of `D`, the constants of `t̄`, and the pairs `(α, k)` of the bag, plus 1.
    The query is fixed, so it is not measured.
