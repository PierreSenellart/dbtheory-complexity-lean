# Notes on `Problem.lean`

The problem is **⪯^edit-dist-generalization-existence**. It is the existence problem
of Section 3 ("⪯-Repair-Existence", with "repair" replaced by "generalization",
"defined in the expected way"). The proximity pre-order is ⪯^edit-dist, given by
Definition 5.2 applied to the edit distance of Definition 5.4. The result in question
is Theorem 5.15 of the published paper (Theorem 5.17 of the full version).

**Input:** an annotated CQ (q, E).
**Output:** Yes iff there is a ⪯^edit-dist-generalization for (q, E).

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Atom` | relational atom `R(u₁,…,uₙ)` of a CQ, or fact of a database instance (Sec. 2) |
| `CQ` | k-ary conjunctive query `q(x₁,…,x_k) :- α₁,…,αₙ`, no constants (Sec. 2, "Conjunctive Queries") |
| `DataExample`, `FinExample` | data example `(I, a)`: a finite instance together with a tuple of values (Sec. 2) |
| `Instance` | annotated CQ `(q, E)` with `E = (E⁺, E⁻)` (Sec. 3) |
| `size` | standard encoding size (see below) |
| `adom` | active domain `adom(I)` |
| `IsHom`, `HomTo` | homomorphism `h : e → e'` of data examples, and `e → e'` (Sec. 2) |
| `IsCoreExample` | "e is a core: every homomorphism e → e is surjective" |
| `IsCoreOf e C` | `(C, a) = core(e)`: a subinstance that is a core and is homomorphically equivalent to e |
| `CQ.canonical` | canonical example `e_q = (I_q, ⟨x₁,…,x_k⟩)` |
| `CQ.Answers q e` | `e ∈ [[q]]`, i.e. `a ∈ q(I)`; by the paper (Sec. 2), `e ∈ [[q]]` iff `e_q → e` |
| `CQ.Safe` | the safety condition |
| `CQ.Contained` | `q₁ ⊆ q₂`: `q₁(I) ⊆ q₂(I)` for all instances `I` |
| `Fits` | "q fits E" (Sec. 2) |
| `EditCost`, `editDist` | `edit-dist(q₁,q₂) = min_ρ |core(e_{q₁}) ⊕ ρ(core(e_{q₂}))|` (Def. 5.4) |
| `Instance.schema` | the relation symbols occurring in (q, E) (Remark 3.1) |
| `Instance.Candidate` | the query language L: the CQs considered as generalizations (see below) |
| `Instance.FitsAbove` | condition (i) of a ⪯-generalization: q′ fits E and q ⊆ q′ |
| `Instance.IsGeneralization` | ⪯^edit-dist-generalization (Sec. 3, with ⪯^edit-dist from Def. 5.2) |
| `Instance.WellFormed` | the paper's input conventions (see below) |
| `IsYes` | yes-instances of ⪯^edit-dist-generalization-existence |

## Modeling choices

- **Encoding.** Relation symbols, variables and values are natural numbers. A
  relation symbol has no separate arity declaration. Its arity is the number of
  arguments of the atoms that use it. The well-formedness condition requires every
  relation symbol to be used with a single arity throughout (q, E). The schema S is
  the set of pairs (symbol, arity) that occur in (q, E).
- **Bodies and instances are lists.** CQ bodies and database instances are given as
  lists. The canonical example and the instances of the examples are the
  corresponding *sets* of atoms/facts (`List.toFinset`), so duplicate entries make no
  semantic difference.
- **Input conditions in `IsYes`.** The paper makes several conventions about inputs.
  We put them in `Instance.WellFormed`, which is part of `IsYes`, so an input that
  violates any of them is a no-instance. They are:
  - q satisfies the safety condition (part of the definition of a CQ);
  - the answer variables of q are pairwise distinct. Section 5 restricts attention to
    CQs whose sequence of answer variables is repetition-free;
  - all examples have the arity of q ("input queries and examples are assumed to be
    compatible in terms of their arity");
  - each relation symbol has a single arity (a schema assigns one arity to each
    symbol).
- **Candidate queries (the language L).** The CQs q′ and q′′ in the definition of a
  generalization are restricted in three ways:
  - they must be safe, have the arity of q, and have repetition-free answer variables
    (the Section 5 restriction);
  - they may use only relation symbols occurring in (q, E), with those symbols'
    arities (Remark 3.1);
  - the same restriction applies to the competitor q′′ in condition (ii).
- **Data examples.** In Section 2, a data example is formally an instance together
  with a k-tuple of values. We do not additionally require the tuple to lie in
  `adom(I)` (the introduction mentions this informally). With safe CQs, a tuple
  outside the active domain is never an answer, which matches `q(I) ⊆ adom(I)^k`.
- **Homomorphisms.** A homomorphism is a function `ℕ → ℕ` that maps every fact into
  the target instance and maps the distinguished tuple to the target tuple. Only its
  values on `adom(I)` matter, and fact preservation makes it send `adom(I)` into
  `adom(J)`. This is therefore the paper's notion of a map `adom(I) → adom(J)`.
  "Surjective" in the definition of a core means onto the active domain.
- **Core.** The paper takes "the" core, which is unique up to isomorphism.
  `EditCost` lets any core of each canonical example be used. Because cores are
  isomorphic via isomorphisms that fix the distinguished tuple, and the minimum
  ranges over all bijective renamings, the minimum is the same.
- **Bijective variable renaming.** ρ ranges over permutations of ℕ with
  `ρ(yᵢ) = xᵢ`. The symmetric difference depends only on ρ restricted to the
  variables of `core(e_{q₂})`, where it can be any injective map that sends the
  `yᵢ` to the `xᵢ`.
- **`editDist` as a number.** `editDist` is the infimum (`sInf` on ℕ) of the
  achievable values `|C₁ ⊕ ρ(C₂)|`. The strict order `q′′ ≺_q q′` of Definition 5.2 is
  `editDist q q′′ < editDist q q′`.
- **Containment.** `q₁ ⊆ q₂` is defined semantically: q₁(I) ⊆ q₂(I) for every
  finite database instance I. Membership `a ∈ q(I)` is the existence of a
  homomorphism from e_q to (I, a). The paper states that this is equivalent to
  standard CQ semantics.
- **Arity.** For its complexity analyses, the paper fixes a constant query arity
  k ≥ 0. A single `Instance` type cannot carry that parameter, so the arity is part of
  the input: it is the length of q's answer-variable list.
- **Size.** `size` sums the following:
  - for every atom/fact: 1, plus the binary length of its relation symbol and of each
    argument;
  - for every answer-variable list and every example tuple: the binary length of each
    entry;
  - 1 for every query and every example.

  The binary length of n is `⌊log₂ n⌋ + 1` (so 0 has length 1). The paper does not
  fix an encoding. This is the usual size of a list of atoms over ℕ-named symbols,
  variables and values.
