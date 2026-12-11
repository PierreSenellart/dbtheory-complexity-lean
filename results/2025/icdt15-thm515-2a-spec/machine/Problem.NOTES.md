# Notes on `Problem.lean`

The problem is ⪯^edit-dist-specialization-existence from ten Cate, Kolaitis, Lutz,
*Query Repairs*. In the published paper this is Theorem 5.15, item 2, together with the
closing sentence; in the full version it is Theorem 5.17. Section 3 defines it as:

> Input: an annotated CQ (q, E). Output: Yes if there is a ⪯-specialization for (q, E),
> No otherwise

Here ⪯ is the edit-distance proximity pre-order ⪯^edit-dist (Definitions 5.2 and 5.4).
This is already a decision problem, so no decision version had to be chosen.

## Correspondence between definitions

| Lean | Paper |
|---|---|
| `Atom` | A relational atom R(u₁,…,uₙ) of a CQ, or a fact R(a₁,…,aₙ) of a database instance (Sect. 2) |
| `CQ` | k-ary conjunctive query q(x) :− α₁,…,αₙ, with no constants (Sect. 2, "Conjunctive Queries") |
| `DataExample` | Data example (I, a) (Sect. 2) |
| `Instance` | Annotated CQ (q, E) with E = (E⁺, E⁻) (Sect. 2 and 3); the input of ⪯-specialization-existence |
| `bits`, `atomSize`, `atomsSize`, `CQ.size`, `DataExample.size`, `size` | Size of the input (see below) |
| `adom` | adom(I) (Sect. 2) |
| `IsHom` | Homomorphism h : e → e′ of data examples (Sect. 2) |
| `CQ.canonical` | Canonical example e_q = (I_q, ⟨x₁,…,x_k⟩) (Sect. 2) |
| `Answers` | a ∈ q(I), "defined as usual" (Sect. 2) |
| `Fits` | q fits E = (E⁺, E⁻) (Sect. 2) |
| `Contained` | q₁ ⊆ q₂: q₁(I) ⊆ q₂(I) for all instances I (Sect. 2) |
| `IsCore` | A data example is a core: every endomorphism is surjective (Sect. 2) |
| `IsCoreOf` | core(e): a subinstance that is a core and homomorphically equivalent to e (Sect. 2) |
| `rename` | Applying a variable renaming ρ to an example |
| `editDist` | edit-dist(q₁, q₂) (Definition 5.4, full version) |
| `EditLe`, `EditLt` | ⪯^edit-dist_q from Definition 5.2 (q₁ ⪯_q q₂ iff dist(q, q₁) ≤ dist(q, q₂)) and its strict part ≺_q (Sect. 3) |
| `Instance.allAtoms`, `Instance.InSchema` | The schema S of relation symbols occurring in (q, E) (Remark 3.1) |
| `CQ.Safe` | Safety condition (Sect. 2) |
| `Instance.InL` | The query language L: CQs over S (Remark 3.1), of the input arity, with a repetition-free answer-variable sequence (Sect. 5.1) |
| `Instance.WellFormed` | The implicit requirements on the input: a CQ, examples of matching arity (Sect. 3), consistent arities of relation symbols (Sect. 2, "schema") |
| `Instance.FitsBelow` | Condition (i) of a ⪯-specialization: q′ fits E and q′ ⊆ q (Sect. 3) |
| `Instance.IsSpecialization` | ⪯^edit-dist-specialization for (q, E) (Sect. 3) |
| `IsYes` | Yes-instances of ⪯^edit-dist-specialization-existence |

## Modeling choices

1. **Encoding.** Relation symbols, variables and values are natural numbers. A
   relation symbol's arity is not stored separately. It is the length of the argument
   list of the atoms and facts that use the symbol.
2. **Input conditions placed in `IsYes`.** `Instance` holds only data and no proofs.
   The input is a no-instance if it violates any of the following conditions:
   - each relation symbol is used with a single arity throughout q and E. This is what
     makes the input a schema with arities;
   - q satisfies the safety condition;
   - q's sequence of answer variables is repetition-free. Section 5 restricts attention
     to such CQs;
   - every example tuple has the arity of q (Sect. 3: "the input queries and examples
     are assumed to be compatible in terms of their arity").
3. **Example tuples.** The intro says example tuples come from adom(I). Section 2 only
   says "a k-tuple of values", so the Lean code does not require this. The semantics
   already handles it: for a safe CQ, q(I) ⊆ adom(I)^k. So a tuple outside the active
   domain is never an answer.
4. **Sets as lists.** In the input, database instances, the sets E⁺ and E⁻, and query
   bodies are lists. Semantically, instances and bodies are used as sets (`toFinset`),
   so repeated entries and their order do not matter.
5. **Query language L.** Both the candidate specialization q′ and the competitors q″ in
   condition (ii) range over the same set of CQs (`Instance.InL`):
   - they use only relation symbols occurring in (q, E), with the same arities
     (Remark 3.1);
   - they have the arity of q;
   - they are safe;
   - their answer variables are repetition-free. Section 5.1 restricts attention to
     such CQs.
6. **Containment** is defined semantically: q₁(I) ⊆ q₂(I) for all instances I with
   natural-number values. Answers use total assignments ℕ → ℕ, which is the same as
   the textbook semantics. Facts of the wrong arity never match an atom, so including
   them among the instances changes nothing.
7. **Homomorphisms** are total maps ℕ → ℕ rather than maps adom(I) → adom(J).
   - Only the values on adom(I) and on the distinguished tuple matter.
   - For safe CQs, the distinguished tuple is inside adom.
   - "Core" means: every endomorphism maps adom(I) onto adom(I).
8. **Edit distance.**
   - **Which formula.** I follow the full version: |core(e_{q₁}) ⊕ ρ(core(e_{q₂}))|,
     minimised over bijective renamings ρ of the variables (`Equiv.Perm ℕ`) with
     ρ(yᵢ) = xᵢ. The published version writes core(e_{ρ(q₂)}) instead; this gives the
     same value.
   - **Choice of cores.** A core is unique only up to isomorphism, so the Lean
     definition also minimises over the choice of cores C₁, C₂.
     - Any two cores of the same example are isomorphic by a map that fixes the
       distinguished tuple. Such a map extends to a permutation of ℕ.
     - So this extra minimisation gives the same value as fixing particular cores.
   - **Taking the minimum.** The minimum is taken with `sInf` on ℕ. Cores always exist,
     and for the repetition-free heads used here a suitable ρ exists, so the set
     minimised over is non-empty.
9. **Strict order.** q″ ≺_q q′ is spelled out as in Section 3: q″ ⪯_q q′ and not
   q′ ⪯_q q″.
10. **Arity is part of the input.** Section 3 says the complexity analyses assume a fixed
    query arity k. It also says this is "only necessary for some of the upper bounds in
    Section 4.2". So here the arity is not fixed: it is part of the input (the length of
    q's answer-variable list), and every arity k ≥ 0 is allowed, including Boolean
    queries with an empty body.
11. **Number of examples.** The task concerns item 2's first sentence, the general
    (coNExpTime) case. So the number of examples is unbounded and the examples may be
    of either sign.
12. **Size.** The size is the total length of a plain encoding of the input:
    - every number (relation symbol, variable, value) counts as the length of its
      binary representation, `Nat.log 2 n + 1`;
    - each atom, fact, query and example adds 1 for its delimiter.

    Up to a constant factor this is the usual size: the number of symbols, times a
    logarithmic factor for the names.
