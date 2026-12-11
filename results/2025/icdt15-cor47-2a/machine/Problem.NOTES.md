# Notes on `Problem.lean`

The problem is **⪯^cod-Generalization-Verification** from ten Cate, Kolaitis, Lutz, *Query
Repairs*, Corollary 4.7(2), first sentence. It is restricted to inputs whose examples are all
positive, so `E = (E⁺, ∅)`.

Section 3 states the problem as: Input: an annotated CQ `(q, E)` and a CQ `q'`. Output: Yes if
`q'` is a ⪯-generalization for `(q, E)`, and No otherwise. It is instantiated here with
⪯ = ⪯^cod (Definition 4.1).

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Atom`, `Fact` | Relational atom `R(x₁,…,xₙ)` of a CQ, and fact `R(a₁,…,aₙ)` of a database instance (Sec. 2). |
| `CQ` | k-ary conjunctive query `q(x) :− α₁,…,αₙ` without constants (Sec. 2). `head` is the tuple `x`, which may repeat variables; the arity is `head.length`. |
| `DataExample` | Data example `(I, a)`: a database instance (a finite set of facts) and a tuple of values (Sec. 2). |
| `CQ.Safe` | Safety condition: every answer variable occurs in some atom (Sec. 2). |
| `CQ.Answers q I a` | `a ∈ q(I)`, the standard CQ semantics: there is an assignment of values to the variables that maps the head to `a` and every body atom to a fact of `I`. |
| `denot q` | `[[q]]`, the set of data examples `(I, a)` with `a ∈ q(I)` (Sec. 2). |
| `Contained q₁ q₂` | `q₁ ⊆ q₂`: `q₁(I) ⊆ q₂(I)` for all database instances `I` (Sec. 2). |
| `CodLE q q₁ q₂` | `q₁ ⪯^cod_q q₂`: `[[q]] ⊕ [[q₁]] ⊆ [[q]] ⊕ [[q₂]]` (Definition 4.1). |
| `CodLT q q₁ q₂` | `q₁ ≺^cod_q q₂`: `q₁ ⪯_q q₂` and `q₂ ⋠_q q₁` (Sec. 3). |
| `FitsPos q E⁺` | `q` fits `(E⁺, ∅)`: `a ∈ q(I)` for every `(I, a) ∈ E⁺` (Sec. 2). |
| `Instance` | Input of the verification problem: the annotated CQ `(q, (E⁺, ∅))` (fields `q`, `pos`) and the candidate CQ `q'` (field `cand`). |
| `InAnnotated`, `InSchema` | The relation symbols, with their arities, that occur in `(q, E)` (Remark 3.1). |
| `InLanguage q E p` | Membership of `p` in the query language `L`: `p` is a CQ, so it is safe; it has the same arity as `q`; and it uses only relation symbols occurring in `(q, E)` (Sec. 3 and Remark 3.1). |
| `GenCond` | Condition (i) of a ⪯-generalization: `q'` fits `E` and `q ⊆ q'`. |
| `IsCodGeneralization` | ⪯^cod-generalization for `(q, E)` (Sec. 3): `q'` satisfies (i), and no `q'' ∈ L` that satisfies (i) has `q'' ≺^cod_q q'`. |
| `WellFormed` | The input requirements of the paper (see below). |
| `IsYes` | Yes-instances: well-formed inputs for which `q'` is a ⪯^cod-generalization for `(q, E)`. |
| `size` | Size of the input (see below). |

## Modeling choices

1. **Positive examples only.** The instance stores only a list `pos` of positive examples, so
   `E⁻ = ∅`. This is the "inputs consisting of positive examples only" case of Corollary 4.7(2).
   `E⁺` is a set in the paper and a list here. Duplicates do not affect fitting.

2. **Encoding.** Relation symbols, variables and database values are natural numbers. A database
   instance is a `Finset` of facts. CQs have no constants, as in Sec. 2. Bodies may be empty, and
   answer variables may repeat.

3. **Input conditions are part of `IsYes`** (`WellFormed`). An input that violates one of them is
   a no-instance. The conditions are:
   - `q` and `q'` are CQs, so they satisfy the safety condition.
   - `q'` and every example have the same arity as `q`. The paper says that "the input queries and
     examples are assumed to be compatible in terms of their arity".
   - Every relation symbol is used with a single arity throughout `q`, `E` and `q'`. A schema
     gives each symbol one arity.

4. **Schema and the language `L` (Remark 3.1).** No explicit schema is given in the input. The
   schema is the set of relation symbols, with their arities, that occur in `q` or in the
   examples. Following Remark 3.1, both the candidate `q'` and the competitors `q''` must use
   only these symbols, and they must have the arity of `q`. Since `q ⊆ q'` (resp. `q ⊆ q''`) is
   required anyway, this restriction does not change the set of yes-instances. It is stated
   explicitly to follow the paper.

5. **Semantic quantifications.** `[[·]]`, containment, and ⪯^cod are defined semantically, as in
   the paper. They quantify over all data examples whose values are natural numbers and whose
   facts use arbitrary relation symbols and arities. They are not limited to instances over the
   schema. This does not change containment or ⪯^cod between CQs over the schema, for two reasons:
   - Whether a CQ answers `(I, a)` depends only on the facts of `I` whose symbol and arity occur
     in the CQ.
   - CQ answers are invariant under injective renaming of values, so ℕ-valued instances suffice.

6. **Tuples outside the active domain.** The introduction informally takes example tuples from
   `adom(I)`. Sec. 2 defines a data example as any instance with any tuple, and the Lean model
   follows Sec. 2. For positive examples the choice does not matter:
   - Let `(I, a)` be a positive example with some value of `a` outside `adom(I)`. Then no safe CQ
     of positive arity fits it, so `q'` fails condition (i) and the input is a no-instance.
   - For arity 0 the tuple is empty, so the question does not arise.

7. **Query arity.** For its complexity analyses, Sec. 3 assumes a fixed arity `k`, and it says this
   is "only necessary for some of the upper bounds in Section 4.2". A single `Instance` type
   cannot fix `k` without restricting the problem. So here the arity is part of the input: it is
   the length of the head of `q`, and it is not bounded.

8. **Size.** The size is that of a textbook encoding of the input:
   - Every number (relation symbol, variable, value) counts with the length of its binary
     representation, `⌊log₂ n⌋ + 1`, so `0` has length 1.
   - Each atom, fact, CQ and example adds 1 for delimiters.
   - The total is the sum of the sizes of `q`, all examples, and `q'`.
