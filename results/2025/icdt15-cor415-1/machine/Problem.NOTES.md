# Notes on `Problem.lean`

Problem: **⪯^cod-specialization-existence** (ten Cate, Kolaitis, Lutz, *Query Repairs*,
ICDT 2025, Corollary 4.15 item 1). Input: an annotated CQ (q, E). Output: Yes iff there is
a ⪯^cod-specialization for (q, E) (Section 3, the "analogous" existence problem to
⪯-Repair-Existence, with ⪯ = ⪯^cod of Definition 4.1).

## Correspondence of definitions

| Lean | Paper |
|---|---|
| `Atom` | relational atom R(t₁,…,tₙ) of a CQ body / fact R(a₁,…,aₙ) of a database instance (Sect. 2) |
| `CQ` | k-ary conjunctive query q(x) :- α₁,…,αₙ, without constants (Sect. 2); `head` = x, `body` = α₁,…,αₙ |
| `DataExample` | data example (I, a): database instance I (finite set of facts) and a tuple a of values (Sect. 2) |
| `Instance` | annotated CQ (q, E) with E = (E⁺, E⁻) (Sect. 3) |
| `CQ.Holds q e` | e ∈ [[q]], i.e. a ∈ q(I) under the usual CQ semantics (Sect. 2) |
| `CQ.Safe` | safety condition: every answer variable occurs in a body atom (Sect. 2) |
| `Instance.arity` | the arity k of the annotated CQ |
| `Instance.InSchema` | the relation symbols occurring in (q, E), with their arity (Remark 3.1) |
| `Instance.WellFormed` | the input is an annotated CQ: q is a CQ (safe), symbols have one arity, examples have the arity of q (Sect. 3, "input queries and examples are assumed to be compatible in terms of their arity") |
| `Instance.IsCQ` | the class L of k-ary CQs, restricted to the relation symbols of (q, E) (Remark 3.1) |
| `Instance.IsExample` | k-ary data examples over the schema |
| `Instance.Contained` | query containment q₁ ⊆ q₂ (Sect. 2) |
| `Instance.Fits` | q fits E (Sect. 2) |
| `Instance.CodLe` | Definition 4.1: q₁ ⪯^cod_q q₂ iff [[q]] ⊕ [[q₁]] ⊆ [[q]] ⊕ [[q₂]] |
| `Instance.CodLt` | q₁ ≺_q q₂ := q₁ ⪯_q q₂ and q₂ ⋠_q q₁ (Sect. 3) |
| `Instance.SpecCandidate` | condition (i) of a ⪯-specialization: q' fits E and q' ⊆ q (Sect. 3) |
| `Instance.IsCodSpecialization` | ⪯^cod-specialization for (q, E) (Sect. 3, with ⪯ = ⪯^cod) |
| `IsYes` | Yes-instances of ⪯^cod-specialization-existence |
| `size` | total size of (q, E) (see below) |

## Modeling choices

- **Encoding.** Relation symbols, variables and values are natural numbers. A database
  instance is a list of facts (duplicates and order are irrelevant to every definition).
  E⁺ and E⁻ are finite lists of data examples.
- **Published vs. full version.** The published statement (Corollary 4.15(1)) is about
  annotated CQs of arbitrary arity; the full version (Corollary 4.16(1)) restricts it to
  annotated *Boolean* queries (with a footnote saying the conference version stated the
  related Theorem 4.11 erroneously for unrestricted arity). Following the instructions, the
  problem defined here is the published one: queries and examples of any arity k ≥ 0.
- **Arity k.** The arity is not a separate field: it is the length of the answer-variable
  list of the input query q. The paper assumes, in its complexity analyses, a fixed constant
  arity k; the problem for a given fixed k is the restriction of the one defined here to
  instances whose query has k answer variables (the required signature allows a single
  `Instance` type, so all arities are included in it).
- **Repeated answer variables** are allowed in q and in the candidate queries (the paper
  defines the head as a sequence of variables).
- **Schema.** No explicit schema is part of the input. Following Remark 3.1, the candidate
  queries (q' and the competitors q'') use only relation symbols occurring in (q, E), each
  with the arity it has there. Relation symbols of arity 0 are allowed.
- **Well-formedness conditions put into `IsYes`** (an input violating them is a
  no-instance): (a) every relation symbol is used with a single number of arguments
  throughout q and E; (b) q satisfies the safety condition; (c) every example tuple has
  length k = arity of q.
- **Examples' tuples** are not required to consist of values of adom(I): Section 2 defines
  a data example as an instance with a k-tuple of values. For safe CQs, an example whose
  tuple has a value outside adom(I) is in no [[q']], so this only affects fitting in the
  evident way.
- **Semantics.** a ∈ q(I) is defined by the existence of an assignment h : ℕ → ℕ of
  values to variables mapping each body atom to a fact of I and the answer tuple to a
  (the standard semantics; by safety the answer lies in adom(I)^k).
- **Quantification over instances.** Containment (q₁(I) ⊆ q₂(I) for all I) and the sets
  [[·]] in Definition 4.1 are quantified over data examples whose values are natural
  numbers, whose facts use only the relation symbols of the schema (with their arity), and
  whose tuple has length k. For k-ary CQs over the schema this is equivalent to quantifying
  over all instances: CQ answers are invariant under renaming of values, facts over other
  symbols/arities never match an atom, and tuples of another length are in no [[q']].
- **Symmetric difference.** e ∈ [[q]] ⊕ [[q₁]] is written `¬ (q.Holds e ↔ q₁.Holds e)`.
- **Size.** Each number (relation symbol, variable, value) counts as the length of its
  binary representation (`Nat.log 2 n + 1`, i.e. 1 for 0); each atom/fact, query and
  example adds 1 for its delimiter. The size of an instance is the size of q plus the sizes
  of all positive and negative examples. Since the paper measures queries by their number of
  atoms and gives no explicit encoding, this is the standard textbook encoding length.
