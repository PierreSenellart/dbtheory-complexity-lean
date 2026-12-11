# Notes on `Problem.lean`

The problem is **⪯^cod-generalization-existence** (Corollary 4.7(1), first sentence) of
ten Cate, Kolaitis, Lutz, *Query Repairs* (full version). Section 3 defines it as
"Input: an annotated CQ (q, E). Output: Yes if there is a ⪯-generalization for (q, E)",
with ⪯ = ⪯^cod (Definition 4.1).

## Correspondence of definitions

| Lean | Paper |
|---|---|
| `Atom` | an atom `R(x₁,…,xₙ)` of a CQ, or a fact `R(a₁,…,aₙ)` of a database instance (Section 2) |
| `CQ` | k-ary conjunctive query `q(x) :- α₁,…,αₙ`, with `x` a sequence of variables (repeats allowed, as in `q₂(x,x)` of Section 2) and atoms without constants |
| `CQ.Safe` | the safety condition: every answer variable occurs in some atom |
| `DataExample` | data example `(I, a)`: a database instance plus a k-tuple of values |
| `Instance` | annotated CQ `(q, E)` with `E = (E⁺, E⁻)` (Section 3) |
| `Answers q e` | `a ∈ q(I)`, i.e. `(I,a) ∈ [[q]]` (standard semantics via variable assignments) |
| `Fits` | "q fits E" (Section 2) |
| `Instance.allAtoms`, `ConsistentArities`, `AtomOverSchema`, `ExampleOverSchema` | the schema `S` of relation symbols occurring in `(q,E)` with their arities (Remark 3.1; proof of Thm 5.17 "Let S be the set of relation symbols occurring in (q, E)") |
| `Instance.IsCandidate` | the query language L = CQs (over that schema, same arity as `q`), restricted per Remark 3.1 |
| `Instance.denot` | `[[q]]`, the set of data examples (over the schema) on which `q` returns the tuple |
| `Instance.Contained` | query containment `q₁ ⊆ q₂` (`q₁(I) ⊆ q₂(I)` for all instances `I`) |
| `Instance.CodLe`, `Instance.CodLt` | Definition 4.1, `q₁ ⪯^cod_q q₂` iff `[[q]] ⊕ [[q₁]] ⊆ [[q]] ⊕ [[q₂]]`, and its strict part `≺` |
| `Instance.GenCond` | condition (i) of a ⪯-generalization: `q'` fits `E` and `q ⊆ q'` |
| `Instance.IsCodGeneralization` | ⪯^cod-generalization for `(q,E)` (Section 3): (i) and (ii) no `q''` satisfying (i) with `q'' ≺_q q'` |
| `Instance.WellFormed` | the assumptions on inputs ("input queries and examples are assumed to be compatible in terms of their arity", `q` is a (safe) CQ over a schema) |
| `IsYes` | well-formed input for which a ⪯^cod-generalization exists |
| `size` | the length of a standard encoding of the input |

The generalization is defined literally through the proximity pre-order ⪯^cod (Section 3 +
Definition 4.1), not through the equivalent characterizations of Proposition 4.2 or
Theorem 4.4.

## Modeling choices

1. **Names.** Relation symbols, query variables and database values are natural numbers.
   Since ℕ is infinite, every CQ can be renamed into this form, and there are
   unboundedly many values available for database instances.
2. **Schema.** The paper's input is just `(q, E)`; the schema is not separate input. Following
   Remark 3.1 and the proof of Theorem 5.17, the schema is the set of relation symbols
   occurring in `(q, E)`, each with the arity with which it occurs there. Candidate queries `q'`, `q''`
   may only use these symbols with these arities. The universe of data examples
   over which `[[·]]`, containment and ⪯^cod are evaluated consists of all instances over
   this schema (values in ℕ). For CQs using only these symbols, adding further relation
   symbols to the schema would not change containment or ⪯^cod.
3. **Input conditions moved to `IsYes`.** Inputs whose query is unsafe, that use one relation
   symbol with two different arities, or that contain an example whose tuple length differs
   from the arity of `q` are not well-formed inputs in the paper's sense. They are treated as
   no-instances (`Instance.WellFormed`). The instance type carries only data.
4. **Arity.** The arity `k` of the query is `q.head.length` and is part of the input. Section 3
   says that the complexity analyses fix a constant `k`, and that this "is in fact only
   necessary for some of the upper bounds in Section 4.2". Section 4.1 (which contains
   Corollary 4.7) does not need it, so `k` is not fixed here.
5. **Example tuples.** Section 2 defines a data example as an instance together with "a k-tuple
   of values", without requiring the values to be in `adom(I)`. This is the definition used.
   The introduction says the values come from the active domain, but this
   is not imposed.
6. **Empty bodies.** A CQ with an empty body is allowed. For `k > 0` safety rules it out
   anyway; for `k = 0` it is the always-true Boolean query.
7. **Instances and sets as lists.** Database instances (finite sets of facts), the query body and
   `E⁺`, `E⁻` (sets of examples) are given as lists. Only membership is used, so order and
   repetitions have no effect on the semantics.
8. **Size.** Every number (relation symbol, variable, value) counts as the length of its
   binary representation (`Nat.log 2 n + 1`, i.e. 1 for 0). Each list element and each
   list adds 1 for delimiters. The size is the total over the query and all examples.
