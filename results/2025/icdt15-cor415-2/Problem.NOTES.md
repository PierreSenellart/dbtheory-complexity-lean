# Notes on `Problem.lean`

The formalized result is Corollary 4.15, item 2, of the published paper (ICDT 2025). In the full
version it is Corollary 4.16, item 2. It is the DP-hardness of ⪯^cod-specialization-verification
when the number of input examples is bounded. For each bound `N` (the `Param`) there is one
decision problem: inputs with at most `N` examples, where `q'` is a ⪯^cod-specialization for `(q, E)`.

## Definitions and the paper's definitions they formalize

| Lean | Paper |
|---|---|
| `Atom` | A relational atom `R(x₁,…,xₙ)` of a CQ, or a fact `R(a₁,…,aₙ)` of a database instance (Sect. 2). The relation symbol is a name in `ℕ`, and its arity is the number of arguments. |
| `CQ` | A k-ary conjunctive query `q(x) :- α₁,…,αₙ` without constants (Sect. 2). `answer` is the tuple `x`, which may repeat variables. `body` lists the atoms. Variables are natural numbers. |
| `DataExample` | A data example `(I, a)`: a database instance (a finite set of facts, given as a list) and a tuple of values (Sect. 2). Values are natural numbers. |
| `Schema`, `Atom.symbol` | A schema is a set of relation symbols with their arities. A symbol is represented as a pair (name, arity). |
| `CQ.IsSafe` | The safety condition: every answer variable occurs in some atom (Sect. 2). |
| `CQ.Over`, `DataExample.Over` | A query, or a database instance, over the schema `S`. |
| `CQ.InL` | The query language `L` (Sect. 3): safe CQs of arity `k` over the relevant schema `S`. |
| `CQ.Holds` | `e ∈ [[q]]`, i.e. `a ∈ q(I)` (Sect. 2). This uses the standard CQ semantics: there is an assignment of values to the variables that maps every atom to a fact of `I` and maps the answer tuple to `a`. It is equivalent to `e_q → e`, as the paper notes. |
| `Contained` | Query containment `q₁ ⊆ q₂`: `q₁(I) ⊆ q₂(I)` for all instances `I` (Sect. 2). |
| `CodLe`, `CodLt` | Definition 4.1, `q₁ ⪯^cod_q q₂` iff `[[q]] ⊕ [[q₁]] ⊆ [[q]] ⊕ [[q₂]]`, and its strict part `≺` (Sect. 3). |
| `Fits` | A query fits `E = (E⁺, E⁻)` (Sect. 2). |
| `IsCodSpecialization` | A ⪯-specialization for `(q, E)` (Sect. 3), instantiated with ⪯ = ⪯^cod. It is used literally: (i) `q' ∈ L`, `q'` fits `E` and `q' ⊆ q`; (ii) no `q'' ∈ L` satisfies (i) with `q'' ≺^cod_q q'`. The characterization in Proposition 4.2 is not used. |
| `Param` | The bound `N` on the number of input examples. |
| `Instance` | The input of ⪯^cod-Specialization-Verification (Sect. 3): an annotated CQ `(q, E)`, made of `query`, `pos` = E⁺ and `neg` = E⁻, together with a CQ `q'` (`candidate`). |
| `Instance.schema` | The relevant schema of Remark 3.1: the relation symbols that occur in `(q, E)`. |
| `Instance.WellFormed` | The paper's standing assumptions on inputs (see below). |
| `size` | The textbook size of the input (see below). |
| `IsYes N x` | `x` is well-formed, has at most `N` examples, and `q'` is a ⪯^cod-specialization for `(q, E)`. |

## Modeling choices

1. **Bound on the number of examples.** "A bounded number of input examples" means
   `|E⁺| + |E⁻| ≤ N`. Here this is `pos.length + neg.length ≤ N`. The paper gives `E⁺` and `E⁻`
   as sets, and they are encoded as lists. A list with repeated entries counts every entry.
   Inputs with more than `N` examples are no-instances.

2. **Query arity.** The arity `k` is the length of the answer tuple of `q`, and it is part of the
   measured input. The published Corollary 4.15 is stated for CQs of any arity. The paper says
   its complexity analyses assume a fixed arity, but that this is "only necessary for some of the
   upper bounds". The task names the bound on examples as the only fixed part, so the arity is not
   fixed here. The full version (Cor. 4.16) restricts the corollary to Boolean queries. Those are
   the instances where `q` has an empty answer tuple, and they form a subfamily of this problem.

3. **Relevant schema and query language (Remark 3.1).** The schema `S` is the set of relation
   symbols that occur in `q` or in the instances of the examples in `E`. The candidate `q'` and
   the competing queries `q''` range over safe CQs of arity `k` over `S`.
   - A candidate that uses a symbol outside `S` is not a specialization under Remark 3.1, so the
     input is a no-instance.
   - The candidate is not used to determine `S`.

4. **Instances quantified over in `[[·]]`, `⊆` and `⪯^cod`.**
   - These range over all k-ary data examples whose instance is over `S`. Values are natural
     numbers.
   - Every finite instance is isomorphic to one with values in `ℕ`.
   - Facts over symbols outside `S` never affect whether a CQ over `S` holds. So this choice does
     not change the relations.

5. **Relation symbols and arities.** A relation symbol is identified by its name, and its arity
   is the number of arguments.
   - The paper requires each symbol to have a single arity.
   - The well-formedness condition is that no name occurs in `(q, E)` with two different arities.
     Inputs that break this are no-instances.

6. **Other standing assumptions on inputs** (also conditions in `IsYes`, so violating inputs
   are no-instances):
   - `q` and `q'` are CQs, so they must satisfy the safety condition.
   - All examples and `q'` have the same arity as `q`. The paper: "the input queries and examples
     are assumed to be compatible in terms of their arity".

7. **Tuples of data examples.** The tuple of a data example is not required to come from the
   active domain of its instance. This follows the formal definition in Sect. 2: "a database
   instance I together with a k-tuple of values".

8. **CQs with empty body.** A CQ may have an empty body, which the safety condition only allows
   when it is Boolean. The paper's form `α₁,…,αₙ` allows `n = 0`, and its discussion of a
   "most-general" CQ `q⊤` presupposes this for `k = 0`.

9. **Size.** Every natural number (relation name, variable, value) counts as its binary length
   (`max 1 (Nat.size n)`). Each atom, fact, CQ and data example adds 1 for its delimiter. The
   size of an input is the sum of the sizes of `q`, all examples, and `q'`.
