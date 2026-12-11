# Notes on `Problem.lean`

Formalized result: Corollary 4.7(1), second sentence, of ten Cate, Kolaitis, Lutz,
*Query Repairs* (full version, p. 10): "⪯^cod-generalization-existence … For inputs
consisting of a bounded number of examples, it is coNP-complete." There is one decision
problem for each bound `b` on the number of examples. Only the problems are defined.
The result itself is not stated, and nothing about complexity is stated.

## Definitions and their source in the paper

| Lean | Paper |
|---|---|
| `Fact`, `DB` | Sec. 2, "Database Schemas, Instances…": a database instance is a finite set of facts `R(a₁,…,aₙ)`. |
| `DataExample` | Sec. 2: a data example is a pair `(I, a)` of an instance and a tuple of values. |
| `CQ` | Sec. 2, "Conjunctive Queries": `q(x) :- α₁,…,αₙ`. The atoms use no constants. |
| `Instance` | Sec. 3: an annotated CQ `(q, E)` with `E = (E⁺, E⁻)`. This is the input of ⪯-generalization-existence. |
| `Param` | The bound on the number of input examples, `|E⁺| + |E⁻|` ("inputs consisting of a bounded number of examples"). |
| `Answers q I a` | `a ∈ q(I)`. The paper says this is "defined as usual" (Sec. 2). It is formalized as the existence of an assignment of the variables that sends the answer variables to `a` and every atom to a fact of `I`. |
| `Schema`, `Schema.Functional`, `DB.Over` | Sec. 2: a schema is a set of relation symbols, each with an arity. An instance over `S` uses only those symbols, with those arities. |
| `CQ.IsCQ S k q` | A `k`-ary CQ over `S` that satisfies the safety condition (Sec. 2). |
| `denot` | `[[q]]`, the set of data examples `(I, a)` with `a ∈ q(I)` (Sec. 2). |
| `Contained` | `q₁ ⊆ q₂`: `q₁(I) ⊆ q₂(I)` for all instances `I` (Sec. 2). |
| `CodLE`, `CodLT` | Definition 4.1, `q₁ ⪯^cod_q q₂` iff `[[q]] ⊕ [[q₁]] ⊆ [[q]] ⊕ [[q₂]]`. `CodLT` is `≺_q` (Sec. 3). |
| `Fits` | Sec. 2: `q` fits `E = (E⁺, E⁻)`. |
| `Instance.schema` | Remark 3.1: the relation symbols occurring in `(q, E)`. |
| `Instance.WellFormed` | Sec. 3: "the input queries and examples are assumed to be compatible in terms of their arity". Sec. 2 also requires the input to be a CQ over a schema, so it must be safe and each symbol must have a single arity. |
| `Instance.GenCandidate`, `Instance.IsCodGeneralization` | Sec. 3, the definition of a ⪯-generalization for `(q, E)`: conditions (i) and (ii), with `⪯ = ⪯^cod` and `L` = CQs. |
| `IsYes b x` | ⪯-Generalization-Existence (Sec. 3, "defined in the expected way" from ⪯-Repair-Existence), restricted to inputs with at most `b` examples. |
| `size` | The standard encoding length of `(q, E)`. |

## Modeling choices

1. **Fixed part.** `Param = ℕ` is the bound `b`, and `IsYes b x` requires
   `|E⁺| + |E⁻| ≤ b`. Following the task statement, the bound counts positive and
   negative examples together. The canonical example `e_q` is not an input example,
   so it is not counted. `E⁺` and `E⁻` are sets (`Finset`), as in the paper, so the
   count is the number of distinct examples in each set.
2. **Query arity is not fixed.** Sec. 3 says the complexity analyses assume a fixed query
   arity `k`. It also says this is "only necessary for some of the upper bounds in
   Section 4.2", and Corollary 4.7 is in Section 4.1. The task names only the bound on
   the number of examples as the fixed part. So `k` is part of the measured input: it is
   the length of the head of `q`.
3. **Restrictions on inputs moved into `IsYes`.** `Instance` holds data only. An input
   that is not a well-formed annotated CQ is a no-instance (`Instance.WellFormed`). The
   same holds for an input with more than `b` examples. Well-formed means:
   - each relation symbol occurs with a single arity in `q` and in the examples;
   - `q` is safe;
   - every example tuple has the arity of `q`.
4. **Symbols, variables and values** are all natural numbers. CQ atoms and database facts
   share the representation `ℕ × List ℕ`. For an atom, the list holds variables. The
   answer-variable list may contain repetitions, as in the paper's `q(x, x) :- …`. A
   0-ary head gives a Boolean CQ.
5. **The schema is not fixed.** The paper does not fix a schema for this result, so the
   schema is taken to be the relation symbols occurring in `(q, E)`, with their arities
   (`Instance.schema`, from Remark 3.1). Both the candidate generalization `q'` and the
   competitor `q''` in condition (ii) range over CQs over this schema, with the arity of
   `q`.
6. **Semantic notions** (`[[·]]`, containment, `⪯^cod`) quantify over database instances
   over this schema, and over tuples of length `k`. The paper takes `S` to be "the
   relevant schema". Quantifying over instances that use other symbols, or ill-formed
   tuples, would give the same relations for CQs over `S`. The reason is that such
   facts never take part in evaluating these CQs.
7. **Input example tuples.** Sec. 2 defines a data example as an instance with a
   `k`-tuple of values. The introduction's informal description says "a tuple of values
   from the active domain of I". The formal Sec. 2 definition is followed: an input tuple
   is not required to come from the active domain. A positive example whose tuple is not
   in the active domain can never be fitted by a safe CQ, and a negative one is always
   fitted.
8. **Query evaluation** is by assignments `h : ℕ → ℕ` of the variables. Because of
   safety, every `a ∈ q(I)` is a tuple over `adom(I)`, as the paper requires.
9. **Size.** Each natural number (relation symbol, variable, value) counts as the length
   of its binary representation, `max 1 (Nat.size n)`. Every tuple entry, tuple, fact
   and set adds one delimiter. The size of `(q, E)` is the size of `q` (head plus atoms)
   plus the sizes of all examples, plus one. This is linear in the usual encoding
   length.
