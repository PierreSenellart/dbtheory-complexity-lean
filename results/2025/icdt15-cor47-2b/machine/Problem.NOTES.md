# Notes on Problem.lean

Result formalized: Corollary 4.7(2), second sentence, of "Query Repairs" (ten Cate, Kolaitis,
Lutz; full version arXiv:2501.11162v2): "⪯^cod-generalization-verification … is DP-complete for
a bounded number of input examples". The fixed part is the bound `b` on the number of examples,
so there is one decision problem per `b : ℕ`.

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Fact`, `DB`, `adom` | Sec. 2, "Database Schemas, Instances…": an instance is a finite set of facts `R(a₁,…,aₙ)`; `adom(I)` is the set of values used in `I`. |
| `relSym` | A relation symbol with its associated arity (schema, Sec. 2). See choice 2 below. |
| `DataExample` | Sec. 2: a data example is a database instance together with a tuple of values. |
| `Atom`, `CQ`, `CQ.arity` | Sec. 2, "Conjunctive Queries": `q(x) :− α₁,…,αₙ`, atoms with relation symbols and no constants. |
| `CQ.Safe` | Safety condition: each answer variable occurs in at least one atom. |
| `CQ.eval` | Query output `q(I)` "as usual": images of the answer tuple under assignments mapping every atom to a fact of `I` (homomorphisms from the canonical example). |
| `CQ.den` | `[[q]]`, the set of data examples `(I, a)` with `a ∈ q(I)`. |
| `Contained` | `q₁ ⊆ q₂`: `q₁(I) ⊆ q₂(I)` for all instances `I`. |
| `Examples`, `Fits` | Collection of labeled examples `E = (E⁺, E⁻)` (pair of sets) and "q fits E". |
| `CodLE`, `CodLT` | Definition 4.1 (`q₁ ⪯^cod_q q₂` iff `[[q]] ⊕ [[q₁]] ⊆ [[q]] ⊕ [[q₂]]`) and its strict part `≺_q` (Sec. 3). |
| `Candidate` | The query language `L` = CQs, restricted per Remark 3.1 to CQs using only relation symbols occurring in `(q, E)`, and of the arity of `q`. |
| `GenCond`, `IsCodGeneralization` | Sec. 3, definition of a ⪯-generalization, instantiated with ⪯^cod: (i) `q'` fits `E` and `q ⊆ q'`; (ii) no `q''` with `q'' ≺_q q'` satisfies (i). |
| `Param` | The bound on the number of input examples (fixed part). |
| `Instance` | Input of ⪯-Generalization-Verification (Sec. 3): an annotated CQ `(q, E)` and a CQ `q'`. |
| `WellFormed` | Input assumptions of Sec. 2/3: `q`, `q'` are CQs (safe), queries and examples are compatible in arity, data example tuples consist of values of the active domain (Introduction: "a tuple of values from the active domain of I"). |
| `Instance.numExamples` | Number of input examples, `|E⁺| + |E⁻|`. |
| `IsYes b` | Yes iff the input is well formed, has at most `b` examples, and `q'` is a ⪯^cod-generalization for `(q, E)`. |
| `size` | Standard encoding length of the input. |

## Modeling choices

1. **Values and variables** are natural numbers. Database instances quantified over in `[[·]]`
   and in containment range over all finite sets of facts over ℕ.
2. **Schema.** The paper's schema is a set of relation symbols, each with an arity. A relation
   symbol is encoded as a pair `(name, arity)`; a fact/atom is `(name, args)` and uses the symbol
   `(name, args.length)`. Hence facts with the same name and different numbers of arguments are
   facts over different relation symbols, and every input is over a valid schema (the set of
   symbols it uses); no separate schema is part of the input.
3. **Definition of generalization.** The official definition (Sec. 3 with Definition 4.1,
   proximity pre-order ⪯^cod) is used, not the equivalent characterizations of Proposition 4.2
   or Theorem 4.4.
4. **Competitor queries `q''`** (and `q'` itself) range over safe CQs of the arity of `q` that
   use only relation symbols occurring in `(q, E)` (Remark 3.1; "we assume q has the same arity
   as the data examples"). The paper's `L` is "the class of CQs".
5. **Empty bodies** are allowed (the paper uses "the empty Boolean CQ q∅" in Sec. 5); for
   arity > 0 safety forces a non-empty body. Answer-variable lists may contain repetitions
   (as in the paper's examples such as `q₂(x, x)`). Bodies are lists of atoms; repetitions and
   order are semantically irrelevant.
6. **Ill-formed inputs are no-instances** (put into `IsYes` via `WellFormed`, not into the type):
   `q` or `q'` not safe; `q'` of a different arity than `q`; an example whose tuple length
   differs from the arity of `q`, or whose tuple contains a value outside the active domain of
   its instance.
7. **Bounded number of examples.** `E⁺` and `E⁻` are finite sets (`Finset`), and the number
   of examples is `|E⁺| + |E⁻|`; the bound `b` is part of `Param` and the condition
   `|E⁺| + |E⁻| ≤ b` is in `IsYes`, so inputs with more examples are no-instances of the
   problem for `b`. Both positive and negative examples count.
8. **Query arity.** The paper (Sec. 3) says that its complexity analyses assume a fixed query
   arity, "only necessary for some of the upper bounds in Section 4.2". Since this result is in
   Sec. 4.1 and the task designates the example bound as the fixed part, the arity is part of
   the measured input (`Instance`), not of `Param`.
9. **Size.** Each number (relation name, value, variable) counts its binary length
   (`max 1 (Nat.size n)`), plus one unit per list entry and per fact/atom/example/query as
   separator overhead. The size of `Param` (the bound) is not measured.
