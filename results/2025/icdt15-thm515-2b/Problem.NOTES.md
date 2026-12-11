# Notes on `Problem.lean`

Formalized result: Theorem 5.15(2), second sentence, of the ICDT 2025 paper (Theorem 5.17(2)
in the full version): "⪯^edit-dist-repair-existence is coNP-complete for inputs that consist
of a bounded number of examples". There is one decision problem for each bound `b`. The
result itself is not stated.

## Declarations and the paper definitions they formalize

| Lean | Paper |
|---|---|
| `Atom` | relational atom `R(u₁,…,uₙ)` of a CQ / fact `R(a₁,…,aₙ)` of an instance (Sec. 2) |
| `CQ` | k-ary conjunctive query `q(x) :- α₁,…,αₙ` (Sec. 2, "Conjunctive Queries") |
| `DataExample` | data example `(I, a)` (Sec. 2) |
| `Param` | the bound on the number of examples (Thm 5.15(2)) |
| `Instance` | annotated CQ `(q, E)`, `E = (E⁺, E⁻)` (Sec. 3) — the input of ⪯-Repair-Existence |
| `numBits`, `listSize`, `atomSize`, `cqSize`, `exampleSize`, `size` | standard encoding size (not defined in the paper) |
| `Atom.map` | applying a variable renaming / homomorphism to an atom |
| `adom` | active domain `adom(I)` (Sec. 2) |
| `IsHom`, `HomTo` | homomorphism `h : e → e'` and `e → e'` (Sec. 2, "Homomorphism") |
| `IsCoreExample` | "`e` is a core: every homomorphism `e → e` is surjective" (Sec. 2) |
| `IsCoreOf` | `core(e)`: subinstance `I' ⊆ I` with `(I', a)` a core, homomorphically equivalent to `(I, a)` (Sec. 2) |
| `CQ.canonicalFacts` | facts `I_q` of the canonical example `e_q = (I_q, ⟨x₁,…,x_k⟩)` (Sec. 2) |
| `CQ.Answers` | `a ∈ q(I)` (standard CQ semantics, Sec. 2) |
| `CQ.Fits` | "`q` fits `E`" (Sec. 2) |
| `CQ.Safe` | safety condition (Sec. 2) |
| `editDistValues`, `editDist` | Definition 5.4 (edit distance for CQs) |
| `EditDistLE`, `EditDistLT` | Definition 5.2, pre-order `⪯^dist_q` induced by `dist = edit-dist`, and its strict part `≺_q` (Sec. 3) |
| `Instance.Atoms`, `Instance.WellFormed` | input assumptions: schema, arity compatibility (Sec. 2, 3), repetition-free answer variables (Sec. 5.1) |
| `Instance.Candidate` | the query language `L` of candidate repairs: CQs of the same arity, with repetition-free answer variables (Sec. 5.1), over the relation symbols occurring in `(q, E)` (Remark 3.1) |
| `Instance.IsRepair` | "⪯-repair for `(q, E)`" (Sec. 3) with `⪯ = ⪯^edit-dist` |
| `Instance.numExamples` | the number of examples `|E⁺| + |E⁻|` |
| `IsYes` | ⪯^edit-dist-Repair-Existence (Sec. 3) restricted to inputs with at most `b` examples |

## Modeling choices

1. **Fixed part.** `Param = ℕ` is the bound `b` on the number of examples. The restriction
   "the input consists of a bounded number of examples" is formalized as
   `|E⁺| + |E⁻| ≤ b`, a condition in `IsYes` (inputs with more than `b` examples are
   no-instances). Examples are counted as elements of the sets `E⁺` and `E⁻`, which are
   `Finset`s, so no example is counted twice within `E⁺` or within `E⁻`.
2. **Query arity.** Sec. 3 says that complexity analyses assume a fixed query arity `k`,
   "only necessary for some of the upper bounds in Section 4.2". Following the task
   statement (the fixed part is the bound on the number of examples), `k` is not part of
   `Param`; it is the length of the answer-variable tuple of the input query, and is
   measured as part of the instance.
3. **Encoding.** Variables, values (constants of the instances) and relation symbols are
   natural numbers. A relation symbol's arity is not stored separately; it is the length of
   the argument list. The schema `S` is the set of relation symbols occurring in `(q, E)`
   (Remark 3.1); `WellFormed` requires each symbol to occur with a single arity throughout
   `(q, E)`.
4. **Input conditions placed in `IsYes`** (via `Instance.WellFormed`): the input query is
   safe (Sec. 2) and has a repetition-free sequence of answer variables (Sec. 5.1 restricts
   attention to such CQs); all example tuples have the query's arity ("the input queries and
   examples are assumed to be compatible in terms of their arity", Sec. 3); and every relation
   symbol is used with one arity (instances and queries are over a schema). Inputs violating
   these are no-instances.
5. **Query body.** The body is a list of atoms (a CQ is an expression `α₁,…,αₙ`); its
   canonical example uses the set of these atoms. Repetitions in the body therefore do not
   change semantics or edit distance; they only count in `size`.
6. **Example tuples.** The paper (Sec. 2) defines a data example as an instance with a
   k-tuple of values; the tuple is not required to lie in `adom(I)` (the introduction mentions
   active-domain values informally). We do not impose this; it is not needed for the
   definitions, and a positive example whose tuple leaves `adom(I)` simply admits no fitting
   safe CQ.
7. **Homomorphisms** are represented by total functions `ℕ → ℕ`; only their values on the
   active domain and on the distinguished tuple matter. "Surjective" in the definition of a
   core means onto `adom(I)`.
8. **Edit distance.** Following Definition 5.4 of the full version,
   `edit-dist(q₁,q₂) = min_ρ |core(e_{q₁}) ⊕ ρ(core(e_{q₂}))|` over bijective variable
   renamings `ρ` (here permutations of `ℕ`) with `ρ(yᵢ) = xᵢ`. (The conference version writes
   `core(e_{ρ(q₂)})`, which is the same set up to the choice of core.) Since `core(e)` is unique
   only up to isomorphism, `editDistValues` lets the cores range over all cores of the
   canonical examples; the minimum, taken with `sInf`, is the paper's value. All CQs to which
   it is applied (the input query and the candidates) are safe, have repetition-free answer
   variables of the same length, so the set is non-empty.
9. **Candidate space `L`.** Repairs and the competing CQs `q''` range over CQs (no
   constants) that are safe, have repetition-free answer variables (Sec. 5.1), the arity of
   `q`, and use only relation symbols occurring in `(q, E)` with their arity there
   (Remark 3.1).
10. **Repair.** `q'' ≺_q q'` is defined as in Sec. 3 (`q'' ⪯_q q'` and not `q' ⪯_q q''`),
    with `⪯_q` given by Definition 5.2 for `edit-dist`. `IsYes` asks for the existence of a
    repair as defined, not for the existence of a fitting CQ.
11. **Size.** Each number (variable, value, relation symbol) is counted by the length of its
    binary representation (at least 1), plus one unit per list entry, atom, and example as a
    separator. The size of an instance is the sum of the sizes of the query and of all
    examples. The bound `b` is not measured.
