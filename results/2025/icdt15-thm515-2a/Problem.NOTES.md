# Notes on `Problem.lean`

The result is Theorem 5.15, item 2, first sentence, of the conference paper
(`paper.txt`). In the full version (`full-version.txt`) it is Theorem 5.17(1):
"⪯^edit-dist-repair-existence is coNExpTime-complete". The problem is
`⪯-Repair-Existence` from Section 3 ("Input: an annotated CQ (q, E). Output: Yes
if there is a ⪯-repair for (q, E)"), instantiated with the proximity pre-order
⪯^edit-dist of Section 5.1.

## Correspondence of definitions

| Lean | Paper |
|---|---|
| `Atom` | relational atom `R(x₁,…,xₙ)` / fact `R(a₁,…,aₙ)` (Sec. 2) |
| `CQ` | conjunctive query `q(x) :- α₁,…,αₙ` (Sec. 2, "Conjunctive Queries") |
| `DataExample` | data example `(I, a)`: a database instance plus a tuple of values (Sec. 2) |
| `Instance` | annotated CQ `(q, E)` with `E = (E⁺, E⁻)` (Sec. 3) |
| `CQ.Answers q I a` | `a ∈ q(I)` (standard CQ semantics) |
| `CQ.Fits` | "q fits E" (Sec. 2) |
| `IsHom`, `HomTo` | homomorphism of data examples `e → e'` (Sec. 2) |
| `adom` | `adom(I)` |
| `IsCore`, `IsCoreOf` | "e is a core" and "core(e)" (Sec. 2) |
| `CQ.canon` | the instance `I_q` of the canonical example `e_q = (I_q, ⟨x⟩)` |
| `EditDistLE q₁ q₂ n` | `edit-dist(q₁, q₂) ≤ n` (Definition 5.4) |
| `ProxLE q q₁ q₂` | `q₁ ⪯^edit-dist_q q₂`, i.e. `edit-dist(q, q₁) ≤ edit-dist(q, q₂)` (Definition 5.2) |
| `StrictlyCloser` | `q₁ ≺_q q₂` (Sec. 3) |
| `Instance.IsCandidate` | membership in the query language L: CQs (Sec. 3), repetition-free answer variables (Sec. 5.1), relation symbols from `(q, E)` only (Remark 3.1), safe (Sec. 2), same arity as `q` |
| `Instance.IsRepair` | ⪯-repair for `(q, E)` (Sec. 3): (i) fits E, (ii) no `q''` in L that fits E with `q'' ≺_q q'` |
| `Instance.WellFormed` | the input conventions: a fixed schema, a safe input CQ with repetition-free answer variables (Sec. 5.1), and examples whose arity matches the query (Sec. 3) |
| `IsYes` | yes-instances of ⪯^edit-dist-repair-existence |
| `size` | size of the input encoding |

## Modeling choices

1. **Encoding.** Relation symbols, variables, and values are natural numbers.
   Database instances and query bodies are lists, and they are read as sets:
   fitting only tests membership, and cores and edit distance use
   `List.toFinset`.
2. **No explicit schema.** The schema is implicit in the input. The paper only
   uses the relation symbols occurring in `(q, E)` (Remark 3.1). The arity of a
   symbol is the arity of its occurrences. `WellFormed` requires every symbol to
   be used with one arity. Candidate repairs may use only symbols that occur in
   `(q, E)`, with that same arity (`HasSymbol`). This is how Remark 3.1 restricts
   repairs.
3. **Input conditions are in `IsYes`, not in `Instance`.** An input is a
   no-instance if it violates any of the following:
   - some relation symbol is used with two different arities;
   - `q` has repeated answer variables (Section 5.1 limits edit distance to such
     CQs, so the query language of the repair notion is limited to them too);
   - `q` is unsafe (Section 2 requires CQs to be safe);
   - some example's tuple length differs from the arity of `q` (Section 3 says
     "the input queries and examples are assumed to be compatible in terms of
     their arity").
4. **Query language for repairs.** Both the repair `q'` and every competitor
   `q''` range over the same class (`IsCandidate`). This class contains the safe
   CQs with repetition-free answer variables, the arity of `q`, and only symbols
   from `(q, E)`.
5. **Arity is part of the input.** Section 3 says complexity analyses assume a
   fixed query arity `k`. It also says this is "only necessary for some of the
   upper bounds in Section 4.2". So the arity is not fixed here; it is the length
   of `q`'s answer-variable list.
6. **Tuples of examples.** Section 2 defines a data example as an instance plus
   a k-tuple of values, so tuple values are not required to be in `adom(I)`.
   For a safe CQ, `a ∈ q(I)` can only hold when every value of `a` is in
   `adom(I)`. So, given the safety requirement in point 3, this choice changes
   nothing.
7. **Homomorphisms as total maps.** Homomorphisms and query assignments are
   modeled as maps `ℕ → ℕ`. Only their values on the active domain and on the
   distinguished tuple matter. A core is required to have only endomorphisms
   that are surjective onto its active domain.
8. **Edit distance without a numeric value.** Lean never computes
   `edit-dist(q₁, q₂)` as a number. `EditDistLE q₁ q₂ n` says that some core
   `C₁` of `e_{q₁}`, some core `C₂` of `e_{q₂}`, and some permutation `ρ` of the
   variables with `ρ(yᵢ) = xᵢ` give `|C₁ ⊕ ρ(C₂)| ≤ n`. Then
   `q₁ ⪯_q q₂` is defined as "for all n, edit-dist(q, q₂) ≤ n implies
   edit-dist(q, q₁) ≤ n". This is exactly `edit-dist(q,q₁) ≤ edit-dist(q,q₂)`.
   The paper writes core(e) as if it were unique, but cores are only unique up
   to isomorphism fixing the distinguished tuple. So the definition takes the
   minimum over all core choices as well as over renamings. This gives the same
   value: an isomorphism between two cores extends to a permutation of ℕ, which
   can be folded into `ρ`.
9. **Size.** `size` adds up the binary lengths (`⌊log₂ n⌋ + 1`) of every
   relation symbol, variable, and value in the query and in all examples, plus 1
   per query and per example. So it is the length of a standard textual encoding
   of the annotated CQ.
