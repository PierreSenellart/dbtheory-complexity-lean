# Notes on `Problem.lean`

Target result: Theorem 3.3 of *Complexity of Evaluating GQL Queries* (Figueira, Lin,
Peterfreund, ICDT 2026): "The data complexity of the evaluation problem for
restrictor-free GQL queries is NL-complete."

The evaluation problem (Section 1 and Appendix A.1 of the full version) is: given a GQL query
`Q`, a property graph `G` and a candidate tuple `t̄`, decide whether `t̄ ∈ ⟦Q⟧^G`. For data
complexity the query `Q` is fixed (`Param`). The graph and the tuple are the measured input
(`Instance`). There is one decision problem `IsYes Q` for each restrictor-free query `Q`.

References are to the published version (paper.txt), Section 2; the full version has the same
definitions.

## Correspondence of definitions

| Lean | Paper |
|---|---|
| `Var`, `Label`, `Key`, `PVal` | the countably infinite sets `Vars`, `L`, `K`, `P` (§2, "Property Graphs", §2.1) |
| `Obj`, `Value` | `N ∪ E` (the values of assignments `μ`), and `N ∪ E ∪ P` (the values of `μ_Ω`) |
| `Graph`, `Graph.WellFormed`, `Graph.IsObj`, `Graph.propOf` | property graph `(N, E, src, tgt, prop, lbl)` (§2) |
| `Path`, `Path.src/tgt/len/append`, `Path.concatAll` | paths `n₀e₀n₁⋯nₖ`, `src(p)`, `tgt(p)`, `len(p)`, `p₁ ∥ p₂` and `p₁p₂` (§2.2) |
| `Mapping`, `Mapping.empty/bind/Compat/join` | partial assignments `μ : Vars → N ∪ E`, `∅`, `{x ↦ o}`, `μ₁ ∼ μ₂`, `μ₁ ⋈ μ₂` (§2.2) |
| `Cond`, `Cond.fv`, `Cond.eval` | conditions `θ` (§2.1), their free variables (full version, App. B.1), and their semantics (Figure 2) |
| `PathPattern`, `PathPattern.fv` | path patterns `π` and `fv(π)` (§2.1) |
| `PathPattern.WellFormed` | the side conditions `fv(π₁) = fv(π₂)` for `+` and `0 ≤ n ≤ m ≤ ∞` (§2.1), and `fv(θ) ⊆ fv(π)` for `π⟨θ⟩` (full version, App. B.1: "the semantics of `π⟨θ⟩` is only defined when `fv(θ) ⊆ fv(π′)`") |
| `powPaths` | `⟦π⟧^G_k` (Figure 2) |
| `PathPattern.sem` | `⟦π⟧^G` (Figure 2) |
| `Attr` | elements `x` and `x.k` of output lists `Ω`, which are the attributes of `sch(R_{π_Ω}) = Ω` |
| `Compatible`, `projectOmega` | "μ compatible with Ω" and `μ_Ω` (§2.2) |
| `SelCond`, `SelCond.eval` | selection conditions `θ := x = y \| θ ∨ θ \| θ ∧ θ \| ¬θ` (§2.1) |
| `Query`, `Query.sch`, `Query.WellFormed`, `Query.eval` | GQL queries `Q := R_{ρ̄π_Ω} \| Q ∪ Q \| Q × Q \| Q \ Q \| π_x̄ Q \| σ_θ Q`, `sch(Q)`, and the relational-algebra semantics (§2.1, §2.2) |
| `Param` | a well-formed restrictor-free GQL query (§3.1) |
| `Instance` | a property graph and a candidate tuple |
| `size` | encoding length of the instance |
| `IsYes` | the evaluation problem: `t̄ ∈ ⟦Q⟧^G` |

## Modeling choices

1. **Restrictor-freeness.** The paper calls a query restrictor-free if no output pattern in it
   is prefixed by a restrictor (§3.1). The syntax `Query.pat π Ω` therefore has no restrictor
   field, so every `Query` is restrictor-free. The restrictors `shortest`, `simple`, `trail`
   and their semantics are not formalized because they cannot occur in `Param`.

2. **Encoding of the infinite sets.** `N`, `E`, `L`, `P`, `K` and `Vars` are all
   represented by `ℕ`. The paper requires `N`, `E` and `P` to be pairwise disjoint. This is
   enforced by the constructor tags of `Obj` (`node`/`edge`) and `Value` (`node`/`edge`/`data`).
   So a node is never equal to an edge or to a property value, for example in a selection
   `x = y`. Labels, keys and variables only appear in positions of their own sort. String-valued
   properties and labels (such as "Leerdam" or `BikeLane`) are represented by natural-number codes.

3. **Representation of a property graph (measured data).** A graph is four lists: node ids,
   edge triples `(e, src(e), tgt(e))`, property triples `(o, k, v)`, and label pairs `(o, ℓ)`.
   The paper requires `src`, `tgt` to be functions into `N^G`, `prop` to be a partial function
   on `(E^G ∪ N^G) × K`, and `lbl ⊆ (E^G ∪ N^G) × L`. These requirements are not types in
   `Instance`: they form `Graph.WellFormed`, which is a conjunct of `IsYes`. Lists that violate
   them are no-instances. Repeated entries in the lists are allowed and do not matter (the
   lists are read as sets). `Graph.propOf` reads `prop(o, k)` from the first matching triple,
   which under `WellFormed` is the unique one.

4. **Candidate tuple (measured data).** The paper's relations are sets of named tuples
   (`μ_Ω : Ω → N ∪ E ∪ P`). Semantically, a tuple is a partial map `Attr → Option Value`
   whose domain is the schema. In the input, the candidate tuple is a list of values that
   follows the order of the list `Query.sch Q`. `IsYes` requires the list's length to equal the
   number of attributes of `sch(Q)`. Otherwise the input is a no-instance. `sch` is computed as
   a duplicate-free list:
   - `Ω.dedup` for output patterns. An `Ω` with repeated elements yields one attribute per
     distinct element, since `μ_Ω` is a function on the elements of `Ω`.
   - the left operand's schema for `∪` and `\`.
   - concatenation for `×`.
   - `x̄.dedup` for `π_x̄`.
   - unchanged for `σ_θ`.

   This ordering is only a convention for listing the tuple's components; it does not affect
   the semantics.

5. **Attributes in projection and selection.** The paper writes `π_x̄` and `σ_θ` with
   `x̄`, `x, y` "in Vars", but the schema of an output pattern is `Ω`, whose elements may be of
   the form `x.k`. The paper also says the operators have "the usual semantics" of relational
   algebra. We therefore let projection and selection use any schema attribute (`Attr`, i.e.
   `x` or `x.k`). This is how we read "Vars" in the RA grammar: as the attribute names of the
   schema.

6. **Well-formedness of relational algebra.** The paper defines the schema "in the standard
   way (see [1])". Following the standard named relational algebra (Abiteboul–Hull–Vianu):
   - `∪` and `\` require equal schemas (as sets);
   - `×` requires disjoint schemas, and its result merges the two named tuples;
   - `π_x̄` requires `x̄ ⊆ sch(Q)`;
   - `σ_θ` requires that the attributes of `θ` lie in `sch(Q)`.

   These conditions, together with those on path patterns (`fv(π₁) = fv(π₂)` for `+`,
   `n ≤ m` for repetition, `fv(θ) ⊆ fv(π)` for filters), form `Query.WellFormed`. `Param`
   bundles a query with a proof of it. They restrict the fixed part of the input (the query),
   not the measured part.

7. **Optional variables and anonymous patterns.** Node and edge patterns carry an
   `Option Var`. Anonymous patterns produce the empty assignment and have no free variables
   (`fv(()) = ∅`), consistent with the translation in App. B.1 of the full version.

8. **Repetition.** `π^{n..m}` stores `n : ℕ` and `m : Option ℕ` (`none` = `∞`). Its semantics
   is `⋃_{i=n}^{m} ⟦π⟧_i` with the empty assignment, as in Figure 2:
   - `⟦π⟧_0` is the set of single-node paths `(n)`, `n ∈ N^G`;
   - for `k > 0`, `⟦π⟧_k` is the set of concatenations `p₁⋯p_k` of paths matching `π`, where
     consecutive paths must be concatenable (`pᵢ ∥ pᵢ₊₁`). This is implicit in the paper's
     notation `p₁⋯p_k`.

   The assignments `μᵢ` of the iterations are unconstrained and discarded, as the paper
   stresses ("the semantics of repetition deliberately ignores variables inside the repeated
   subpattern").

9. **Atomic condition `x.k = x'.k'`.** Figure 2 sets it to ⊤ "if
   `prop(μ(x),k) = prop(μ(x'),k')`", and `prop` is partial. We read this as "both values are
   defined and equal". This is the reading of the FO translation in the full version (App. B.1:
   `∃p prop(x,a,p) ∧ prop(y,b,p)`), and it fits the paper's statement that relations contain
   no null values. Negation is classical two-valued negation, as in Figure 2.

10. **Atomic condition `ℓ(x)`.** This holds iff `(μ(x), ℓ) ∈ lbl` ("ℓ ∈ lbl(μ(x))" in the
    published Figure 2; footnote: "checks whether x is labeled with ℓ").

11. **No constants in conditions.** The formal grammar of conditions (§2.1) is
    `x.k = x'.k' | ℓ(x) | ∨ | ∧ | ¬`, and we follow it exactly. The introduction's examples use
    comparisons with constants (`x.name = "Leerdam"`), and the full version's App. B.1 lists
    `fv(x.a = c)`. Neither is part of the formal grammar, so such atoms are not included.

12. **Paths.** A path is stored as its first node and the list of `(edge, next node)` steps.
    Paths are only built by the semantics, from atomic patterns that use edges of `G`
    traversed forwards or backwards, so they are paths of `G` by construction. No separate
    path-validity predicate is needed.

13. **Size.** `size` is the total length of the binary representations of all the numbers in
    the instance, using `bits n = ⌊log₂ n⌋ + 1` (so `bits 0 = 1`). It adds one unit per list
    entry, plus one or two tag bits for the sort of each `Obj`/`Value`. The paper gives no
    numbers in unary.
