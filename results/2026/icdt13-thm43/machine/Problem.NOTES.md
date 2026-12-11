# Notes on `Problem.lean`

Formalized result: Theorem 4.3 of *Complexity of Evaluating GQL Queries* (Figueira, Lin,
Peterfreund), restrictor-free case: for each `M ∈ {M_{ℕ,+,<}, M_{ℝ,+,≤}, M_{ℝ,+,×,≤}}`,
it concerns the evaluation problem for a Boolean restrictor-free GQL query `Q` with an
`M`-data type, under data complexity. There is one decision problem per pair `(M, Q)`
(`Param`). Its input is a property graph (`Instance`).

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `DataType` (`lia`, `lra`, `rof`) | The three structures of Section 4: `M_{ℕ,+,<} = ⟨ℕ,0,1,+,≤⟩`, `M_{ℝ,+,≤} = ⟨ℝ,0,1,+,≤⟩`, `M_{ℝ,+,×,≤} = ⟨ℝ,0,1,+,·,≤⟩` |
| `DataType.Dom`, `zero`, `one`, `add`, `le` | Domain `D` and interpretation of the vocabulary of `M` |
| `FunSym`, `FunSym.interp` | Function names `fᵐ` of the vocabulary of `M` (`0`, `1`, `+`, and `·` for `M_{ℝ,+,×,≤}` only) |
| `RelSym`, `RelSym.interp` | Relation names `Rᵐ` of the vocabulary of `M` (`≤`) |
| `DataType.Const`, `constVal` | `M`-definable constants `c` in `M`-terms (Sec. 4.1/4.2) |
| `Obj` | Elements of the disjoint sets of node and edge identifiers `N`, `E` |
| `ValueCode`, `Decodes` | Property values. These are elements of `D`, natural or rational, (the `M`-embedded structures of Sec. 4.1 / App. C.1), encoded finitely |
| `PropertyGraph` | Property graph `(N^G, E^G, src, tgt, prop, lbl)` (Sec. 2) |
| `PropertyGraph.Valid` | The conditions that `src`, `tgt` are functions `E^G → N^G`, `prop : (E^G ∪ N^G) × K → P` is a partial function, `lbl ⊆ (E^G ∪ N^G) × L`, and property values are `M`-definable |
| `PropertyGraph.PropVal` | `prop^G(o,k) = d` |
| `MTerm` | `M`-terms `χ := x.a | c | y | fᵐ(χ₁,…,χₘ)` (Sec. 4.2) |
| `Cond` | Conditions `θ := x.k = x'.k' | ℓ(x) | θ∨θ | θ∧θ | ¬θ` (Sec. 2.1), extended with `M`-conditions `Rᵐ(χ₁,…,χₘ)` (Sec. 4.2), plus `∃y θ` (see choice 3 below) |
| `Pattern` | Path patterns `(x) | −x→ | ←x− | π₁π₂ | π₁+π₂ | π^{n..m} | π⟨θ⟩` (Sec. 2.1) |
| `Attr` | Elements `x` and `x.k` of return lists `Ω` (the attributes of the output relations) |
| `SelCond` | Selection conditions `θ := x = y | θ∨θ | θ∧θ | ¬θ` of the relational-algebra layer |
| `Query` | `Q := R_{πΩ} | Q∪Q | Q×Q | Q\Q | π_x̄ Q | σ_θ Q` with restrictor-free output patterns `π_Ω` |
| `MTerm.fv`, `Cond.fv`, `Pattern.fv` | `fv(·)` (Sec. 2.1; `fv(θ)` from App. B.1) |
| `Pattern.WF` | Side conditions of the syntax: `fv(π₁)=fv(π₂)` for `+`, `0 ≤ n ≤ m ≤ ∞`, `fv(θ) ⊆ fv(π)` for `π⟨θ⟩` (App. B.1) |
| `Query.sch`, `Query.WF` | `sch(Q)` and the standard schema requirements of relational algebra ([1], cited by the paper) |
| `Path`, `Path.tgt`, `Path.append` | Paths `n₀e₀n₁⋯e_{k−1}n_k`, `tgt(p)`, concatenation `p₁p₂` when `p₁ ∥ p₂` (Sec. 2.2) |
| `Assignment`, `single`, `Compat`, `join` | Partial maps `μ : Vars → N ∪ E`, `{x ↦ o}`, `μ₁ ∼ μ₂`, `μ₁ ⋈ μ₂` (Sec. 2.2) |
| `TermDen`, `CondHolds` | `⟦θ⟧^G_μ` (Figure 2), with `M`-terms and `M`-conditions interpreted inside `M` (Sec. 4.2) |
| `IterSem` | `⟦π⟧^G_k` (Figure 2) |
| `PatSem` | `⟦π⟧^G` (Figure 2) |
| `Val`, `AttrVal` | Values in `N ∪ E ∪ P` and `μ_Ω(ω)` (Sec. 2.2) |
| `Tuple`, `SelHolds`, `QuerySem` | `⟦π_Ω⟧^G = {μ_Ω | (p,μ) ∈ ⟦π⟧^G, μ compatible with Ω}`, and standard relational-algebra semantics in the named perspective |
| `Param` | The fixed part: `M`, and a Boolean restrictor-free query `Q` with an `M`-data type |
| `Instance` | The measured part: the property graph `G` |
| `size` | Size of the standard encoding of `G` |
| `IsYes` | Evaluation problem: is the (empty) candidate tuple in `⟦Q⟧^G`? (Sec. 1: "given … a property graph G, and a candidate tuple t̄, determine whether t̄ belongs to the result of evaluating Q over G") |

## Modeling choices

1. **Restrictor-free syntax.** `Query` has no restrictors at all: output patterns are
   pairs `(π, Ω)`. So `Query M` contains exactly the restrictor-free queries ("no output
   pattern is prefixed by restrictors", Sec. 3.1). The semantics of `simple`, `trail`,
   and `shortest` is therefore not formalized.

2. **Boolean queries.** A query is Boolean when its schema is empty (`Q.sch = ∅`). Then
   the only candidate tuple is the empty tuple, and the instance is just the graph `G`.
   The query is true on `G` when the empty tuple belongs to `⟦Q⟧^G`, i.e. when the result
   is non-empty. The Boolean condition and well-formedness (`Query.WF`) are proof fields
   of `Param`, because the paper restricts the fixed part to such queries.

3. **Variables `y` over the domain of `M`.** The grammar of Sec. 4.2 contains
   variables `y` that range over the domain of `M`, but it gives no binder for them. The
   paper's introduction (Corollary 3: "GQL extended with unrestricted quantification over
   S") and the logics of Sec. 4.1 / App. C.1 (`FO[HTC][M]`, with unrestricted quantifiers
   over `D`) state the intended language. I therefore added the quantifier `∃y θ`
   (`Cond.ex`), which ranges over the whole domain of `M` (all of `ℕ` or all of `ℝ`), not
   only over definable elements. `∀` is expressible as `¬∃¬`. A condition used in a filter
   must have no free `y`-variables (`Cond.mvars = ∅` in `Pattern.WF`). The semantics then
   uses an arbitrary initial valuation (constantly `0`), and for well-formed queries the
   choice does not matter. GQL variables `x` and `M`-variables `y` are separate sorts,
   both indexed by `ℕ`.

4. **Undefined properties.** A term `x.a` denotes `prop(μ(x), a)`. An atom
   (`x.k = x'.k'` or `R(χ₁,…,χₘ)`) holds only if all its property terms are defined and
   the relation holds. This matches the paper's FO translation
   `∃p (prop(x,a,p) ∧ prop(y,b,p))` (App. B.1). `¬` is classical negation of the
   resulting truth value.

5. **Label test.** `ℓ(x)` holds iff `(μ(x), ℓ) ∈ lbl`. This follows the published version
   ("ℓ ∈ lbl(μ(x))"). The full version writes "lbl(μ(x)) = ℓ", but `lbl` is a relation.

6. **Vocabularies.** For `M_{ℕ,+,<}` I use the vocabulary `⟨0,1,+,≤⟩`, as in the tuple
   the paper gives. `<` and `≤` are interdefinable over ℕ. Equality between `M`-terms is
   not a separate atom; it is expressible as `χ₁ ≤ χ₂ ∧ χ₂ ≤ χ₁`. Function and relation
   names carry their arity; arguments are given as `Fin m → MTerm M`.

7. **Definable elements.** I use the standard characterizations of the `M`-definable
   elements:
   - all naturals for `M_{ℕ,+,<}`;
   - the rationals for `M_{ℝ,+,≤}` (stated in the paper);
   - the real algebraic numbers for `M_{ℝ,+,×,≤}`.

   In queries, constants `c` are given by their values (`ℕ`, `ℚ`, or
   `{x : ℝ // IsAlgebraic ℚ x}`). In instances, property values are finite codes
   (`ValueCode`):
   - `nat n`, for `M_{ℕ,+,<}`;
   - `rat num den`, with `den ≠ 0`, for `M_{ℝ,+,≤}` and for `M_{ℝ,+,×,≤}`.

   So the property values of a graph are rationals for both structures over the reals,
   although the definable elements of `M_{ℝ,+,×,≤}` are the real algebraic numbers. The
   paper does not say how the values of a graph are given in the input, and the result it
   quotes for its upper bound (Benedikt and Libkin, reference [6], Section 5) is stated for
   databases whose elements are integers, or equivalently rationals given as pairs of
   integers. A first version of this file coded a value of `M_{ℝ,+,×,≤}` as an integer
   polynomial and the index of a real root; a proof run showed that the membership half of
   the theorem then contains the question whether an integer polynomial has a real root
   (see `round1/`). This version was written by the experimenters on 2026-11-19.

   Each data type accepts only its own kind of code (`Decodes` is `False` otherwise).
   Property values are compared through their denotations, so `rat 1 2` and `rat 2 4`
   are equal values.

8. **Property values are `M`-values.** With an `M`-data type, every property value is
   an `M`-definable element of `D`, interpreted "inside `M`". Other kinds of value (such
   as strings) are not modeled; the paper mentions them only as an extension using
   additional disjoint structures. Node and edge identifiers, labels, and keys are
   natural numbers (the countably infinite sets `N`, `E`, `L`, `K`). Nodes and edges are
   kept disjoint through `Obj`.

9. **Validity conditions are in `IsYes`.** `Instance` carries data only. A list that does
   not encode a well-formed property graph for `M` is a no-instance (`PropertyGraph.Valid`
   is the first conjunct of `IsYes`). Invalid lists include:
   - repeated edge identifiers;
   - an edge endpoint that is not a node;
   - a label or property attached to a non-existent object;
   - two entries for the same `(object, key)` pair;
   - an invalid value code, or a code of the wrong kind for `M`.

   Repeated node identifiers or label pairs are harmless, because lists are read as sets.

10. **Repetition.** `π^{n..m}` has `n : ℕ` and `m : Option ℕ`, where `none` means `∞`.
    The requirement `n ≤ m` is part of `Pattern.WF`. Following Figure 2, the semantics
    ignores the variables inside the repeated pattern (the assignment is `∅`).
    `⟦π⟧^G_0` is the set of single-node paths.

11. **Relational algebra.** I use the named perspective of [1]. A tuple maps each
    attribute of the schema to a value and every other attribute to `none`.
    - `∪` and `\` require equal schemas.
    - `×` requires disjoint schemas.
    - Projection `π_x̄` and selection `σ_θ` refer to variables `x ∈ Vars` (attributes
      `x`) only, as in the paper's grammar ("x̄ is a vector of Vars", "x, y ∈ Vars"), and
      these attributes must belong to the schema.

    Repeated items in `Ω` or `x̄` collapse, because a tuple is a function on the set of
    attributes.

12. **Size.** `size` is 1 plus the total length of the binary representations of all
    numbers in the encoding. These are node identifiers, the edge triples, the
    label pairs (with a tag bit for node/edge), and the property triples. Value codes add
    a tag, integers add a sign bit, and the sum over polynomial coefficients is counted
    too. A natural number `n` counts `max 1 (Nat.size n)` bits.
