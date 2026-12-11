# Notes on `Problem.lean`

The problem formalized is `⪯^edit-dist-generalization-verification` from ten Cate,
Kolaitis, Lutz, *Query Repairs*. This is the "generalization" variant of Theorem 5.15(3) in the
published paper (`paper.txt`), which corresponds to Theorem 5.17(4) of the full version
(`full-version.txt`). The problem is defined in Section 3 ("⪯-Repair-Verification … the
analogous algorithmic problems for ⪯-generalization … defined in the expected way"):

> Input: an annotated CQ `(q, E)` and a CQ `q'`.
> Output: Yes if `q'` is a ⪯^edit-dist-generalization for `(q, E)`, No otherwise.

## Correspondence between declarations and the paper

| Lean | Paper |
|---|---|
| `Atom` | relational atom `R(t₁,…,tₙ)` / fact `R(a₁,…,aₙ)` (Sect. 2) |
| `CQ` | a CQ `q(x) :- α₁,…,αₙ` (Sect. 2, "Conjunctive Queries") |
| `DataExample` | data example `(I, a)` (Sect. 2) |
| `Instance` | input of the verification problem: annotated CQ `(q, E)`, `E = (E⁺, E⁻)`, plus a CQ `q'` (Sect. 3) |
| `size` | the usual encoding length; see below |
| `renameAtom` | applying a variable map / renaming to an atom |
| `Answers q I a` | `a ∈ q(I)` ("defined as usual"): some assignment maps every body atom into `I` and the answer variables to `a` |
| `Contained` | `q₁ ⊆ q₂`: `q₁(I) ⊆ q₂(I)` for all instances `I` (Sect. 2) |
| `Fits` | `q` fits `E = (E⁺, E⁻)` (Sect. 2) |
| `IsHom` | homomorphism of data examples `e → e'` (Sect. 2, "Canonical example, Homomorphism, Core") |
| `adom` | active domain `adom(I)` |
| `IsCoreExample` | a data example is a core: every homomorphism `e → e` is surjective |
| `canonicalFacts` | the instance `I_q` of the canonical example `e_q = (I_q, ⟨x₁,…,x_k⟩)` |
| `IsCoreOf q C` | `(C, x)` is a core of `e_q`: a subinstance of `I_q` that is a core and is homomorphically equivalent to `e_q` |
| `editDistValues`, `editDist` | Definition 5.4: `edit-dist(q₁,q₂) = min_ρ |core(e_{q₁}) ⊕ ρ(core(e_{q₂}))|` with `ρ` a bijective variable renaming, `ρ(yᵢ) = xᵢ` |
| `ProxLe`, `ProxLt` | Definition 5.2: `q₁ ⪯^dist_q q₂` iff `dist(q,q₁) ≤ dist(q,q₂)`, and `q₁ ≺_q q₂` (Sect. 3) |
| `annotatedAtoms`, `schema` | the relation symbols occurring in `(q, E)`, with their arities (Remark 3.1) |
| `IsCQ`, `InLanguage` | the query language `L`: CQs of the arity of `q`, safe, repetition-free answer variables (Sect. 5.1), over the relation symbols of `(q, E)` (Remark 3.1) |
| `WellFormed` | the implicit input assumptions: one schema with a single arity per symbol, examples of the arity of `q` (Sect. 3, "input queries and examples are assumed to be compatible in terms of their arity") and `q` in the language of Sect. 5.1 |
| `GenCandidate` | condition (i) of a ⪯-generalization: `q'` fits `E` and `q ⊆ q'` |
| `IsEditDistGeneralization` | ⪯^edit-dist-generalization for `(q, E)`: (i) holds, and (ii) no `q''` in `L` satisfying (i) has `q'' ≺_q q'` |
| `IsYes` | yes-instances: well-formed input with `q'` a ⪯^edit-dist-generalization for `(q, E)` |

## Modeling choices

* **Encoding.** Relation symbols, variables and database values are natural numbers. An atom
  or fact is a pair of a relation symbol and a list of arguments. A database instance (a
  finite set of facts) is given as a list of facts. Duplicate entries are allowed and have no
  effect, since the list is turned into a `Finset`. The examples are given as two lists,
  `pos` (`E⁺`) and `neg` (`E⁻`).
* **Schema.** The paper fixes a schema `S` implicitly. Here no separate schema is part of the
  input. Following Remark 3.1, the schema is the set of relation symbols occurring in `(q, E)`,
  each with the arity it is used with. `WellFormed` requires every relation symbol in `(q, E)`
  to be used with only one arity. Both the queries `q''` that the minimality condition
  quantifies over and the input `q'` must use only these symbols with these arities. For
  generalizations this restriction does not change anything, because `q ⊆ q''` already forces
  `q''` to use only atoms of `q`'s symbols and arities. It is kept to match Remark 3.1 literally.
* **Query language of Section 5.1.** Section 5.1 restricts attention to CQs whose sequence of
  answer variables is repetition-free. So `q`, `q'` and every quantified `q''` must have
  pairwise distinct answer variables (`List.Nodup`) and satisfy the safety condition.
  Empty-body CQs (Boolean, `k = 0`) are allowed.
* **Input conditions placed in `IsYes`.** Inputs that break the paper's standing
  assumptions are no-instances. These assumptions are:
  * `q` is a safe CQ with repetition-free answer variables;
  * relation symbols have a single arity;
  * all examples have the arity of `q`;
  * `q'` is a CQ of the language, of the same arity and over the schema of `(q, E)`.

  The `Instance` type itself carries only data.
* **Arity.** Section 3 says that complexity analyses assume a fixed query arity `k`, and adds
  that this "is in fact only necessary for some of the upper bounds in Section 4.2". So the
  arity is not fixed here: it is the length of `q`'s answer tuple in the input.
* **Data examples.** Section 2 defines a data example as an instance together with a `k`-tuple
  of values, without requiring the values to lie in `adom(I)`, and this is followed. A positive
  example whose tuple leaves `adom(I)` simply cannot be fitted, because CQs are safe. A
  negative example of that kind is fitted by every CQ.
* **Semantics.** `q(I)` is given by assignments `h : ℕ → ℕ` (only their values on variables of
  `q` matter). Containment `q₁ ⊆ q₂` quantifies over all finite sets of facts with values in
  `ℕ`. Every fact of `I` whose symbol or arity lies outside the schema is irrelevant to
  answers of queries over the schema. So this is equivalent to quantifying over instances over
  the schema.
* **Homomorphisms.** A homomorphism `adom(I) → adom(J)` is represented by a total map
  `ℕ → ℕ`, and only its restriction to `adom(I)` matters. Surjectivity in the definition of a
  core is surjectivity onto `adom(I)`.
* **Edit distance and the core.** The paper writes `core(e_q)` for "the" core, which is
  unique only up to isomorphism. `editDist` takes the minimum over all choices of core
  subinstances `C₁` of `e_{q₁}`, `C₂` of `e_{q₂}`, and over all bijective renamings `ρ`
  (permutations of `ℕ`) with `ρ(yᵢ) = xᵢ`. Any two cores of a canonical example are isomorphic
  by an isomorphism fixing the answer variables. Every finite partial injection of `ℕ` extends
  to a permutation. So this minimum is the same as for any fixed choice of cores. The
  published version writes `core(e_{ρ(q₂)})` and the full version writes `ρ(core(e_{q₂}))`;
  these are the same thing. The minimum is taken with `sInf` on `ℕ`. For CQs of the language,
  the set of values is nonempty: cores exist, and the answer tuples are repetition-free and of
  equal length, so a suitable `ρ` exists.
* **Strict pre-order.** `q'' ≺_q q'` is defined literally as `q'' ⪯_q q'` and not
  `q' ⪯_q q''`. On `ℕ`-valued distances this is `edit-dist(q,q'') < edit-dist(q,q')`.
* **Size.** The size is the total length of the input. Each number (relation symbol,
  variable, value) counts as the length of its binary representation, with `0` counting 1.
  Each atom, tuple, query and example adds 1 more for its delimiters. No number in this
  problem is given in unary.
* **Which version of the paper.** The definitions used (Sections 2, 3, 5.1, Definitions 5.2
  and 5.4, Remark 3.1) are the same in the published and full versions, except for the
  equivalent notation in Definition 5.4 noted above.
