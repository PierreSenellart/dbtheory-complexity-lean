# Notes on `Problem.lean`

The formalized problem is **edit-dist-bounded-fitting-existence** from Theorem 5.15, item 1, of the
conference paper (Theorem 5.16 in the full version). This is the problem *dist-bounded fitting
existence* of Section 5 (paper p. 15:12, full version p. 22), instantiated with `dist = edit-dist`
(Definition 5.4):

> Input: an annotated CQ (q, E) and a distance bound d ≥ 0.
> Output: Yes if there is a CQ q′ that fits E such that dist(q, q′) ≤ d, No otherwise.

As the task requires, the distance bound is given in unary.

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Atom` | an atom / fact `R(a₁,…,aₙ)` (Section 2) |
| `CQ` | a k-ary CQ `q(x̄) :- α₁,…,αₙ` without constants (Section 2) |
| `DataExample` | a data example `(I, a)`, i.e. a database instance plus a k-tuple of values (Section 2) |
| `Instance` | an input of dist-bounded fitting existence: an annotated CQ `(q, E)`, `E = (E⁺, E⁻)` (Section 3), and the bound `d`. It also carries the schema, see below |
| `AtomOver`, `CQ.WellFormed`, `DataExample.WellFormed`, `Instance.WellFormed` | "schema S is a set of relation symbols, each with an associated arity", "a relational atom that uses a relation symbol from S", the safety condition (Section 2), the Section 5 restriction to CQs with repetition-free answer variables, and "the input queries and examples are assumed to be compatible in terms of their arity" (Section 3) |
| `adom` | `adom(I)` |
| `IsHom`, `HomTo` | homomorphism `h : e → e′` of data examples, `e → e′` (Section 2) |
| `IsCore` | "a data example e is a core if every homomorphism h : e → e is surjective" |
| `IsCoreOf` | `core(e)`: a subinstance `I′ ⊆ I` with `(I′, a)` a core and homomorphically equivalent to `(I, a)` |
| `CQ.canon` | the fact set `I_q` of the canonical example `e_q = (I_q, x̄)` |
| `mapFacts` | applying a variable renaming `ρ` to a set of atoms |
| `editDist` | Definition 5.4: `min` over bijective renamings `ρ` with `ρ(yᵢ) = xᵢ` of `|core(e_{q₁}) ⊕ ρ(core(e_{q₂}))|` |
| `Fits` | "q fits E": `e_q → e` for every `e ∈ E⁺` (equivalently `a ∈ q(I)`) and `e_q ↛ e` for every `e ∈ E⁻` |
| `Instance.symbols` | the relation symbols occurring in `(q, E)` (Remark 3.1) |
| `IsYes` | the Output line of dist-bounded fitting existence with `dist = edit-dist` |
| `size` | the usual encoding length of the input; the bound `d` counted in unary |

## Modeling choices

* **Encoding.** Relation symbols, variables and values are natural numbers. The schema is a list
  of arities: symbol `R` is in the schema iff `R < schema.length`, with arity `schema[R]`. Database
  instances, CQ bodies, and the sets `E⁺`, `E⁻` are lists. Duplicate entries are irrelevant: CQ
  bodies and example instances are converted to finite sets (`toFinset`) before use.
* **Ill-formed inputs are no-instances** (`Instance.WellFormed` is a conjunct of `IsYes`). The input
  is well formed when all atoms of `q` and all facts of the examples are over the schema (symbol in
  the schema, correct number of arguments), `q` is safe, the answer variables of `q` are pairwise
  distinct (Section 5 restricts attention to such CQs, since Definition 5.4 is stated only for them),
  and every example has a tuple of length `k`, the arity of `q`.
* **Answer tuples of examples.** Section 2 defines a data example as an instance together with a
  k-tuple of values. It does not require the values to lie in `adom(I)`, so we do not require this
  either.
* **The CQ `q′` being searched for** must be a CQ in the sense of the paper and of Section 5. So it is
  safe, has repetition-free answer variables, has the same arity as `q`, and its atoms are over the
  schema. Following Remark 3.1 ("we restrict our attention to … [CQs] that use only the relation
  symbols which occur in (q, E)"), we also require that `q′` uses only relation symbols that occur
  in `q` or in some example of `E`. The bodies of `q` and `q′` may be empty. This matches the
  paper's use of the empty Boolean CQ `q∅`.
* **Cores.** `core(e)` is unique only up to isomorphism. `editDist` therefore quantifies
  existentially over cores `C₁` of `e_{q₁}` and `C₂` of `e_{q₂}`, together with the renaming `ρ`, and
  takes the infimum (`sInf` on `ℕ`, i.e. the minimum) of the resulting cardinalities. Any two cores
  are isomorphic by a map that fixes the answer tuple, so the value is the same as for one fixed
  choice of cores.
* **Bijective variable renamings** are permutations of `ℕ` (`Equiv.Perm ℕ`). The supply of
  variables is infinite, so this is the same as a bijective renaming of the variables of `q₂`. The
  condition `ρ(yᵢ) = xᵢ` is written `q₂.answer.map ρ = q₁.answer`. The conference version writes
  `core(e_{ρ(q₂)})` and the full version writes `ρ(core(e_{q₂}))`. These are the same up to
  isomorphism, and we use the full version's form.
* **Homomorphisms** are total maps `ℕ → ℕ`. Only their values on the active domain (and on the
  distinguished tuple) matter. "Surjective" in the definition of a core means onto `adom(I)`.
* **Size.** Every number (arities, relation symbols, variables, values) counts as its binary length
  `max (Nat.size n) 1`, plus one separator symbol per list entry and per list. The distance bound
  `d` is counted in unary as `d + 1` symbols, as Theorem 5.15(1) specifies.
