# Notes on `Problem.lean`

The problem is Proposition 5.7 (second sentence) of ten Cate, Kolaitis, Lutz,
*Query Repairs* (full version, Section 5.1): on input CQs `q₁`, `q₂` and a number
`n`, test whether `edit-dist(q₁, q₂) ≤ n`. The result is claimed under the promise
that both input queries are cores.

## Definitions and what they formalize

| Lean | Paper |
|---|---|
| `Atom` | Relational atom `R(v₁,…,vₘ)` whose arguments are all variables (Section 2, "Conjunctive Queries": "no constants"). The same type is used for facts of the canonical instance `I_q`, whose values are the variables of `q`. |
| `CQ` | A k-ary CQ `q(x₁,…,xₖ) :- α₁,…,αₘ` (Section 2): `head` is the sequence `x` of answer variables, `body` the list of atoms. |
| `Instance` | Input `(q₁, q₂, n)` of Proposition 5.7. |
| `binLen`, `Atom.size`, `CQ.size`, `size` | Standard encoding size: every variable, relation symbol, and the bound `n` is a number counted by its binary length, plus one per atom and per query for delimiters. |
| `Atom.rename` | Applying a variable map (homomorphism or renaming `ρ`) to an atom. |
| `CQ.canonicalInstance` | `I_q` of the canonical example `e_q = (I_q, ⟨x₁,…,xₖ⟩)` (Section 2, "Canonical example"): the set of atoms of `q`. |
| `adom` | Active domain `adom(I)` (Section 2). |
| `IsHom` | Homomorphism of data examples `h : (I,a) → (J,b)`: preserves all facts and `h(a) = b` (Section 2). |
| `IsCoreExample` | A data example `e` is a core if every homomorphism `e → e` is surjective (Section 2). |
| `IsCoreOf C I a` | `(C, a)` is "the core of `(I, a)`": a subinstance `C ⊆ I` with `(C,a)` a core and `(I,a)`, `(C,a)` homomorphically equivalent (Section 2). |
| `CQ.IsCore` | "A CQ `q` is a core if its canonical example `e_q` is a core" (Section 2). |
| `symmDiffFacts` | `e₁ ⊕ e₂`, the set of facts occurring in one example and not the other (Definition 5.4). |
| `editDistCandidates`, `editDist` | Definition 5.4 (full version): `edit-dist(q₁,q₂) = min_ρ |core(e_{q₁}) ⊕ ρ(core(e_{q₂}))|` over bijective variable renamings `ρ` with `ρ(yᵢ) = xᵢ`. |
| `CQ.Safe` | Safety condition: each answer variable occurs in some atom (Section 2). |
| `WellFormed` | Conditions the paper imposes on inputs (see below). |
| `IsYes` | `WellFormed ∧ edit-dist(q₁, q₂) ≤ n`. |
| `Promise` | Both `q₁` and `q₂` are cores. |

## Modeling choices

1. **Variables and relation symbols** are natural numbers. A relation symbol's
   arity is the length of the argument list of its atoms.
2. **Well-formedness is part of `IsYes`**, so inputs that violate it are
   no-instances. `Instance` holds only data. The conditions are:
   - `q₁` and `q₂` have the same arity. Definition 5.4 is only for CQs of the same arity.
   - The answer-variable sequences are repetition-free. Section 5 states: "in this
     section we restrict attention to CQs whose sequence of answer variables is
     repetition-free".
   - Both queries satisfy the safety condition (part of the definition of a CQ in Section 2).
   - Both queries are over one schema: every relation symbol is used with a single
     arity across all atoms of both queries. The paper's schemas give each symbol
     one associated arity.
3. **Body as list, instance as set.** The body is a list of atoms, as in the
   expression `α₁,…,αₘ`. The canonical instance is the *set* of these atoms, as in
   the paper ("whose facts are the atomic formulas in q"). Duplicate atoms
   therefore do not affect the edit distance, but they do count towards `size`.
4. **Bijective variable renamings** are permutations of the whole variable
   universe ℕ (`Equiv.Perm ℕ`). The paper's proof of Proposition 5.7 uses renamings
   that send unused variables to "fresh variables", so they are not restricted to
   bijections between the variable sets of the two queries.
5. **Choice of core.** The paper speaks of "the" core, which is unique only up to
   isomorphism. `editDist` takes the infimum over all choices of cores `C₁`, `C₂`
   (subinstances satisfying `IsCoreOf`) and over all admissible `ρ`. An
   isomorphism between two cores of `e_{q₁}` that fixes the answer tuple extends
   to a permutation of ℕ. So the minimum does not depend on which core is chosen,
   and taking it over all choices matches the paper's definition. For well-formed
   inputs the candidate set is non-empty (cores exist, and some permutation maps
   `y` to `x`), so `sInf` is a true minimum. On ill-formed inputs, `IsYes` is false
   anyway.
6. **Version of Definition 5.4.** The full version's form
   `|core(e_{q₁}) ⊕ ρ(core(e_{q₂}))|` is used. The conference version writes
   `|core(e_{q₁}) ⊕ core(e_{ρ(q₂)})|`, which takes the same minimum, since the
   core of a renamed query is the renamed core up to isomorphism.
7. **Homomorphisms** are total maps `ℕ → ℕ`. Only their values on the active
   domain and on the answer tuple matter. "Surjective" in the definition of a core
   means surjective onto `adom(I)`.
8. **Query arity.** Section 3 says that in complexity analyses the query arity `k`
   is a fixed constant. A single `Instance` type cannot fix it, so here the arity
   is whatever the input lists give. For each fixed `k`, the paper's problem is the
   restriction of this one to inputs of arity `k`.
9. **Encoding of `n`.** `n` is in binary. The paper does not specify unary.
10. **The promise** contains only "both queries are cores" (`CQ.IsCore`, i.e.
    `e_{qᵢ}` is a core). It is not part of `IsYes`. Well-formedness is not part of
    the promise.
