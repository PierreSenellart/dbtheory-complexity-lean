# Notes on `Problem.lean`

The formalized problem is **⪯^edit-dist-specialization-verification**, the
"specialization" variant of ⪯^edit-dist-repair-verification of Theorem 5.15(3) of the
ICDT 2025 paper (Theorem 5.17(4) in the full version, whose definitions were used where
the full version corrects the conference version).

Problem (Section 3, "⪯-Repair-Verification", and "the analogous algorithmic problems
for ⪯-generalization and ⪯-specialization, defined in the expected way"):

* Input: an annotated CQ `(q, E)`, `E = (E⁺, E⁻)`, and a CQ `q'`.
* Output: Yes iff `q'` is a ⪯^edit-dist-specialization for `(q, E)`.

## Correspondence of definitions

| Lean | Paper |
|---|---|
| `Atom` | relational atom `R(u₁,…,uₙ)` of a CQ (args = variables) / fact `R(a₁,…,aₙ)` of an instance (args = values) (Sect. 2) |
| `Atom.sig` | the relation symbol of an atom, i.e. name with arity |
| `CQ` | k-ary conjunctive query `q(x₁,…,xₖ) :- α₁,…,αₙ`, without constants (Sect. 2) |
| `DataExample` | data example `(I, a)`: database instance with a tuple of values (Sect. 2) |
| `Instance` | input of the verification problem: annotated CQ `(q, (E⁺, E⁻))` and CQ `q'` (Sect. 3) |
| `bitLen`, `numsSize`, `Atom.size`, `CQ.size`, `DataExample.size`, `size` | input size (see below) |
| `CQ.Safe` | safety condition (Sect. 2) |
| `CQ.HeadNodup` | the Section 5 restriction to CQs whose answer-variable sequence is repetition-free |
| `CQ.Answers`, `CQ.Accepts` | `a ∈ q(I)` (standard CQ semantics), i.e. `(I, a) ∈ [[q]]` |
| `CQ.ContainedIn` | containment `q₁ ⊆ q₂`: `q₁(I) ⊆ q₂(I)` for all instances `I` (Sect. 2) |
| `CQ.Fits` | `q` fits `E = (E⁺, E⁻)` (Sect. 2) |
| `IsHom` | homomorphism `h : (I,a) → (J,b)` of data examples (Sect. 2) |
| `adom` | active domain `adom(I)` |
| `IsCore` | a data example is a core: every endomorphism is surjective (Sect. 2) |
| `IsCoreOf` | `(C, a) = core(e)`: a subinstance that is a core and homomorphically equivalent to `e` (Sect. 2) |
| `CQ.canonFacts` | facts of the canonical example `e_q = (I_q, ⟨x₁,…,xₖ⟩)` |
| `symmDiffAtoms` | `e₁ ⊕ e₂`, the facts in one example and not the other |
| `editDistValues`, `editDist` | Definition 5.4 (edit distance for CQs) |
| `EditPreceq` | Definition 5.2 applied to `edit-dist`: `q₁ ⪯_q q₂` iff `edit-dist(q,q₁) ≤ edit-dist(q,q₂)` |
| `EditPrec` | `q₁ ≺_q q₂` = `q₁ ⪯_q q₂` and `q₂ ⋠_q q₁` (Sect. 3) |
| `schema` | the set `S` of relation symbols occurring in `(q, E)` (Remark 3.1) |
| `InLanguage` | the query language `L`: CQs over `S` of the arity of `q` (Sect. 3, Remark 3.1, Sect. 5 repetition-freeness) |
| `SpecCandidate` | condition (i) of a ⪯-specialization: `q'` fits `E` and `q' ⊆ q` |
| `IsEditDistSpecialization` | ⪯^edit-dist-specialization for `(q, E)` (Sect. 3): (i) holds and there is no `q'' ∈ L` with `q'' ≺_q q'` satisfying (i) |
| `allAtoms`, `WellFormed` | the implicit input requirements (see below) |
| `IsYes` | yes-instances of ⪯^edit-dist-specialization-verification |

## Modeling choices

1. **Encoding.** Relation names, variables, and values are natural numbers. A database
   instance and a CQ body are lists of atoms, read as finite sets (duplicates are
   irrelevant: semantics uses membership, cores use `List.toFinset`). `E⁺` and `E⁻` are
   lists of data examples.

2. **Relation symbols and arities.** The schema is implicit in the paper. A relation
   symbol is identified with its name together with its arity (`Atom.sig`). Inputs in
   which the same name is used with two different arities (anywhere in `q`, `q'` or the
   examples) are not well-formed and are no-instances (`WellFormed`).

3. **Input requirements placed in `IsYes`** (inputs violating them are no-instances):
   `q` and `q'` satisfy the safety condition; their answer-variable sequences are
   repetition-free (the Section 5 restriction); `q'` and every example have the arity of
   `q` ("input queries and examples are assumed to be compatible in terms of their
   arity"); arities of relation names are consistent (item 2).

4. **Remark 3.1.** Following Remark 3.1 (and its use in the paper, where existence is
   characterized by a fitting CQ over `S`), the query language `L` is the set of CQs
   using only relation symbols from `S`, the relation symbols occurring in `q` or in the
   examples of `E` (not those of `q'`). This applies to the candidate `q'` (a `q'` with a
   symbol outside `S` is not a specialization) and to the competitors `q''` in
   condition (ii). Competitors are also required to be safe, of the arity of `q`, and to
   have repetition-free answer variables (the CQs considered in Section 5).

5. **Edit distance.** The core of a data example is unique only up to isomorphism.
   `editDist q₁ q₂` is the minimum of `|C₁ ⊕ ρ(C₂)|` over all cores `C₁` of `e_{q₁}`,
   all cores `C₂` of `e_{q₂}` and all bijective renamings `ρ` with `ρ(yᵢ) = xᵢ`; since
   any two cores are isomorphic by an isomorphism fixing the answer tuple, this is the
   same as the paper's minimum over `ρ` for a fixed choice of cores. Bijective variable
   renamings are permutations of ℕ (every injective renaming of the finitely many
   variables of `q₂` extends to one). The minimum is taken with `sInf` on ℕ; for all
   CQs to which it is applied in `IsYes` (well-formed `q`, `q'` and competitors in `L`)
   the set of values is nonempty.

6. **Containment** is the semantic definition of the paper (`q₁(I) ⊆ q₂(I)` for every
   finite instance `I` with natural-number values, and every tuple), not its
   Chandra–Merlin characterization.

7. **Data example tuples.** The paper's preliminaries define a data example as an
   instance together with a k-tuple of values; the tuple is not required to consist of
   values of `adom(I)`. A tuple with a value outside `adom(I)` is simply not an answer of
   any safe CQ on `I`.

8. **Arity of queries.** The paper assumes a fixed constant arity `k` in its complexity
   analyses (Section 3, noting this is only needed for some upper bounds of Sect. 4.2).
   Here the arity is not fixed: it is the length of the head of `q`, part of the input.
   Arities of relation symbols are likewise arbitrary.

9. **Size.** Every number (relation name, variable, value) is counted by the length of
   its binary representation (`bitLen n = ⌊log₂ n⌋ + 1`, with `bitLen 0 = 1`), plus one
   unit per list entry / atom as separator. The size is the sum over the query, all
   positive and negative examples, and the candidate query (plus one). The paper gives
   no number in unary in this problem (there is no distance bound in the verification
   problem).
