# Notes on `Problem.lean`

Source: B. ten Cate, Ph. G. Kolaitis, C. Lutz, *Query Repairs*, ICDT 2025 (`paper/paper.txt`).
The result is Theorem 5.15, item 2, second sentence ("coNP-complete for inputs that consist
of a bounded number of examples"), carried over to specializations by the theorem's closing
sentence. The problem is **⪯^edit-dist-specialization-existence**, restricted to inputs with a
bounded number of examples. In the full version (`paper/full-version.txt`) this is Theorem 5.17;
the definitions there are the same.

## Correspondence between declarations and the paper

| Lean | Paper |
|---|---|
| `Fact` | a fact `R(a₁,…,aₙ)` of a database instance (Sect. 2), and also a relational atom of a CQ |
| `Fact.map` | applying a map (assignment, homomorphism, renaming) to the arguments of a fact or atom |
| `DataExample` | a data example `(I, a)` (Sect. 2) |
| `CQ` | a k-ary CQ `q(x) :- α₁,…,αₙ` (Sect. 2); the arity is `head.length` |
| `Examples` | a collection of labeled examples `E = (E⁺, E⁻)` (Sect. 2) |
| `Instance` | an annotated CQ `(q, E)` (Sect. 3), the input of ⪯-Specialization-Existence |
| `Param` | the fixed part: the constant query arity `k` (Sect. 3, last paragraph) and the bound on the number of examples (Thm 5.15(2)) |
| `size`, `natSize`, `listSize`, `*.size` | encoding size of the input (see below) |
| `InAdom` | `adom(I)` (Sect. 2) |
| `Answer q I a` | `a ∈ q(I)`, the usual CQ semantics ("cf. any standard database textbook") |
| `Contained` | `q₁ ⊆ q₂` (Sect. 2) |
| `Fits` | "q fits E" (Sect. 2) |
| `Safe` | the safety condition (Sect. 2) |
| `IsHom` | homomorphism `h : e → e'` of data examples (Sect. 2) |
| `IsCoreExample` | "a data example is a core if every homomorphism `h : e → e` is surjective" (Sect. 2) |
| `canonical` | the instance `I_q` of the canonical example `e_q = (I_q, x)` (Sect. 2) |
| `IsCoreOf q C` | `C` is `core(e_q)`: a subinstance `C ⊆ I_q` with `(C, x)` a core that is homomorphically equivalent to `(I_q, x)` (Sect. 2) |
| `rename` | applying a variable renaming `ρ` to a set of atoms |
| `EditDistLE q₁ q₂ n` | `edit-dist(q₁, q₂) ≤ n`, Definition 5.4 |
| `EditLE q q' q''` | `q' ⪯^edit-dist_q q''`, Definition 5.2 applied to edit-dist |
| `EditLT` | `q' ≺_q q''` (Sect. 3) |
| `allFacts`, `symbols` | the relation symbols occurring in `(q, E)` (Remark 3.1) |
| `Candidate` | the query language L for this problem: CQs over the symbols of `(q, E)` (Remark 3.1), same arity as `q` (Sect. 3), safe (Sect. 2), repetition-free answer variables (Sect. 5.1) |
| `SpecCond` | condition (i) of a ⪯-specialization: `q'` fits `E` and `q' ⊆ q` (Sect. 3) |
| `IsEditDistSpecialization` | ⪯^edit-dist-specialization for `(q, E)` (Sect. 3, conditions (i) and (ii)) |
| `WellFormed` | the restrictions on the input (see below) |
| `IsYes` | yes-instances of ⪯^edit-dist-specialization-existence: "Yes if there is a ⪯-specialization for (q, E)" (Sect. 3, the problem ⪯-Repair-Existence adapted "in the expected way") |

## Modeling choices

1. **Fixed part (`Param`).** It contains the bound `maxExamples` on the number of examples,
   as the task requires, and also the query arity `arity`. The paper states (end of Sect. 3)
   that "in our complexity analyses, we will assume a fixed (constant) query arity k ≥ 0", so
   for every complexity result the arity is a constant. There is one problem for each pair
   `(k, N)`. An input whose arity differs from `k` is a no-instance.
2. **Bounded number of examples.** The number of examples is `|E⁺| + |E⁻|`, counted as the
   total length of the two input lists, and it must be `≤ maxExamples`. The input query `q`
   is not counted as an example.
3. **Input restrictions go in `IsYes`.** These are checked by `WellFormed`, and an input that
   violates one of them is a no-instance:
   * `q` has arity `k`. Its answer variables are repetition-free, which Sect. 5.1 requires of
     all CQs. It is safe, as Sect. 2 requires of every CQ.
   * Every relation symbol has a single arity throughout `(q, E)`, since a schema assigns
     each symbol one arity.
   * Every example has arity `k`. The paper says the queries and examples must be "compatible
     in terms of their arity".
   * There are at most `maxExamples` examples.
4. **Encoding.** Relation symbols, values and variables are natural numbers. The schema is
   not a separate input: it is the set of relation symbols, with their arities, that occur
   in `(q, E)` (Remark 3.1). Database instances (finite sets of facts) and the sets `E⁺`,
   `E⁻` are given as lists. Only list membership matters for the semantics, so the order of
   entries and repeated entries have no effect.
5. **Data examples.** I follow the formal definition in Sect. 2, where a data example is an
   instance together with a k-tuple of values. I do not require the tuple to lie in the
   active domain. (The introduction mentions such a requirement only informally.)
6. **Query language (Remark 3.1).** Candidate specializations `q'`, and the competitors `q''`
   in condition (ii), both range over CQs that use only the relation symbols occurring in
   `(q, E)`, with the same arities. They must also be safe, have the same arity as `q`, and
   have repetition-free answer variables (Sect. 5.1). The paper says it "disregards" queries
   with other symbols, so I take L to be exactly this class in both places.
7. **Containment.** `q₁ ⊆ q₂` is defined semantically, as in the paper: it quantifies over all
   finite database instances with values in ℕ. This is not restricted to instances over the
   schema of `(q, E)`. For CQs the two readings give the same relation, by Chandra–Merlin
   (Sect. 2).
8. **Query answers.** `a ∈ q(I)` holds when some assignment `h` of values to variables maps
   every body atom to a fact of `I` and maps the answer-variable sequence to `a`. For safe CQs
   this gives `q(I) ⊆ adom(I)^k`. A CQ may have an empty body, as with the empty Boolean CQ
   `q∅` in the full version.
9. **Homomorphisms and cores.** A homomorphism is a total map `ℕ → ℕ` that preserves facts and
   maps the distinguished tuple onto the other tuple. Only its values on the active domain
   matter. "Surjective" means onto the active domain of the example. The core of `e_q` is
   unique only up to isomorphism, so `IsCoreOf q C` says that `C` is *some* core: a
   subinstance of `I_q` that is a core and is homomorphically equivalent to `e_q`.
10. **Edit distance.** Definition 5.4 takes a minimum over bijective variable renamings `ρ`
    with `ρ(yᵢ) = xᵢ`. I model these renamings as permutations of ℕ (`Equiv.Perm ℕ`).
    Rather than computing the minimum as a number, `EditDistLE q₁ q₂ n` expresses
    `edit-dist(q₁, q₂) ≤ n`: some choice of cores `C₁, C₂` and some admissible `ρ` give
    `|C₁ ⊕ ρ(C₂)| ≤ n`, where `⊕` is the symmetric difference of fact sets. The conference
    version writes `core(e_{ρ(q₂)})` and the full version writes `ρ(core(e_{q₂}))`. These
    agree up to the choice of core, and the minimum does not depend on that choice. The
    pre-order of Definition 5.2, `edit-dist(q, q') ≤ edit-dist(q, q'')`, is then written as
    `∀ n, edit-dist(q, q'') ≤ n → edit-dist(q, q') ≤ n`. This is equivalent because
    edit distances are natural numbers.
11. **Size.** A number `n` counts as the length of its binary representation,
    `max 1 (Nat.size n)` bits. The paper gives no number in unary in this problem. A list
    counts one unit per entry plus the sizes of its entries. A fact or atom counts one unit
    plus its symbol and arguments. A data example counts its facts and its tuple. The
    instance size is the size of `q` plus the sizes of all positive and negative examples.
