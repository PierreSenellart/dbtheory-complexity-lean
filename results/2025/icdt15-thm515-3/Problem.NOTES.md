# Notes on `Problem.lean`

The problem is **⪯^edit-dist-Repair-Verification** from ten Cate, Kolaitis, Lutz,
*Query Repairs* (ICDT 2025, Theorem 5.15(3); Theorem 5.17(4) in the full version).
It combines the generic problem ⪯-Repair-Verification (Section 3) with the
edit-distance proximity pre-order (Section 5.1, Definitions 5.2 and 5.4).

> Input: an annotated CQ (q, E) and a CQ q′.
> Output: Yes if q′ is a ⪯-repair for (q, E), No otherwise.

The problem is already a decision problem, so no decision version had to be chosen.

## Correspondence between definitions

| Lean | Paper |
|---|---|
| `Atom`, `Atom.symbol`, `Atom.rename` | relational atoms α / facts R(a₁,…,aₙ) (Section 2, "Database Schemas…" and "Conjunctive Queries"); applying a map to an atom |
| `CQ` | k-ary CQ `q(x) :- α₁,…,αₙ` (Section 2) |
| `DataExample` | data example (I, a) (Section 2) |
| `Instance` | input of ⪯-Repair-Verification: annotated CQ (q, E) with E = (E⁺, E⁻) (Section 3), plus the CQ q′ |
| `Ex` | data example as a pair (finite set of facts, tuple) |
| `adom` | adom(I) (Section 2) |
| `IsHom`, `HomTo` | homomorphism h : e → e′ and e → e′ (Section 2, "Canonical example, Homomorphism, Core") |
| `IsCoreEx` | "e is a core if every homomorphism h : e → e is surjective" |
| `CQ.canonical` | canonical example e_q = (I_q, ⟨x₁,…,x_k⟩) |
| `IsCoreOf C q` | C is a core of e_q: subinstance C ⊆ I_q with (C, x) a core, homomorphically equivalent to e_q |
| `Answers q I a` | a ∈ q(I) (standard CQ semantics) |
| `Fits` | q fits E = (E⁺, E⁻) (Section 2) |
| `editDistValues`, `editDist` | edit-dist(q₁, q₂) = min over bijective renamings ρ with ρ(yᵢ) = xᵢ of \|core(e_{q₁}) ⊕ ρ(core(e_{q₂}))\| (Definition 5.4) |
| `ProxLE`, `ProxLT` | q₁ ⪯^dist_q q₂ iff dist(q, q₁) ≤ dist(q, q₂) (Definition 5.2), and q₁ ≺_q q₂ := q₁ ⪯_q q₂ ∧ q₂ ⋠_q q₁ (Section 3) |
| `IsCQ` | k-ary CQ with the safety condition (Section 2), with repetition-free answer variables (restriction stated at the start of Section 5.1) |
| `Instance.SymbolOccurs`, `Instance.InLanguage` | the query language L of CQs considered: CQs of the right arity using only relation symbols that occur in (q, E) (Remark 3.1) |
| `Instance.IsRepair` | ⪯-repair for (q, E): (i) fits E, (ii) no q″ ∈ L satisfying (i) with q″ ≺_q q′ (Section 3) |
| `Instance.WellFormed` | input conditions: q is a CQ in the sense of Section 5.1, and queries and examples have the same arity (Section 3, "the input queries and examples are assumed to be compatible in terms of their arity") |
| `IsYes` | yes-instances of ⪯^edit-dist-Repair-Verification |
| `size` | the usual size of the encoding of the input |

## Modeling choices

1. **Variables, values, relation symbols.** Query variables and database values are
   natural numbers. A relation symbol is the pair (name, arity), where the arity is the
   length of the argument list. Using one name with two arities therefore gives two
   different relation symbols, so every atom is well-formed with respect to the schema.
   The schema consists of the relation symbols that occur in (q, E). Constants never occur
   in queries, as the paper requires.

2. **Input restrictions go into `IsYes`.** Per the paper's conventions:
   - q must be a CQ: its answer variables satisfy the safety condition and are
     repetition-free, as Section 5 requires of all CQs.
   - Every example tuple has length k = arity of q.
   - q′ must be a CQ of arity k with repetition-free answer variables that satisfies the
     safety condition. It may use only relation symbols occurring in (q, E) (Remark 3.1).

   An input that violates one of these conditions is a no-instance. For q′, this also
   follows from the definition of a repair, since a repair must belong to the query
   language L.

3. **Query language L for the competitor q″.** The CQs q″ in condition (ii) range over
   the same language as q′. These are CQs of the arity of q with safe, repetition-free
   answer variables, using only relation symbols that occur in (q, E) (Remark 3.1 and
   Section 5.1). Symbols that occur only in q′ do not count as occurring in (q, E).

4. **Arity of the queries.** Section 3 says complexity analyses assume a fixed constant
   arity k. It also says this is needed only for some upper bounds in Section 4.2. Here
   k is not fixed: it is the length of q's answer-variable list in the input. The Boolean
   case is the special case k = 0.

5. **Examples.** E⁺ and E⁻ are given as lists of data examples, and each instance I as a
   list of facts. The set semantics take the `toFinset` of these lists, so duplicates and
   order are irrelevant. A CQ body is also a list; its canonical instance I_q is the set of
   its atoms. The tuple of an example is not required to consist of elements of adom(I).
   Membership a ∈ q(I) is defined by the standard semantics: some assignment maps the body
   into I and the answer variables to a. For safe q, this already forces a ∈ adom(I)^k.
   So a positive example whose tuple lies outside adom(I) is fitted by no CQ, and a
   negative example of this kind is fitted by every CQ, exactly as under q(I) ⊆ adom(I)^k.

6. **Homomorphisms and renamings** are total maps ℕ → ℕ, and bijective renamings are
   permutations of ℕ (`Equiv.Perm ℕ`). The paper's homomorphisms are maps
   adom(I) → adom(J), and every such map extends to a total map. Only the values on
   adom(I) and on the distinguished tuple matter. Surjectivity in the definition of a core
   is surjectivity onto adom(I). Every injective renaming of the finitely many variables
   involved extends to a permutation of ℕ.

7. **Choice of cores in the edit distance.** The paper writes core(e) for "the" core,
   which is unique only up to isomorphism. `editDist` takes the minimum over all choices of
   cores C₁ of e_{q₁} and C₂ of e_{q₂}, and over all bijective renamings ρ with ρ(yᵢ) = xᵢ.
   An isomorphism between two cores of the same example fixes the distinguished tuple. It
   can therefore be absorbed into ρ, which preserves both the constraint ρ(yᵢ) = xᵢ and the
   cardinality of the symmetric difference. So this minimum equals the paper's value for
   any fixed choice of cores. The minimum is taken as `sInf` of a nonempty set of naturals
   (cores always exist).

8. **Edit distance variant.** The definition used is Definition 5.4. The refined variant
   with equality atoms (Remark 5.16, or Remark 5.18 in the full version) is not used.

9. **Size.** Each natural number (relation name, variable, value) counts as the length of
   its binary representation, `Nat.log 2 n + 1`. Each atom, query, and example adds 1 for
   its delimiter, so an atom with no arguments still has positive size. The size of an
   instance is the sum of the sizes of q, all positive and negative examples, and q′.
