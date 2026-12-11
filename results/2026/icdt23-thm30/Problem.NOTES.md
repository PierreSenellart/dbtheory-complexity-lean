# Notes on `Problem.lean`

Paper: X. Oriol, "CQ Containment with Safe Negation, and TGD One-Boundedness" (ICDT 2026).
Result: Theorem 30. Given a boolean query q ∈ CQ¹¬ in which the number of positive atoms
that can unify with the negated atoms is bounded by some k, decide whether q ∈ CQ¹¬_HT.
The fixed part is k. There is one decision problem for each k.

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Term` (`var`, `const`) | §2, Preliminaries: terms (variables and constants; see choices below) |
| `Atom` | §2: atom = n-ary predicate with n terms; predicate = name + arity |
| `Query` (`pos`, `neg`) | §2–3: boolean CQ with base negated atoms, `q() :- p₁ ∧ … ∧ pₘ ∧ ¬n₁ ∧ … ∧ ¬nₗ` |
| `Term.subst`, `Atom.subst` | §2: substitution and its application `a[σ]` |
| `Query.Safe` | §3: safe negation (every variable of a negated atom occurs in a positive atom) |
| `Query.InCQ1` | §3: CQ¹¬, the boolean queries (with safe negation) with at most one negated atom |
| `GroundTerm`, `GroundAtom`, `Database` | §2: ground atoms (constants and labelled nulls); database = finite set of ground atoms |
| `Term.ground`, `Atom.ground` | §2: ground substitution |
| `Query.TrueIn` | §3: `D ⊨ q` for a CQ with negation |
| `Contained` | §2: `q₁ ⊑ q₂` |
| `Hom` | §2–3: homomorphism `q₂ ⇝ q₁` extended to negated atoms |
| `contradictionQuery p n` | Definitions 3/4: `q_P() :- P(x) ∧ ¬P(x)` |
| `Query.InCQ1HT` | Definition 4: CQ¹¬_HT |
| `CanUnify`, `Query.numUnifiable` | Theorem 30: "positive atoms that can unify with the negated atoms" |
| `Param` | the bound k (a natural number) |
| `Instance` | the query q |
| `size` | the size of q's encoding |
| `IsYes k q` | q ∈ CQ¹¬, at most k positive atoms of q can unify with the negated atoms, and q ∈ CQ¹¬_HT |

## Modeling choices

1. **Names as natural numbers.** Variables, constants, labelled nulls and predicate names
   are each identified by a natural number. The paper uses strings. Only equality of names
   matters.
2. **Predicates.** The paper treats a predicate as a name together with an arity. An atom
   stores a name and a list of arguments, and its arity is the length of that list. So two
   atoms with the same name and different numbers of arguments use different predicates, and
   no arity-consistency condition is needed.
3. **Terms of queries.** Query atoms contain variables and constants. Labelled nulls appear
   only in ground atoms, i.e. in databases. The paper defines labelled nulls as terms and
   uses them in freezes and databases, not as part of a query's syntax. (One example in §2
   writes a null inside a query only to illustrate freezing.)
4. **Query bodies as sets.** A query body is a conjunction. It is represented as two finite
   sets: the positive atoms and the atoms that occur negated. "At most one negated atom"
   therefore means `neg.card ≤ 1`, and a positive atom repeated in the body counts once.
5. **Instance carries data only.** `Instance` is any `Query`. The paper restricts the input
   to q ∈ CQ¹¬ with at most k unifiable positive atoms. These conditions are part of
   `IsYes`: safe negation, at most one negated atom, and the unifiability bound. An input
   that violates any of them is a no-instance. Definition 4 also defines CQ¹¬_HT as a subset
   of CQ¹¬, so `Query.InCQ1HT` repeats `InCQ1`. The repetition is harmless.
6. **Definition 4 is used literally.** `InCQ1HT` quantifies over every query q₁ ∈ CQ¹¬ (safe,
   at most one negated atom, constants allowed). It requires that q₁ ⊑ q₂ holds exactly when
   q₂ ⇝ q₁, or q_P ⇝ q₁ for some q_P. The membership is not replaced by the paper's
   one-boundedness characterization (Theorem 23 / Corollary 24). The paper's "for any other
   query q₁" is modeled as "for any query q₁": for q₁ = q₂, both sides of the equivalence
   hold trivially.
7. **Contradiction queries q_P.** For every predicate (name p, arity n), q_P has the single
   positive atom P(x₁,…,xₙ) and the single negated atom ¬P(x₁,…,xₙ), with pairwise distinct
   variables. This follows Definition 12, where the vector of a predicate is made of
   different variables.
8. **Semantics of containment.** Containment quantifies over all finite databases (§2: a
   database is a finite set of ground atoms). Their ground terms may be constants or
   labelled nulls. A query is true in D if some ground substitution (variables → ground
   terms) sends every positive atom into D and no negated atom into D. Constants are
   interpreted as themselves.
9. **Homomorphisms.** A homomorphism q₂ ⇝ q₁ is a substitution from variables to terms
   (variables or constants) that leaves constants fixed. It sends each positive atom of q₂
   to a positive atom of q₁ and each negated atom of q₂ to a negated atom of q₁ (§3).
10. **"Can unify".** The paper does not define unification. A positive atom a and a negated
    atom b "can unify" if the two atoms, renamed apart, have a unifier. Formally,
    a[σ] = b[τ] for some substitutions σ and τ. This is the notion used when an atom of the
    LHS of the tgd ded(q) is unfolded with a fresh copy of the tgd, which is how §6.2
    describes the atoms counted by this bound. The bound counts the distinct positive atoms
    of q that can unify with at least one negated atom of q. The count must be ≤ k.
11. **Size.** A number n counts as max(1, binary length of n). A term costs 1 plus the size
    of its name. An atom costs 1 plus the size of its predicate name plus the sizes of its
    terms. A query costs 1 plus the sizes of all its positive and negated atoms. The paper
    gives no unary numbers.
12. **Param.** k is a natural number. Every k ∈ ℕ is allowed, including 0.
