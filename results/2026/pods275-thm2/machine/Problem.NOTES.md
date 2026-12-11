# Notes on `Problem.lean`

The formalized problem is the one in Theorem 2 of Marcinkowski and Ostropolski-Nalewaja, *Bag
Semantics Query Containment: The CQ vs. UCQ Case and Other Stories*: given a Boolean UCQ `Φ_s`
and a Boolean CQ `φ_b`, does `Φ_s ≤∀^nt φ_b` hold? That is, does `Φ_s ➋ D ≤ φ_b ➋ D` hold
for every non-trivial structure `D`? (Section 2 of the paper, and Theorem 2 in Section 3.)

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Term` | Terms of queries: variables (all existentially quantified, Sec. 2), constants of the signature (Sec. 2, 4.1), and the two special constants ♂ (Mars) and ♀ (Venus) (Sec. 2, "non-trivial"). |
| `Atom` | Atomic formula `P(t₁,…,tₙ)`. |
| `CQ` | Boolean conjunctive query, a conjunction of atoms. The empty CQ is allowed, as the paper uses it (Def. 30, Sec. 6.2). Atoms without variables are allowed, as in `Good` and `Planet(♂)` (Def. 12, 15). |
| `UCQ` | Boolean UCQ `Φ = ⋁_j φ_j` (Sec. 2). |
| `Instance` | The input pair `(Φ_s, φ_b)` of Theorem 2. |
| `Str` | A finite relational structure whose signature has constants, and in particular ♂ and ♀ (Sec. 2). |
| `Term.eval`, `Atom.Holds` | The usual satisfaction of an atom under an assignment. |
| `CQ.vars` | `var(φ)` (Sec. 2). |
| `CQ.IsHom` | `h : var(φ) → V(D)` is a homomorphism from `canonical structure(φ)` to `D` (Sec. 2). |
| `CQ.eval` | `φ ➋ D = |Hom(φ, D)|` (Sec. 2). |
| `UCQ.eval` | `Φ ➋ D = Σ_j ⟨φ_j ➋ D⟩` (Sec. 2). |
| `Str.NonTrivial` | `D` is non-trivial: `D ⊨ ♂ ≠ ♀` (Sec. 2, after [12]). |
| `IsYes` | `Φ_s ≤∀^nt φ_b`: `Φ_s ➋ D ≤ φ_b ➋ D` for every non-trivial `D` (Sec. 2). |
| `size` | Length of the written-out queries (see below). |

## Modeling choices

1. **Names.** Relation symbols, variables and constants of `Σ` are named by natural numbers.
   ♂ and ♀ are separate constructors of `Term` (`mars`, `venus`), so they are always part of
   the signature, as non-triviality requires.
2. **Signature and arities.** The instance has no explicit signature. The signature is the one
   made up by the symbols that occur in the queries, plus ♂ and ♀. A relation symbol must have a
   single arity. `Instance.WellFormed` requires every relation name to be used with the same
   number of arguments in all atoms of both queries. An input that breaks this is not a pair of
   queries over a signature, so `IsYes` makes it a no-instance.
3. **Interpretation of relations.** In `Str`, a relation symbol is a predicate on lists of
   elements. Only tuples whose length is the arity used in the queries can matter. Because the
   domain is finite, every relation of fixed arity is finite.
4. **Interpretation of constants.** Constants, ♂ and ♀ included, are interpreted by arbitrary
   elements of the domain, and these need not be distinct. This is standard first-order
   semantics, and it is what gives the condition `D ⊨ ♂ ≠ ♀` its content. `Str` interprets
   every constant name `c : ℕ`. Only the finitely many constants that occur in the queries
   affect the counts, so this is the same as quantifying over structures of the queries' finite
   signature.
5. **Domain versus active domain.** The paper takes homomorphisms into `V(D)`, the active
   domain. `Str.Dom` may also contain elements outside the active domain, but this changes no
   count. Every variable of a CQ occurs in some atom, and that atom must be mapped to a tuple of
   the relation, so any homomorphism already lands in the active domain. Only finite domains
   are allowed (`Finite Dom`), since the paper's structures are finite.
6. **Homomorphisms.** `CQ.IsHom D q h` holds for `h : var(q) → Dom` when some (equivalently,
   every) extension of `h` to all variable names satisfies every atom of `q`. Variables are
   replaced by their images, and constants by their interpretations. `CQ.eval` is the cardinality
   of this set of functions on `var(q)`, so it equals `|Hom(q, D)|`. For the empty CQ it is 1.
7. **Bag-set semantics.** Following the paper (Sec. 2), structures are sets of facts, not
   multisets.
8. **UCQs are nonempty.** The paper writes UCQs as `⋁_{j=1}^{j} φ_j`, a disjunction of at least
   one CQ. `IsYes` requires `Φ_s` to have at least one disjunct, so the empty list is a
   no-instance. A CQ appearing several times as a disjunct is counted with multiplicity, as the
   sum in the definition of `Φ ➋ D` prescribes. The order of disjuncts and atoms does not affect
   the semantics.
9. **Variable naming.** Convention 7 (different disjuncts of a UCQ use disjoint variables) is
   only a naming convention. Each disjunct is evaluated on its own, so it does not affect
   `Φ ➋ D`, and the formalization does not impose it.
10. **No pleasantness assumption.** Theorem 2 does not require the queries to be pleasant
    (Def. 8). Atoms without variables are allowed in both queries.
11. **Size.** Queries are measured as written out:
    - each atom counts 1, plus the binary length of its relation name, plus the sizes of its
      arguments;
    - a variable or constant of `Σ` counts 1 plus the binary length of its index;
    - ♂ and ♀ count 1 each;
    - each CQ or disjunct adds 1, and the instance adds 1.

    The binary length of `n` is `max 1 (Nat.size n)`.
