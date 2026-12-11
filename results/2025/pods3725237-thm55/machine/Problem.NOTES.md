# Notes on `Problem.lean`

Paper: Figueira, Morvan, Romero, *Minimizing Conjunctive Regular Path Queries*.
Result: Theorem 5.5, "The minimization problem for UCRPQ(SRE) is Π^p_2-complete". Footnote 12
says this means the minimization problem for UCRPQs, restricted to input instances that are
UCRPQ(SRE). The minimization problem for UCRPQs is defined in Section 1:

> Input: a finite alphabet A, a UCRPQ Γ over A and k ∈ ℕ.
> Question: is there a UCRPQ Δ over A whose every CRPQ has at most k atoms such that Γ ≡ Δ?

So the input query Γ must use SREs, while the sought query Δ may use any regular languages.
This is already a decision problem, so no decision version had to be chosen.

## Definitions and the paper's definitions they formalize

| Lean | Paper |
|---|---|
| `SREFactor`, `SRE` | Simple regular expressions (Section 1, items (i)–(ii), and footnote 2): concatenations of factors `a⁺` (`SREFactor.plus a`) or `a₁ + ⋯ + aₘ` (`SREFactor.alt [a₁,…,aₘ]`). |
| `SREFactor.lang`, `SRE.lang` | The languages these expressions denote: `a⁺ = {aⁿ : n ≥ 1}`, `a₁+⋯+aₘ = {a₁,…,aₘ}`, and concatenation. |
| `SRE.IsOver` | "SRE over A": at least one factor, `m ≥ 1` in every sum, and every letter in `A`. |
| `reIsOver` | A regular expression (Mathlib's `RegularExpression ℕ`) over `A`. This is how the regular languages of Δ are given. |
| `CRPQ` | CRPQ (Section 2): a tuple of output variables `z̄` (repetitions allowed, footnote 4) and a conjunction of atoms `x —L→ y`. |
| `CRPQ.IsVar` | `vars(γ) = {z₁,…,zₙ} ∪ {x₁,y₁,…,xₘ,yₘ}` (Section 2). |
| `UCRPQ` | UCRPQ (Section 2): a finite set of CRPQs (the disjuncts) whose output tuples all have the same arity. |
| `UCRPQ.WellFormed` | The same-arity requirement, plus "over A" for the languages. |
| `PathLabel`, `IsGraphOver` | Graph databases `G = ⟨V(G), E(G)⟩` with `E(G) ⊆ V(G) × A × V(G)`, and directed paths labelled by words (the empty path is labelled by ε). |
| `CRPQ.Satisfies` | "`ū` satisfies `γ` on `G`" (Section 2): there is a mapping `f : vars(γ) → V(G)` with `f(zᵢ) = uᵢ`, and for each atom a path from `f(xⱼ)` to `f(yⱼ)` labelled by a word of `Lⱼ`. |
| `UCRPQ.Satisfies` | Evaluation of a union: the union of the evaluations of the disjuncts. |
| `Equivalent` | `Γ ≡ Δ`: containment `⫅` in both directions (Section 2). |
| `Instance` | The input `(A, Γ, k)`, where Γ is a UCRPQ labelled by SREs. |
| `size` | Size of a reasonable encoding of the input (`∥Γ∥`, Section 2). |
| `IsYes` | The question of the minimization problem for UCRPQs, together with the requirement that the input is a UCRPQ(SRE) over A. The number of atoms of a CRPQ is `∥δ∥_at`, and "every CRPQ has at most k atoms" means `∥Δ∥_at = max_{δ∈Δ} ∥δ∥_at ≤ k`. |

## Modeling choices

1. **Letters and variables are natural numbers.** The alphabet `A` is a `Finset ℕ`. Variables of
   queries are natural numbers. Their names have no effect on the semantics.
2. **Well-formedness lives in `IsYes`.** An instance carries only data. If an input is not a
   well-formed UCRPQ(SRE) over `A`, it is a no-instance. This covers a disjunct whose output
   tuple length differs from the declared arity, a letter outside `A`, an SRE with no factor,
   and a sum `a₁ + ⋯ + aₘ` with `m = 0`.
3. **SREs are non-empty, with m ≥ 1.** The paper says only "concatenations of expressions of the
   form (i) `a⁺` … or (ii) `a₁ + ⋯ + aₘ`". I require at least one factor, so ε is not an SRE;
   the proof of Lemma E.17 states that no SRE language contains the empty word. I also require
   `m ≥ 1` in every sum. Only the input Γ is restricted to SREs.
4. **The arity is explicit.** A UCRPQ has an `arity` field, and every disjunct must have that
   many output variables. This also gives a meaning to the empty union (the empty query of a
   given arity). Δ must have the same arity as Γ, since the paper defines containment and
   equivalence only between UCRPQs whose output tuples have the same arity.
5. **The languages of Δ are regular expressions.** Section 2 allows any regular language, and the
   paper often assumes NFAs instead. Regular expressions describe exactly the regular
   languages (Kleene's theorem), so the existential over Δ ranges over the same queries. Δ's
   letters must belong to `A` ("a UCRPQ Δ over A").
6. **Atoms are a list.** Both the conjunction of atoms and the set of disjuncts are lists. The
   number of atoms of `δ ∈ Δ` is the length of its atom list. Removing duplicate atoms gives an
   equivalent query that is no longer, so in the existential this is the same as counting the
   set `atoms(δ)`.
7. **Graph databases are finite.** A graph database is `(Fin N, E)` for some `N` (`N = 0` is
   allowed), with an edge relation `E` whose labels lie in `A`. The paper does not say whether
   databases are finite; finite databases are the standard choice. A UCRPQ is satisfied by a
   tuple exactly when some expansion maps homomorphically into the database, and such a
   witness is finite. So containment and equivalence are the same whether infinite databases
   are allowed or not.
8. **Variable assignments are partial.** The mapping `f` is defined only on `vars(γ)`, not on all
   of ℕ, exactly as in the paper. This matters on the empty database: a CRPQ with no
   variables is satisfied there, and every other CRPQ is not.
9. **Tuples are lists of nodes.** Equivalence quantifies over all lists. A list whose length
   differs from the arity satisfies no disjunct of a well-formed query.
10. **Size.** Every number (letter, variable, arity, `k`) is counted by the length of its binary
    representation, `bits n = ⌊log₂ n⌋ + 1`. Constructors and list entries add unit overheads.
    The size is the sum over the alphabet, the arity, every atom (its two variables and its SRE),
    every output variable, and `k`. Footnote 1 of the paper notes that unary or binary `k`
    makes no difference; binary is used.
