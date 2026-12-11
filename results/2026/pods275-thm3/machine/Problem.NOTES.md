# Notes on `Problem.lean`

Formalized result: Theorem 3 of Marcinkowski & Ostropolski-Nalewaja, *Bag Semantics Query
Containment: The CQ vs. UCQ Case and Other Stories*: for each rational ε > 0, the problem
"Given Boolean CQs βs and βb, does (1 + ε) · βs ≤∀^nt βb?".

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Param = {ε : ℚ // 0 < ε}` | "for each rational ε > 0" (Theorem 3). The proof's extra assumption ε ≤ 1 (Sec. 10.1) is described there as a convenience, so it is not imposed. |
| `Const` (`venus`, `mars`, `named c`) | Constants of the signature (Sec. 2 and 4.1): the special constants ♀ (Venus) and ♂ (Mars), plus any other constants. |
| `Term`, `Atom`, `CQ` | Boolean conjunctive queries (Sec. 2): conjunctions of atoms whose arguments are variables or constants. All variables are existentially quantified, and none are free. |
| `Instance` | The input: the pair of Boolean CQs βs, βb. |
| `CQ.vars` | var(Φ), the set of variables occurring in the query (Sec. 2). |
| `Str` | A finite relational structure with constants (Sec. 2). |
| `Str.NonTrivial` | "non-trivial": ♂ and ♀ are in the signature and D ⊨ ♂ ≠ ♀ (Sec. 2, following [12]). |
| `IsHom`, `CQ.apply` | Hom(ϕ, D), the functions h : var(ϕ) → V(D) that are homomorphisms from canonical structure(ϕ) to D. Then ϕ ➋ D = \|Hom(ϕ, D)\| (Sec. 2). |
| `IsYes ε I` | (1 + ε) · βs ≤∀^nt βb: for every non-trivial D, (1 + ε) · ⟨βs ➋ D⟩ ≤ βb ➋ D. Here r · Ψ means (r · Ψ) ➋ D = r · ⟨Ψ ➋ D⟩ (Sec. 2). The comparison is done in ℚ. |
| `WellFormed` | Implicit in "CQs over a relational signature": every relation symbol has one arity. |
| `size` | The usual symbol count of the two queries. |

## Modeling choices

1. **Names.** Relation symbols, variables, and the constants other than ♀ and ♂ are named by
   natural numbers. ♀ and ♂ are separate constructors, so they are always distinct symbols
   and always belong to the signature.
2. **Arity consistency (a condition in `IsYes`).** A CQ over a signature uses each relation
   symbol with one fixed arity. The `Instance` type does not enforce this. Instead, `IsYes`
   requires `WellFormed`: any two atoms of βs or βb with the same relation name have the
   same number of arguments. An input that breaks this is therefore a no-instance.
3. **Structures.** A structure is a finite domain `Fin n`, an interpretation of every
   constant, and a finite set of facts (relation name, tuple of elements).
   - Every constant symbol gets an interpretation. Only the constants that occur in the
     queries affect the counts, so this is the same as taking the signature of the queries
     together with ♀ and ♂.
   - Facts whose tuple length differs from a symbol's arity in the queries never match an
     atom, so they do not affect the counts.
   - The paper places no unique-name assumption on constants. Non-triviality only requires
     ♂ ≠ ♀, so any other constants may be interpreted by the same element.
4. **Domain vs. active domain.** The paper takes V(D) to be the active domain. Here the
   domain is all of `Fin n`. Every variable of a CQ occurs in some atom, so every
   homomorphism maps variables into the active domain, and |Hom(ϕ, D)| is the same either
   way.
5. **Bag-set semantics.** The paper says its structures are sets of facts, not
   multisets. `facts` is therefore a `Finset`, and the queries are counted by
   homomorphisms.
6. **Evaluating terms.** `Term.eval` takes a map defined on `var(β)`. A fallback sends
   variables outside that set to ♀, but it is never used, because `IsHom` only evaluates
   the variables of β itself.
7. **Duplicate atoms.** A CQ is a list of atoms. Repeated atoms do not change Hom(ϕ, D).
   They are only counted in `size`.
8. **Size.** Each number (a variable, constant, or relation name) counts as the length of
   its binary representation, `bits n = max 1 (Nat.size n)`.
   - Each term, atom and query adds one symbol for its own structure.
   - ♀ and ♂ count 1 each.
   - The size of an instance is the sum of the sizes of the two queries.
   - The paper does not discuss size. ε is fixed, so it is not counted.
