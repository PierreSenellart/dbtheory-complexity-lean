# Notes on `Problem.lean`

The problem is CQfDP, as defined in the Introduction of the published paper (PODS 2016):

> The instance … is a set of conjunctive queries Q = {Q1, …, Qk}, and another such query Q0.
> The question is whether Q determines Q0, which means that for each two database instances
> (that is finite relational structures) D1 and D2 such that Q(D1) = Q(D2) for each Q ∈ Q,
> it also holds that Q0(D1) = Q0(D2).

The notions it uses (structure, signature with constants, CQ, canonical structure, `Q(D)`)
are those of Section 2.1 ("Basic notions"). The published paper and the full version
(arXiv:1512.01681v1) state Theorem 1 and define CQfDP in the same words, so there is no
difference between them to record.

## Definitions and what they formalize

| Lean | Paper |
|---|---|
| `Signature` | The signature Σ (§2.1): relation symbols with arities, plus constants ("Apart from predicate symbols Σ can also contain constants"). |
| `Term`, `Atom`, `CQ` | A conjunctive query `Q(x̄) = ∃ȳ Ψ(ȳ, x̄)` (§2.1): a conjunction of atoms whose arguments are variables or constants of Σ. `free` is x̄ = x1,…,xl. Every other variable of Ψ is in ȳ. |
| `Instance` | An instance of CQfDP: a set Q of CQs and a CQ Q0, all over a signature Σ (the paper's restatement CQfDP.2 in §4.2 says "all of them over some signature Σ"). |
| `Term.WellFormed`, `Atom.WellFormed`, `CQ.WellFormed` | "CQ over Σ": the relation symbols are those of Σ, with the right arities, and the constants are constants of Σ. Also, x1,…,xl are distinct variables. |
| `Struct`, `Struct.WellFormed` | A finite relational structure D over Σ (§2.1): a finite set Dom(D) of elements and a finite set of atoms, whose arguments are elements of D and whose predicates are from Σ. Each constant c of Σ satisfies c ∈ Dom(D). |
| `Term.eval`, `view` | `Q(D) = {ā : D ⊨ Q(ā)}`, the "view defined by Q over D" (§2.1). Here `D ⊨ Q(a1,…,al)` holds when some homomorphism from the canonical structure A[Ψ] to D maps each xi to ai and is the identity on constants. |
| `FinitelyDetermines` | "Q determines Q0" in the finite sense used by CQfDP. |
| `IsYes` | Yes-instances: well-formed, and Q finitely determines Q0. |
| `size` | Size of a textbook encoding of the instance. |

## Modeling choices

1. **Data-only instance; well-formedness goes in `IsYes`.** `Instance` is plain data with no
   proof fields. An input whose queries are not over its signature is a **no-instance**:
   `IsYes` requires `CQ.WellFormed` for every view and for Q0. An input is not over its
   signature if it uses an undeclared relation symbol, uses an atom with the wrong number of
   arguments, uses an undeclared constant, or repeats a free variable.
2. **The signature is part of the input.** The paper says the queries are "over some
   signature Σ", so Σ is given explicitly: a list of arities, where relation symbol `i` has
   arity `arities[i]`, and a list of constants. Σ matters beyond the queries in one way: every
   structure over Σ must contain all constants of Σ in its domain.
3. **Elements and constants.** Elements of structures are natural numbers, which gives a
   common countable universe for D1 and D2, so their views can be compared as sets of tuples.
   A constant of Σ is a natural number, and it denotes that same element in every structure.
   - The paper says "if c is a constant from Σ and D is a structure over Σ then c ∈ Dom(D)".
   - In its construction, constants are elements shared by all the structures and copies
     considered (footnote 16: "they belong to all the copies").
   - Its restatement CQfDP.2 evaluates both colours over one structure, so both colours share
     the constants.

   So constants are interpreted rigidly and identically in D1 and D2, and distinct constants
   denote distinct elements.
4. **Set of views as a list.** Q = {Q1,…,Qk} is given as a `List CQ`. Duplicates and order do
   not matter. The list may be empty (k = 0).
5. **Free variables.** The tuple x̄ is a list of variables, required to be pairwise distinct
   (see item 1). The view `Q(D)` is a set of tuples of length l, in the order of x̄. A free
   variable may also fail to occur in Ψ; Lean then reads `Q(ā)` with the usual first-order
   semantics: that variable ranges over Dom(D). When every free variable occurs in Ψ, this
   coincides with the paper's homomorphism definition. A query with l = 0 is Boolean: its view
   is either `{[]}` or `∅`.
6. **Satisfaction.** `D ⊨ Q(ā)` is modelled by an assignment `ν : ℕ → ℕ` of elements to
   variables. Constants evaluate to themselves. Each free variable xi is sent to ai ∈ Dom(D),
   and every atom of Ψ must become an atom of D. This is exactly the existence of a
   homomorphism A[Ψ] → D with h(xi) = ai that fixes the constants.
7. **Structures.**
   - Structures range over all finite structures over Σ (`Struct.WellFormed`), and D1 and D2
     may have different domains.
   - Elements of Dom(D) that occur in no atom are allowed, since the paper's structures are
     "a set of elements … and a set of relational atoms".
   - Empty domains are allowed when Σ has no constants; the paper does not exclude them.
   - Relation symbols of arity 0 are allowed.
8. **Size.**
   - Each number (arity, constant, relation symbol index, variable name) counts as the length
     of its binary representation (`numSize n = max 1 (Nat.size n)`).
   - Each list element adds one more unit, and each list or structure adds a constant overhead.
   - The size of an instance is the sum of the sizes of the signature, of all the views, and
     of Q0.
