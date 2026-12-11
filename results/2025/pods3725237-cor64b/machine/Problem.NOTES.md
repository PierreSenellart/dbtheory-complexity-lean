# Notes on `Problem.lean`

This file formalizes the problems in Corollary 6.4, item 2, of *Minimizing Conjunctive Regular Path
Queries* (Figueira, Morvan, Romero): the CRPQ minimization problem and the UCRPQ minimization problem,
restricted to forest-shaped input queries (footnote 14: "queries whose underlying graph has no
undirected cycle"). For a UCRPQ, every disjunct must be forest-shaped.

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Param` (`crpq`, `ucrpq`) | The fixed part: which of the two problems is meant. "Minimization problem for CRPQs" / "Minimization problem for UCRPQs" (§1, p. 2). |
| `Instance` (`alphabet`, `query`, `k`) | The input of both problems: "A finite alphabet A, a (U)CRPQ over A and k ∈ ℕ". |
| `size` | Length of a reasonable encoding of the input (`‖Γ‖` in §2, "General assumptions"). |
| `IsYes` | The question of each problem: "Is there a CRPQ δ over A with at most k atoms such that γ ≡ δ?" / "Is there a UCRPQ Δ over A whose every CRPQ has at most k atoms s.t. Γ ≡ Δ?". The input query must be forest-shaped. |
| `Atom`, `CRPQ` | A CRPQ (§2): a tuple of output variables z̄ (repetitions allowed, footnote 4) and a conjunction of m ⩾ 0 atoms x —L→ y. |
| `UCRPQ`, `UCRPQ.SameArity` | A UCRPQ (§2): a finite set of CRPQs whose output tuples all have the same arity. |
| `CRPQ.numAtoms` | ‖γ‖_at, the number of atoms. |
| `CRPQ.OverAlphabet`, `regLetters` | A query "over A": its regular languages are over A. |
| `GraphDB`, `PathLabel` | A graph database (§2): an edge-labelled directed graph with E(G) ⊆ V(G) × A × V(G), and directed paths with their labels. The empty path is labelled ε. |
| `CRPQ.Sat`, `UCRPQ.Sat` | The semantics (§2): ū satisfies γ on G if there is a mapping f : vars(γ) → V(G) with f(z̄) = ū such that each atom x —L→ y has a path from f(x) to f(y) labelled by a word of L. A UCRPQ is evaluated as the union of the evaluations of its disjuncts. |
| `UCRPQ.Contained`, `UCRPQ.Equiv`, `UCRPQ.ArityMatch` | Containment Γ ⫅ Γ′ and equivalence Γ ≡ Γ′ (§2), defined for queries whose output arities agree. |
| `CRPQ.underlyingEdges` | The underlying directed multigraph G_γ (§2): γ with its languages removed. It has one edge per atom. |
| `HasUndirectedCycle`, `Joins`, `CRPQ.ForestShaped` | Forest-shaped CRPQs (footnote 14): the underlying graph has no undirected cycle. |
| `bits`, `regSize`, `atomSize`, `crpqSize` | Helpers for `size`. |

## Modeling choices

1. **Encoding of the input.**
   - Letters and variables are natural numbers.
   - The alphabet is a `Finset ℕ`.
   - A CRPQ is a list of output variables plus a list of atoms.
   - A UCRPQ is a list of CRPQs.

   Duplicate atoms or disjuncts in a list do not change the semantics.

2. **Regular languages as regular expressions.** Every language is given as a Mathlib
   `RegularExpression ℕ`. The paper writes its examples with regular expressions. It says that
   using NFAs instead "does not affect any of our complexity bounds" (§2, "General assumptions"),
   so it leaves the representation open. The target query δ/Δ is also written with regular
   expressions. Its languages range over all regular languages over A, which is what "a CRPQ over A"
   means.

3. **One `Instance` type for both problems.** The query field is a list of CRPQs.
   - For `Param.ucrpq` the list is the UCRPQ.
   - For `Param.crpq` the list must contain exactly one CRPQ. Any other list is a no-instance.

4. **Input conditions placed in `IsYes`.** If an input breaks one of these conditions, it is a
   no-instance:
   - the CRPQ problem gets exactly one CRPQ;
   - every letter in the query belongs to the given alphabet A ("over A");
   - all disjuncts of a UCRPQ have the same output arity (part of the definition of a UCRPQ);
   - every disjunct is forest-shaped. This is the restriction in Corollary 6.4(2).

5. **Restrictions on the target query.** The target query (δ or Δ) is restricted only as the
   problem definition says:
   - it is over A;
   - it has at most k atoms per CRPQ;
   - its output arity is that of the input, since the paper defines ⫅ and ≡ only for queries of the
     same arity.

   It does not have to be forest-shaped. The corollary restricts only the input ("restricted to
   forest-shaped CRPQs"), and the minimization problems are defined with an arbitrary target
   query. The target UCRPQ Δ may be empty, because a UCRPQ is a finite set. The input UCRPQ may
   also be empty.

6. **Graph databases.**
   - A database is a finite set of nodes `V` (an arbitrary finite type, possibly empty) with a
     labelled edge relation whose labels lie in A. The paper says "with A being a fixed finite
     alphabet".
   - The paper does not say explicitly that databases are finite; finiteness is the standard
     convention. Containment of UCRPQs is the same over finite and over arbitrary databases: a
     counterexample on an infinite database restricts to a finite one, namely the finitely many
     nodes and edges of the witnessing paths and of the tuple. UCRPQ satisfaction is preserved by
     extensions, so the second query still fails there.
   - Output tuples are lists of nodes. A tuple of the wrong length satisfies no query of that
     arity.

7. **Assignment of variables.** The mapping f : vars(γ) → V(G) is modeled as `f : ℕ → Option V`.
   Every output variable and every variable of an atom must be mapped to `some` node. Other
   numbers are irrelevant. This handles a database with no nodes faithfully: a Boolean CRPQ with
   no variables holds on it, and any query that has a variable fails on it.

8. **Undirected cycles.** The underlying graph is a directed multigraph with one edge per atom.
   - An undirected cycle is formalized as a closed trail of length n ⩾ 1, ignoring orientation: n
     pairwise distinct edges (distinct as atoms, by position) e₀,…,e_{n−1} and vertices
     v₀,…,v_n = v₀ such that e_j joins v_j and v_{j+1}. Requiring the vertices to be distinct as
     well would not change which graphs have a cycle, since every closed trail contains a cycle.
   - In this multigraph setting, a self-loop atom x —L→ x is a cycle. So are two atoms between the
     same two variables, in either direction.
   - Output variables that occur in no atom are isolated vertices and do not affect cycles.

9. **Sizes.**
   - Each natural number (letter, variable, k) counts as the length of its binary representation
     (`bits`, at least 1).
   - A regular expression counts one unit per constructor, plus the binary length of each letter.
   - Each CRPQ adds one unit, plus the sizes of its output variables and atoms.
   - The instance adds one unit, plus the size of the alphabet (the binary lengths of its letters),
     of every disjunct, and of k.

   Footnote 1 notes that encoding k in unary or in binary does not matter. Here k is in binary.

10. **Decision problem.** The paper defines both minimization problems directly as decision
    problems (given k, is there an equivalent query of size at most k). These are the problems
    formalized here, with size measured as the number of atoms: for a UCRPQ, the maximum over its
    disjuncts.
