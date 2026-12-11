# Notes on `Problem.lean`

Paper: Figueira, Morvan, Romero, *Minimizing Conjunctive Regular Path Queries*.
Target: Theorem 6.2, first sentence: "The minimization problem for CRPQs is
ExpSpace-hard". The problem is the one defined in Section 1 (full version, lines 72–74):

> **Minimization problem for CRPQs.** Input: a finite alphabet A, a CRPQ γ over A and
> k ∈ ℕ. Question: is there a CRPQ δ over A with at most k atoms such that γ ≡ δ?

This is already a decision problem, so no decision version had to be chosen.

## Definitions and their sources in the paper

| Lean | Paper |
|---|---|
| `binLen` | helper: length of the binary representation of a number (1 for 0) |
| `NFA`, `NFA.Run`, `NFA.Accepts` | the NFAs used to describe the regular languages of atoms (Section 2, "General assumptions": "we often assume that the regular languages are described via NFA") |
| `NFA.WellFormed` | an NFA over the alphabet A whose states are those declared |
| `NFA.size` | helper for `size` |
| `GraphDB`, `GraphDB.Path` | graph databases G = ⟨V(G), E(G)⟩ with E(G) ⊆ V(G) × A × V(G); a directed path labelled by a word, where the empty path is labelled by ε (Section 2, "Graph databases" and the CRPQ semantics) |
| `Atom`, `CRPQ` | CRPQ: a tuple of output variables z̄ (repetitions allowed, footnote 4) together with a conjunction of m ≥ 0 atoms x_j −L_j→ y_j (Section 2) |
| `CRPQ.WellFormed` | "a CRPQ over A": all languages are languages over A |
| `CRPQ.numAtoms` | ‖γ‖_at, the number of atoms (Section 2, "General assumptions") |
| `CRPQ.Satisfies` | "ū satisfies γ on G": a mapping f : vars(γ) → V(G) with f(z_i) = u_i and, for each atom, a path from f(x_j) to f(y_j) labelled by a word of L_j (Section 2) |
| `CRPQ.ContainedIn` | containment γ ⫅ γ′ for queries whose output tuples have the same arity (Section 2) |
| `CRPQ.Equiv` | equivalence γ ≡ γ′: γ ⫅ γ′ and γ′ ⫅ γ (Section 2) |
| `CRPQ.size` | helper for `size` (‖γ‖, "the size (of a reasonable encoding)") |
| `Instance` | the input (A, γ, k) |
| `size` | the size of the input |
| `IsYes` | the question of the problem |

## Modeling choices

1. **Alphabet.** The finite alphabet A is given by its cardinality `numLetters`; its
   letters are `0, …, numLetters - 1`. Letters are natural numbers, and the condition that
   a letter belongs to A is checked where needed (`NFA.WellFormed`, `GraphDB.label_lt`).
   The paper puts no restriction on A beyond being finite (it may even be empty).
2. **Representation of regular languages.** The paper defines atoms with arbitrary
   regular languages, and says in "General assumptions" that they are assumed to be
   given by NFAs, which does not affect its complexity bounds. Both the input query γ and the
   quantified query δ use NFAs. Every regular language over A is recognized by an NFA, so
   quantifying over CRPQs with NFAs is the same as quantifying over CRPQs whose atoms carry
   arbitrary regular languages.
   An NFA has states `0, …, numStates - 1`, lists of initial and final states (any number,
   including none), and a list of transitions `(p, a, q)`. Its language is the set of
   words with a run from an initial state to a final state.
3. **Well-formedness is in `IsYes`.** `Instance` holds only data. That the input
   query is "over A" (every letter in its NFAs is `< numLetters`) and that its NFAs only
   mention declared states (`< numStates`) is required in `IsYes`. An input that breaks
   this is a no-instance. The same condition is required of the witness δ ("a CRPQ δ over
   A").
4. **Variables** are natural numbers. vars(γ) is implicit: it is the set of variables that
   occur in the output tuple or in an atom. The paper assumes neither disjointness nor
   inclusion between output variables and atom variables (footnote 5), and output
   variables may repeat (footnote 4); both are allowed.
5. **Assignments.** The mapping f : vars(γ) → V(G) is encoded as a partial map
   `ℕ → Option V` that must be defined on every output variable and every atom variable,
   i.e. on all of vars(γ). This encoding stays faithful on the empty database: there, the
   query with no variables and no atoms is satisfied by the empty tuple, while a query with
   a variable is not.
6. **Databases.** The paper's graph databases are finite edge-labelled directed graphs.
   They are modeled with a finite node type `V` (`Finite V`) and an edge relation
   `E : V → ℕ → V → Prop` whose labels are letters of A. The paper does not say explicitly
   that databases are finite. Finite databases are the standard reading for graph
   databases; for CRPQs, containment is the same over finite and arbitrary databases.
7. **Tuples** of nodes are lists. "ū satisfies γ" requires the list ū to have the same
   length as γ's output tuple (enforced by `List.Forall₂`). Containment and equivalence are
   defined only for queries whose output tuples have the same arity, so `ContainedIn`
   includes that condition. As a result, the witness δ must have the same arity as γ.
8. **Number of atoms.** Atoms are stored in a list, and ‖δ‖_at is the length of that list.
   The paper uses a set of atoms. The two counts can differ only when an atom is repeated,
   and removing repeated atoms gives an equivalent query with fewer atoms. So whether some
   δ with at most k atoms exists does not depend on which count is used.
9. **Size.**
   - The alphabet counts as `numLetters`: an explicitly given finite set of that many
     letters.
   - An NFA counts its number of states, plus the binary lengths of the states in its
     initial and final lists and of the components of each transition.
   - A CRPQ counts 1, plus the binary lengths of its output variables, plus, for each atom,
     the binary lengths of its two variables and the size of its NFA.
   - The bound k counts as its binary length. The paper does not fix an encoding of k, and
     says in footnote 1 that unary or binary does not affect the input size, since one can
     assume k is below the number of atoms of γ.
