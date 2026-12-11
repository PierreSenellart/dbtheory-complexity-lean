# Notes on Problem.lean

Source: Figueira, Morvan, Romero, *Minimizing Conjunctive Regular Path Queries*,
Proposition 3.3: “Testing whether a (U)CRPQ is non-redundant is ExpSpace-complete.”
There are two problems, one per value of the fixed part: non-redundancy of CRPQs and
non-redundancy of UCRPQs.

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `NFA`, `NFA.Run`, `NFA.Accepts` | The regular languages of atoms. §2, “General assumptions”: languages are given by NFAs. |
| `Atom` | An atom `x —L→ y` (§2, “CRPQs and UCRPQs”). |
| `CRPQ` | A CRPQ: a tuple of output variables `z̄` (repetitions allowed, footnote 4) and a conjunction `⋀_{j=1}^m x_j —L_j→ y_j` with `m ≥ 0`. |
| `CRPQ.vars` | `vars(γ) = {z_1..z_n} ∪ {x_1, y_1, …, x_m, y_m}`. |
| `UCRPQ`, `UCRPQ.WellFormed` | A UCRPQ: a finite set of CRPQs (disjuncts) whose output tuples all have the same arity. |
| `GraphDB`, `GraphDB.WellFormed` | A graph database `G = ⟨V(G), E(G)⟩` with `E(G) ⊆ V(G) × A × V(G)`. |
| `GraphDB.Path` | A directed path in `G` labelled by a word. The empty path is labelled by ε. |
| `CRPQ.Satisfies` | “`ū` satisfies `γ` on `G`”: there is a map `f : vars(γ) → V(G)` with `u_i = f(z_i)`, and for each atom a path from `f(x_j)` to `f(y_j)` labelled by a word of `L_j`. |
| `UCRPQ.Satisfies` | The evaluation of a union is the union of the evaluations of its disjuncts. |
| `UCRPQ.Contained`, `UCRPQ.Equivalent` | Containment `Γ ⫅ Γ'` and equivalence `Γ ≡ Γ'` (§2). |
| `UCRPQ.removeAtom`, `UCRPQ.Redundant`, `UCRPQ.NonRedundant` | §3.1, “Redundancy”: a redundant atom is an atom whose removal results in an equivalent query. A query is non-redundant when it has no redundant atom. |
| `Param` (= `QueryClass`) | The class of queries: CRPQs or UCRPQs. |
| `Instance` | The input query. |
| `size` | `‖Γ‖`, “the size (of a reasonable encoding) of a UCRPQ”. |
| `IsYes` | The query is a well-formed member of the class and is non-redundant. |

## Modeling choices

1. **Alphabet.** The paper fixes a finite alphabet `A`. However, the proof of
   Proposition 3.3 adds a fresh letter `@_i` for each atom, so the alphabet is not
   bounded independently of the input. For that reason letters are natural numbers
   and come with the instance: the alphabet is, in effect, the set of letters that
   occur in the NFAs. Databases may use any natural number as an edge label. This
   does not change containment or equivalence: an edge whose label occurs in no
   automaton of either query cannot lie on a witnessing path, so it never affects
   satisfaction.
2. **Encoding of regular languages.** Languages are given by NFAs, as the paper
   assumes. An NFA is given by lists of initial states, final states and
   transitions `(p, a, q)`, with states and letters in `ℕ`. There are no
   ε-transitions. The NFA has no separate state count: its states are the numbers
   that occur in these lists.
3. **Variables** are natural numbers. A mapping `f : vars(γ) → V(G)` is
   represented by a function `ℕ → ℕ` that must send every variable in `vars(γ)` to
   a node of `G`. Its values elsewhere play no role. This keeps the paper's
   semantics exactly, including on databases with no nodes.
4. **Databases** have finitely many nodes and edges, named by natural numbers. The
   paper does not say whether databases are finite. Restricting to finite databases
   is the usual convention for databases. For CRPQs it also does not change
   containment, since the expansions are finite.
5. **Atoms form a list.** A conjunction is a list of atoms. Removing an atom means
   deleting one entry of the list (`List.eraseIdx`), and the output tuple is
   unchanged. If two list entries are identical, removing one of them gives an
   equivalent query, so such a query is redundant.
6. **UCRPQs form a list of disjuncts.** A UCRPQ is a list of CRPQs.
   Proposition 3.3 is about redundant *atoms*, so redundancy is only about removing
   one atom from one disjunct. Removing a whole disjunct is not a step that can
   make a query redundant. The empty union is allowed: it has no atoms and is
   therefore non-redundant.
7. **Restrictions on the input are conditions in `IsYes`.** `Instance` is the same
   type, a list of CRPQs, for both values of `Param`.
   - For `Param = crpq`, an input is valid only if it has exactly one disjunct.
     Any other list is a no-instance.
   - For `Param = ucrpq`, an input is valid only if all disjuncts have output
     tuples of the same arity (`UCRPQ.WellFormed`). Any other list is a
     no-instance.

   For a single CRPQ the arity condition always holds.
8. **Size.** Every natural number (variable, state, letter) counts as the length
   of its binary representation, `max 1 (Nat.size n)`. The size also adds one unit
   for each structural item: the instance, each disjunct, each atom and each NFA.
   This is a standard textbook measure of the encoding size `‖Γ‖`.
