# Notes on `Problem.lean`

Source: Figueira, Morvan, Romero, *Minimizing Conjunctive Regular Path Queries* (full version,
arXiv:2504.00612). Target: Corollary 6.4, item 1 — the CRPQ and UCRPQ minimization problems
restricted to input queries of path-width at most 1.

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Param` (`crpq` / `ucrpq`) | The two problems "Minimization problem for CRPQs" and "Minimization problem for UCRPQs" (Introduction, p. 2). The fixed part is which of the two problems is meant. |
| `Instance` (`alphabet`, `query`, `bound`) | The input "a finite alphabet A, a CRPQ γ (resp. UCRPQ Γ) over A and k ∈ ℕ" (Introduction, p. 2). |
| `CRPQ` (`outputs`, `atoms`) | CRPQ (§2): a tuple of output variables `z̄ = (z₁,…,zₙ)` (repetitions allowed, footnote 4) and a conjunction of `m ≥ 0` atoms `xⱼ —Lⱼ→ yⱼ`. |
| `CRPQ.vars` | `vars(γ) = {z₁,…,zₙ} ∪ {x₁,y₁,…,xₘ,yₘ}` (§2). |
| `CRPQ.numAtoms` | `‖γ‖_at`, the number of atoms (§2, "General assumptions"). |
| `CRPQ.edges`, `CRPQ.PathWidthAtMost` | Underlying graph `G_γ` of a CRPQ: the directed multigraph obtained by ignoring the languages (§2), and its path-width. |
| `PathWidthAtMost` | Path-width (standard notion; not defined in the paper, see below). |
| `RegexOver`, `CRPQ.IsOver` | "CRPQ over A". |
| `GraphDB`, `GraphDB.IsOver` | Graph database `G = ⟨V(G), E(G)⟩` with `E(G) ⊆ V(G) × A × V(G)` (§2). |
| `HasPath` | Directed path labelled by a word; the empty path is labelled `ε` (§2). |
| `CRPQ.Satisfies` | "`ū` satisfies γ on G": a mapping `f : vars(γ) → V(G)` with `uᵢ = f(zᵢ)` and, for every atom, a path from `f(xⱼ)` to `f(yⱼ)` labelled by a word of `Lⱼ` (§2). |
| `UCRPQ`, `UCRPQ.Satisfies`, `UCRPQ.SameArity` | UCRPQ: a finite set of CRPQs (disjuncts) whose output tuples have the same arity; its evaluation is the union of the evaluations (§2). |
| `UCRPQ.ContainedIn`, `UCRPQ.Equiv` | Containment `Γ ⫅ Γ'` and equivalence `Γ ≡ Γ'` (§2). A CRPQ is identified with the one-disjunct UCRPQ. |
| `InputOK` | Input conditions: the query is over A, has path-width ≤ 1 (for a UCRPQ, every disjunct), and its disjuncts have a common arity. |
| `Candidate` | The sought query: a (U)CRPQ over A whose every CRPQ has at most k atoms, of the same arity as the input. |
| `IsYes .crpq` | "Is there a CRPQ δ over A with at most k atoms such that γ ≡ δ?" with γ of path-width ≤ 1. |
| `IsYes .ucrpq` | "Is there a UCRPQ Δ over A whose every CRPQ has at most k atoms such that Γ ≡ Δ?" with every disjunct of Γ of path-width ≤ 1. |
| `size`, `natSize`, `regexSize`, `crpqSize` | Size of the input (the paper's `‖Γ‖`, "size of a reasonable encoding"). |

## Modeling choices

1. **Alphabet is part of the instance.** The problem statements in the Introduction list
   "a finite alphabet A" as part of the input, so `Param` is only the choice CRPQ/UCRPQ and the
   alphabet is a field of `Instance` (a `Finset ℕ`; letters are natural numbers). The
   preliminaries' phrase "A being a fixed finite alphabet" is read as fixing A for a given
   instance.
2. **Single type of instances for both problems.** The query of an instance is a list of
   CRPQs (the disjuncts). For `Param.ucrpq` it is the UCRPQ Γ. For `Param.crpq` the input must be
   a single CRPQ; an instance whose list does not have exactly one element is a no-instance
   (condition `I.query.length = 1` in `IsYes`).
3. **Conditions on the input moved into `IsYes`.** `Instance` carries data only. The following
   restrictions are conjuncts of `IsYes` (violating inputs are no-instances): every letter
   in the query belongs to A; every disjunct has path-width ≤ 1; all disjuncts have the same
   arity; and (CRPQ problem) exactly one disjunct.
4. **Path-width restriction applies to the input query only.** As stated in the task, the
   restriction "queries of path-width at most 1" concerns the query of the instance (each
   disjunct for a UCRPQ). The query δ / Δ whose existence is asked is an arbitrary (U)CRPQ over A,
   as in the unrestricted problem.
5. **Path-width of a CRPQ.** The paper does not define path-width; it uses notions of the
   underlying directed multigraph `G_γ` (vertices `vars(γ)`, one edge per atom), adapted "in the
   natural way" to graphs. We take the standard path-width of the underlying undirected graph:
   orientation, parallel edges and self-loops are irrelevant; isolated (e.g. output-only)
   variables are vertices. Path-width ≤ w means a sequence of bags of size ≤ w + 1, covering
   all vertices and all edges, in which the bags containing any given vertex are consecutive.
   Output variables receive no special treatment.
6. **Regular languages given by regular expressions.** Atoms are labelled by regular
   expressions (Mathlib's `RegularExpression ℕ`: `0`, `ε`, letters, `+`, concatenation, `*`),
   with language `matches'`. The paper presents queries with regular expressions and says it
   "often assumes" NFAs instead "which does not affect any of our complexity bounds"; we use
   regular expressions as the input encoding. For the sought query δ / Δ, quantifying over
   regular expressions over A is the same as quantifying over regular languages over A.
7. **Atoms as a list.** A CRPQ's atoms form a list; `‖γ‖_at` is the list length. Duplicate
   atoms can be dropped without changing the semantics, so the existence of a δ with at most k
   atoms is unaffected. Likewise a UCRPQ ("finite set of CRPQs") is a list of CRPQs; the empty
   UCRPQ (no disjunct) is allowed.
8. **Arity of the sought query.** δ (resp. every disjunct of Δ) must have the arity of the
   input disjuncts, and the disjuncts of Δ must share one arity (a UCRPQ, and containment is
   only defined between queries of equal arity). When the input UCRPQ is empty, only the
   common-arity condition on Δ is imposed.
9. **Graph databases.** Semantics quantifies over finite graph databases whose nodes are
   natural numbers and whose edge labels are in A. Queries are invariant under renaming of
   nodes, so representing nodes by naturals loses nothing. Databases are finite. CRPQ
   satisfaction is witnessed by finite expansions, so containment over all databases and
   over finite ones is the same.
10. **Variables** are natural numbers; the assignment `f` in `CRPQ.Satisfies` is a function
    `ℕ → ℕ`, of which only its values on `vars(γ)` matter (they must be nodes of G).
11. **Size.** Each natural number (letter, variable, k) counts for its binary length plus one
    (`natSize n = Nat.size n + 1`). A regular expression counts for the number of nodes of its
    syntax tree, plus the binary lengths of its letters. A CRPQ counts 1 plus its output
    variables and, per atom, its two variables and its regular expression. The instance size is
    the alphabet (sum of the letter sizes) plus the sum of the disjunct sizes plus the size of k.
    k is in binary (footnote 1 of the paper says unary or binary makes no difference).
