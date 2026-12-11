# Notes on `Problem.lean`

The problem is the one Corollary 5.4 is about: the **minimization problem for
UCRPQs** (Introduction of the paper, full version p. 2):

> Input: a finite alphabet 𝔸, a UCRPQ Γ over 𝔸 and k ∈ ℕ.
> Question: is there a UCRPQ Δ over 𝔸 whose every CRPQ has at most k atoms s.t. Γ ≡ Δ?

This is already a decision problem, so no decision version had to be chosen.

## Definitions and what they formalize

| Lean | Paper |
|---|---|
| `binLen` | binary length of a number, used only by `size` |
| `NFA`, `NFA.Run`, `NFA.Accepts` | the NFAs that describe the regular languages labelling atoms ("General assumptions", §2: "we often assume that the regular languages are described via NFA"); `Accepts` is the language of the NFA |
| `NFA.WellFormed` | NFA over 𝔸: states lie in `{0,…,numStates-1}`, transition letters lie in 𝔸 |
| `Atom` | a CRPQ atom `x —L→ y` (§2) |
| `CRPQ`, `CRPQ.vars` | a CRPQ: tuple of output variables `z̄` (repetitions allowed, footnote 4) and a conjunction of `m ≥ 0` atoms; `vars(γ) = {z₁,…,zₙ} ∪ {x₁,y₁,…,xₘ,yₘ}` (§2, footnote 5) |
| `CRPQ.WellFormed` | CRPQ over 𝔸 with the given output arity |
| `UCRPQ`, `UCRPQ.WellFormed` | a UCRPQ: a finite set of CRPQs (disjuncts) whose output tuples all have the same arity (§2) |
| `GraphDB` | graph database `G = ⟨V(G), E(G)⟩` with `E(G) ⊆ V(G) × 𝔸 × V(G)` (§2) |
| `GraphDB.Path` | directed path labelled by a word; the empty path is labelled by ε (§2) |
| `CRPQ.Satisfies` | "ū satisfies γ on G": a mapping `f : vars(γ) → V(G)` with `f(zᵢ) = uᵢ` and, for every atom `x —L→ y`, a path from `f(x)` to `f(y)` labelled by a word of `L` (§2) |
| `UCRPQ.Satisfies` | evaluation of a union = union of the evaluations (§2) |
| `Equivalent` | `Γ ≡ Δ`: containment both ways, i.e. same evaluation on every graph database; defined for UCRPQs of the same arity (§2) |
| `CRPQ.size`, `NFA.size`, `UCRPQ.size`, `size` | ‖Γ‖, "the size (of a reasonable encoding) of a UCRPQ" (§2), plus the alphabet and `k` |
| `Instance` | input of the minimization problem: 𝔸, Γ, k |
| `IsYes` | the question of the minimization problem |

## Modeling choices

1. **Encoding of languages.** The paper speaks of regular languages and says it
   assumes they are given by NFAs (this is also the representation used in the
   proof of Lemma 5.3, through the number of states r_Γ). Atoms of Γ are therefore
   labelled by NFAs without ε-transitions, given by a number of states, lists of
   initial and final states, and a list of transitions `(p, a, q)`.
2. **The target query Δ** is taken from the same syntax (NFA-labelled UCRPQs over 𝔸).
   NFAs describe exactly the regular languages, so this is the same as quantifying
   over all UCRPQs over 𝔸.
3. **Alphabet, variables, states** are natural numbers. The alphabet is part of the
   instance as a `Finset ℕ`.
4. **Well-formedness goes into `IsYes`.** The instance is pure data. The conditions
   "Γ is over 𝔸" (all transition letters belong to 𝔸), "the NFA states are in range"
   and "all disjuncts of Γ have the declared arity" are part of `IsYes`. An input
   that violates them is a no-instance.
5. **Arity of a UCRPQ.** A UCRPQ carries its arity explicitly, so that the empty union
   (a finite set of CRPQs that is empty) has a well-defined arity. Equivalence requires
   Γ and Δ to have the same arity, since the paper defines containment only for
   UCRPQs whose output arities agree.
6. **Number of atoms.** A CRPQ's atoms are a list, and its number of atoms is the length
   of that list. The paper's `atoms(γ)` is a set. Repeated atoms can only increase the
   count and do not change the semantics, so the existential "Δ whose every CRPQ has
   at most k atoms" is unaffected.
7. **Graph databases.** The paper does not say whether databases are finite. We
   quantify over finite databases (nodes `Fin N`, any `N ≥ 0`, including the empty
   database) whose edge labels lie in 𝔸. The paper's satisfaction uses a mapping on
   `vars(γ)`, so we use a function on the subtype of `vars(γ)`. This makes a CRPQ with
   no variables true on the empty database, as it is in the paper.
8. **Tuples** of nodes are lists. Their length is forced to equal the number of output
   variables by the condition `f(z̄) = ū`.
9. **Size.** Every number (variable names, states, letters, numbers of states, the arity,
   and k) is counted by its binary length (`0` has length 1). The alphabet counts as the
   list of its letters. An NFA is measured by its number of states plus its lists of
   initial states, final states and transitions. A CRPQ is measured by its output tuple
   plus its atoms, and a UCRPQ by its arity plus the sum over its disjuncts. `k` is in
   binary; the paper's footnote 1 notes that unary versus binary does not matter for k.
