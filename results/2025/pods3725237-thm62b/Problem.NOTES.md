# Notes on `Problem.lean`

Source: Figueira, Morvan, Romero, *Minimizing Conjunctive Regular Path Queries*.
This formalizes Theorem 6.2, second sentence: for a fixed alphabet, the problem of deciding,
given a Boolean CRPQ over this alphabet with only four variables, whether it is
equivalent to a Boolean CRPQ with a single atom. The problem is the
"Minimization problem for CRPQs" (Section 1), with the alphabet fixed, the bound `k = 1`,
and the input restricted to Boolean CRPQs with four variables.

## Declarations and the paper's definitions they formalize

- `Param := ℕ`: the fixed finite alphabet `A` (Section 2, "Graph databases": "a fixed finite
  alphabet"). A value `p` stands for the alphabet `Fin p`. Up to renaming letters, every
  finite alphabet is of this form.
- `NFAData`: an NFA (Section 2, "General assumptions": regular languages are given by NFAs).
  It consists of a list of transitions `(s, a, t)`, a list of initial states and a list of
  final states. States and letters are natural numbers. `NFAData.toNFA` / `NFAData.lang`
  turn it into Mathlib's `NFA (Fin p) ℕ` and its accepted `Language (Fin p)`.
- `Atom`: a CRPQ atom `x —L→ y` (Section 2, "Conjunctive regular path queries").
- `BoolCRPQ`, `Instance := BoolCRPQ`: a Boolean CRPQ, i.e. a CRPQ with no output
  variable. It is a finite conjunction (list) of atoms. `BoolCRPQ.vars` is `vars(γ)`, the
  set of variables occurring in the atoms.
- `size`: the size `‖γ‖` of a reasonable encoding. It is the sum over atoms of 1 plus the
  binary lengths of the two variables plus the NFA size. The NFA size is one unit per list
  entry plus the binary length (`bitLen n = max 1 (Nat.size n)`) of every state and letter
  number occurring in it.
- `GraphDB`, `GraphDB.PathLabel`: a graph database `G = ⟨V(G), E(G)⟩` with
  `E(G) ⊆ V(G) × A × V(G)`, and directed paths labelled by words. As in the paper, the empty
  path is labelled by `ε`.
- `Satisfies`: the paper's semantics. There must be a mapping `f : vars(γ) → V(G)` such that
  every atom `x —L→ y` has a path from `f(x)` to `f(y)` labelled by a word of `L`. Because the
  query is Boolean, there is no condition on output variables.
- `Equivalent`: query equivalence `≡`, meaning containment in both directions over all
  graph databases on the alphabet `A`.
- `IsYes p q`: `q` is over the alphabet `Fin p`, `q` has at most four variables, and some
  Boolean CRPQ `δ` over `Fin p` with at most one atom satisfies `q ≡ δ`.

## Modeling choices

1. **Input restrictions placed in `IsYes`.** The instance carries no proofs. The
   conditions "over this alphabet" (every NFA letter of `q` is `< p`) and "with only four
   variables" (`|vars(q)| ≤ 4`) are conjuncts of `IsYes`. An input that violates them is a
   no-instance.
2. **"Only four variables" is read as "at most four variables".** The paper writes
   `‖γ‖var` for the number of variables. Variable names are arbitrary natural numbers, and
   only the number of distinct variables occurring in the query is bounded.
3. **"Single atom" is read as "at most one atom".** This is the minimization problem with
   `k = 1`, which asks for "at most `k` atoms". The paper's proof also shows equivalence with
   "a Boolean CRPQ with at most one atom" (Claim E.2 and the final sentence of the proof).
4. **Languages are given by NFAs**, following the paper's general assumption in Section 2.
   NFAs have no ε-transitions. States are natural numbers, and the automaton has only the
   finitely many states that occur in its lists. The target query `δ` is a Boolean CRPQ of
   the same form. Every regular language over `A` is recognized by such an NFA, so `δ` ranges
   over all Boolean CRPQs over `A` with at most one atom. Transitions of `δ` on letters
   `≥ p` are never used, so they have no effect.
5. **Graph databases are finite**, with node set `Fin n` for some `n` and a finite edge set.
   The paper does not say whether databases are finite; finite databases are the standard
   setting. The empty database (`n = 0`) is allowed because the paper does not exclude it.
   The semantics maps only `vars(γ)` into the nodes, exactly as in the paper. So the
   zero-atom Boolean query holds on every database, including the empty one.
6. **Size.** The paper gives no explicit encoding beyond "a reasonable encoding". Every
   number (variable name, state, letter) is counted by its binary length, and every list
   entry adds a constant overhead. The fixed alphabet is not part of the size.
