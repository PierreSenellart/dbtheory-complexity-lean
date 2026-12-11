# Notes on `Problem.lean`

Source: Figueira, Morvan, Romero, *Minimizing Conjunctive Regular Path Queries*.
The result is Theorem 7.2 (Section 7, "Discussion", paragraph "Variable minimization").
It is about the two problems defined just before it:

> **Variable-minimization problem for CRPQs (resp. for UCRPQs)**
> Input: A finite alphabet A, a CRPQ (resp. UCRPQ) γ over A and k ∈ ℕ.
> Question: Does there exist a CRPQ (resp. UCRPQ) δ over A with at most k variables
> (resp. whose every CRPQ has at most k variables) s.t. γ ≡ δ?

The paper already states these as decision problems, so no decision version had to be
chosen. As the task requires, the fixed part is the class of queries (CRPQs or UCRPQs).
The measured part is the triple (alphabet, query, k).

## Definitions and what they formalize

| Lean | Paper |
|---|---|
| `Param` (`crpq`, `ucrpq`) | Which of the two problems: the class of queries (CRPQs or UCRPQs). |
| `NFAData`, `NFAData.toNFA`, `NFAData.language` | The regular languages that label atoms. These are given by NFAs, as the paper assumes ("General assumptions", end of Section 2: "we often assume that the regular languages are described via non-deterministic finite automata (NFA)"). Semantics uses Mathlib's `NFA.accepts`. |
| `NFAData.OverAlphabet`, `CRPQ.OverAlphabet` | "over A": every language is a language over A. |
| `Atom` | An atom `x —L→ y`. |
| `CRPQ` | Section 2: a CRPQ is a tuple `z̄ = (z₁,…,zₙ)` of output variables (repetitions allowed, footnote 4) together with a conjunction of `m ≥ 0` atoms. |
| `CRPQ.vars`, `CRPQ.numVars` | `vars(γ) = {z₁,…,zₙ} ∪ {x₁,y₁,…,xₘ,yₘ}` and `‖γ‖_var`, the number of variables. |
| `UCRPQ`, `UCRPQ.WellFormed` | Section 2: a UCRPQ is a finite set of CRPQs (its disjuncts) whose output tuples all have the same arity. |
| `HasPath` | A directed path labelled by a word (the empty path is labelled ε). |
| `IsGraphDB` | Section 2: a graph database is an edge-labelled directed graph `⟨V, E⟩` with `E ⊆ V × A × V`. |
| `CRPQ.Satisfies` | Section 2: `ū` satisfies γ on G if there is `f : vars(γ) → V(G)` with `f(zᵢ) = uᵢ` and, for every atom `xⱼ —Lⱼ→ yⱼ`, a path from `f(xⱼ)` to `f(yⱼ)` labelled by a word of `Lⱼ`. |
| `UCRPQ.Satisfies` | The evaluation of a union is the union of the evaluations of its disjuncts. |
| `UCRPQ.Equiv` | Section 2: containment both ways, `Γ ≡ Γ'`, for queries of the same arity. |
| `Instance` | The input (A, γ, k). |
| `size` | Size of a reasonable encoding of the input (the paper's `‖Γ‖`, plus the alphabet and k). |
| `IsYes` | The Question of each of the two problems. |

## Modeling choices

1. **Alphabet.** The finite alphabet A is `{0, …, n-1}` and letters are natural numbers.
   `n = alphabetSize` is part of the instance. Any finite alphabet is such a set up to
   renaming, and both the problem and equivalence are invariant under renaming letters.
2. **Regular languages as NFAs.** Each atom carries an NFA. It is given by a list of
   transitions `(p, a, q)`, a list of initial states and a list of final states, and
   states are natural numbers. The NFA's state set is the finite set of states that occur
   in these lists, so it is not stored separately. The NFA has no ε-transitions and may
   have several initial states; ε belongs to its language iff an initial state is final.
   The paper's general assumptions describe languages by NFAs, and its regular
   expressions are used only in examples.
3. **Variables** are natural numbers. Only variables that occur in the output tuple or in an
   atom are variables of the query (`vars(γ)` as in the paper), so `‖γ‖_var` is the
   cardinality of that set.
4. **UCRPQs** are represented by an explicit arity and a list of disjuncts. The list stands
   for the paper's finite set: duplicates do not change the semantics or the
   maximum number of variables. Following "a finite set of CRPQs", the empty union is
   allowed. This matters for the target query Δ, where the condition "every CRPQ has at
   most k variables" then holds vacuously. The explicit arity gives the empty union an
   arity and makes "Γ ≡ Δ" require equal arities, as the paper's definition of
   containment does.
5. **One `Instance` type for both problems.** The query in an instance is always a UCRPQ.
   For `Param.crpq`, the input must be a CRPQ, so `IsYes .crpq` requires the UCRPQ to have
   exactly one disjunct, and that disjunct is the input CRPQ γ. An instance with any other
   number of disjuncts is a no-instance for the CRPQ problem.
6. **Restrictions on the input are placed in `IsYes`**, so instances are pure data. The
   following inputs are no-instances:
   - an input query using a letter `≥ alphabetSize`, which is not "over A";
   - an input query with a disjunct whose output tuple does not have length `arity`.
7. **Target query over A.** The target δ (resp. Δ) must also be over A, i.e. use only
   letters `< alphabetSize`, and Δ must be well formed (each output tuple has length
   `Δ.arity`). For the CRPQ problem, δ is an arbitrary CRPQ, and its arity is the length
   of its output tuple (`CRPQ.toUCRPQ`). "At most k variables" is `δ.numVars ≤ k`. For
   UCRPQs it is `∀ δ ∈ Δ, δ.numVars ≤ k`, which is `‖Δ‖_var ≤ k`.
8. **Graph databases** have vertex set `Fin m` for some `m ∈ ℕ`, so they are finite, and
   `m = 0` is allowed. The edge relation is an arbitrary relation
   `Fin m → ℕ → Fin m → Prop` whose labels are letters of A. The paper does not say
   explicitly whether databases are finite. It also does not exclude the empty database.
   We take finite databases, which is the standard setting for graph databases, and keep
   the empty one. The mapping in `CRPQ.Satisfies` is defined on `vars(γ)` only, as in the
   paper, so a query without variables is satisfied by the empty tuple on every database,
   including the empty one.
9. **Tuples** of nodes are lists; a UCRPQ of arity `r` is only compared on lists of
   length `r` in `UCRPQ.Equiv`.
10. **Size.**
    - Every number is counted by the length of its binary representation
      (`bitLen x = Nat.size x + 1`, so 0 also costs one bit). This covers variables,
      states, letters, the arity, and the bound `k`. Footnote 1 of the paper says that
      giving k in unary or in binary does not change the input size, and we use binary.
    - The alphabet is a finite set of letters that is listed in the input, so it counts
      for its number of letters `alphabetSize`.
    - An NFA counts for the sum of the sizes of its transitions and of its lists of
      initial and final states, plus one.
    - A CRPQ counts for its output tuple and its atoms, and a UCRPQ for its arity and its
      disjuncts. Each such object adds one for its delimiter.
