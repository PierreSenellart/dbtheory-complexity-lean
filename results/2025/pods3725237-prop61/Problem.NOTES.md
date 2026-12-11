# Notes on `Problem.lean`

Source: Figueira, Morvan, Romero, *Minimizing Conjunctive Regular Path Queries*.
The result is Proposition 6.1 (Section 6.1; Appendix E.1 in the full version). It concerns the
containment problem for Boolean CRPQs (Section 2, "Conjunctive regular path queries"), over a fixed
alphabet, restricted to instances
`γ₁() = x –K→ y ⫅? ⋀_{j∈⟦1,p⟧} x –L_j→ y = γ₂()` that satisfy conditions (1) and (2).

## Declarations and the paper definitions they formalize

| Lean | Paper |
|---|---|
| `Param` (= `ℕ`), `Alphabet k` (= `Fin k`) | The fixed finite alphabet 𝔸 ("There is a fixed alphabet …"). It is given by its number of letters `k`, and the letters are `0, …, k-1`. |
| `NFAData`, `NFAData.toNFA`, `NFAData.lang` | Regular languages labelling atoms, described by NFAs (Section 2, "General assumptions": "we often assume that the regular languages are described via non-deterministic finite automata"). The language is Mathlib's `NFA.accepts`. |
| `Instance` | The measured input: the NFA for `K` and the list of NFAs for `L_1, …, L_p`. The number `p` is the length of the list. |
| `size`, `NFAData.size`, `bitLength` | The size of a reasonable encoding (`∥Γ∥` in Section 2). Each number (state count, state, letter) counts as the length of its binary representation, with at least one bit. Each NFA counts one unit plus the encodings of its state count, transitions, initial states and final states. |
| `GraphDB`, `GraphDB.PathLabel` | Graph databases `G = ⟨V(G), E(G)⟩` with `E(G) ⊆ V(G) × 𝔸 × V(G)`, and paths labelled by words (the empty path is labelled `ε`) (Section 2). |
| `Atom`, `BoolCRPQ`, `BoolCRPQ.Satisfies` | Boolean CRPQs (no output variables), with the semantics through a mapping `f : vars(γ) → V(G)` (Section 2). |
| `BoolCRPQ.Contained` | Containment `γ ⫅ γ'` (Section 2). |
| `Instance.gamma1`, `Instance.gamma2`, `varX`, `varY` | `γ₁() = x –K→ y` and `γ₂() = ⋀_{j∈⟦1,p⟧} x –L_j→ y` of Proposition 6.1. |
| `NonemptyNoEps` | Condition (1): the language is not empty and does not contain `ε`. |
| `factorClosure`, `interLangs` | `𝔸* L 𝔸*` and `⋂_j L_j`, used in condition (2). |
| `Instance.Valid` | Well-formedness of the NFAs, together with conditions (1) and (2) of Proposition 6.1. |
| `IsYes` | Yes-instances: the instance satisfies the restrictions and `γ₁ ⫅ γ₂`. |

## Modeling choices

1. **Restrictions are part of `IsYes`.** `Instance` carries only data. The paper restricts
   instances to those that satisfy (1) and (2), and also needs the NFAs to be NFAs over 𝔸. All of
   these conditions are part of `IsYes` (through `Instance.Valid`), so an input that violates any
   of them is a no-instance.
2. **How languages are represented.** Languages are given by NFAs, as in the paper's general
   assumption. An NFA is a state count `numStates`, a list of transitions `(p, a, q)`, a list of
   initial states and a list of final states, all given as natural numbers. An NFA is well formed
   over the alphabet with `k` letters (`NFAData.WellFormed`) if all its states are `< numStates`
   and all its letters are `< k`. Inputs with ill-formed NFAs are no-instances. Repeated entries
   are allowed in the lists, and each one counts towards the size.
3. **The alphabet.** The alphabet is given by its size `k` and taken to be `Fin k`. This identifies
   alphabets up to renaming letters, which does not affect the problem. The paper does not
   explicitly require 𝔸 to be nonempty, so `k = 0` is allowed. In that case no instance satisfies
   condition (1), so all instances are no-instances.
4. **The value of `p`.** The paper writes `j ∈ ⟦1,p⟧` and does not state `p ≥ 1`, so an empty list
   is allowed. When `p = 0`:
   - condition (2) holds vacuously;
   - `⋂_j L_j` is taken to be `𝔸*` (`interLangs`);
   - `γ₂` is the CRPQ over the two variables `x`, `y` with no atoms.
5. **Graph databases are finite.** A graph database has node set `Fin n` and a finite edge set.
   Containment quantifies over all such databases. The paper speaks of "every graph database"
   without saying whether databases are finite; finite databases are the standard reading.
6. **The variables of the queries.** Both `γ₁` and `γ₂` have exactly the two variables `x` and `y`
   (`Fin 2`), as in the form displayed in Proposition 6.1. Both are existentially quantified,
   since the queries are Boolean.
7. **Condition (2).** `𝔸* L 𝔸*` is written explicitly as the set of words `u ++ x ++ v` with
   `x ∈ L`. Condition (2) is the negation of "there is an `i ∈ ⟦1,p⟧` with
   `𝔸* L_i 𝔸* = 𝔸* (⋂_j L_j) 𝔸*`", where the `L_i` range over the list of the instance.
8. **The size measure.** Numbers are counted in binary (`max 1 (Nat.size n)` bits). The size of
   the instance is one, plus the size of the NFA for `K`, plus the sum of the sizes of the NFAs
   for the `L_j`. The alphabet is fixed, so it is not counted.
