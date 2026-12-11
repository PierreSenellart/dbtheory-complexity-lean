# Notes on `Problem.lean`

Formalized result: Proposition 5.7 of the conference paper (Proposition 5.8 of the full version,
where `reduce(L)` is written `IF(L)`), hardness part: for a language `L` with a neutral letter
such that `reduce(L)` is not local, the problem `RES_set(L)` (one problem per such `L`, data
complexity).

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `IsStrictInfix τ β` | Section 2, "Formal languages": `τ` is an infix of `β = δτγ`, strict if `δγ ≠ ε`. |
| `reduce L` | Section 2, "Regular Path Queries": `reduce(L) := {α ∈ L | no strict infix of α is in L}` (`IF(L)` in the full version). |
| `IsNeutral L e` | Section 5.2: `e` is neutral for `L` if for all `α, β ∈ Σ*`, `αβ ∈ L ⟺ αeβ ∈ L`. |
| `dfaRun`, `IsLocal` | Definition 3.1 (conference): a DFA is local if for each letter `a` all `a`-transitions have the same target; `L` is local if some local DFA recognizes it. DFA as in Section 2: an NFA (finite state set `S`, initial states `I`, final states `F`, transitions `Δ`, no ε-transitions) with exactly one initial state and at most one transition `(s, a, s')` per `s` and `a`. |
| `Param` | The fixed part: an alphabet `Σ`, a language `L ⊆ Σ*` with a neutral letter (`hasNeutral`) and with `reduce(L)` not local (`notLocal`). |
| `Database`, `HasWalkFrom`, `HasWalk` | Section 2, "Databases": a graph database `D ⊆ V × Σ × V`, facts `v -a-> v'`; a walk is a possibly empty sequence of consecutive edges, labeled by the word of its edge labels (an `α`-walk). |
| `Satisfies L D` | The Boolean query `Q_L`: `Q_L(D) = 1` iff `D` contains an `L`-walk (walk semantics). |
| `Instance` | The input of `RES_set(L)` (Section 2, "Problem statement"): a database `D` and `k ∈ ℕ`. |
| `size` | Standard encoding size of `(D, k)`. |
| `IsYes P I` | `RES_set(Q_L, D) ≤ k` (Definition 2.1), i.e. there is a contingency set `D' ⊆ D` with `|D'| ≤ k` and `D \ D' ⊭ Q_L`. |

## Modeling choices

1. **Which problem.** The hardness claim concerns `RES_set(L)` (set semantics), so only that problem
   is defined. It is the decision problem the paper itself defines ("given `D` and `k ∈ ℕ`, decide if
   `RES_set(Q_L, D) ≤ k`"), so no choice of decision version was needed.
2. **Alphabet.** The paper's alphabet `Σ` is an unspecified finite set of letters. Here it is
   `Fin n` for a natural number `n` that is part of `Param`. Any finite alphabet is this up to renaming.
   `Param` has to live in `Type`, so it cannot hold an arbitrary type for the alphabet.
3. **The language is arbitrary.** The proposition says "a language with a neutral letter", and the
   full version notes that the four-legged hardness theorem applies to arbitrary languages. So `L` is an
   arbitrary `Set (List (Fin n))` and is not required to be regular.
4. **Locality.** Uses the conference paper's Definition 3.1 (recognized by a local DFA). The DFA
   has `m` states `Fin m` (finite), one initial state `init`, final states `final`, and a partial
   transition function `δ : Fin m → Fin n → Option (Fin m)`. A partial function expresses "at most one
   transition per state and letter". Locality says any two `a`-transitions have the same target. Acceptance
   means the unique run on the word exists and ends in a final state. (The full version's Definition 3.1,
   via sets `P, S ⊆ Σ` and `N ⊆ Σ²`, is stated there to be equivalent, Proposition 3.3.)
5. **Nodes and labels in instances.** `Instance` cannot depend on `Param`, so a fact is a triple
   `(v, a, v') : ℕ × ℕ × ℕ`. Nodes are named by natural numbers (the domain `V` is whatever is used).
   The label `a` is the index of a letter of `Fin n`. A database is a `Finset`, so it is a set of facts as in
   the paper.
6. **Labels outside the alphabet.** The paper's databases are over `Σ`. An input with a fact whose
   label is `≥ n` violates this, and per the instructions such an input is a **no-instance**. This is
   the first conjunct of `IsYes`.
7. **Empty walk.** The paper says the empty walk exists in every database, including `∅`, so
   `Q_L(D) = 1` whenever `ε ∈ L`. `HasWalk D []` is accordingly always true: any node name works as a
   start of the empty walk.
8. **Infinite resilience.** If every subset of `D` satisfies `Q_L`, the resilience is `+∞`
   (footnote to Definition 2.1). Then no `D'` qualifies and the instance is a no-instance, matching
   `+∞ ≤ k` being false.
9. **Size.** `size` is the sum over facts of `1 + |v| + |a| + |v'|` plus `|k|`, where `|x|` is
   the length of the binary representation of `x` (`bitLength`, with `0` having length 1). `k` is
   counted in binary.
