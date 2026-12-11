# Notes on `Problem.lean`

Paper: *Resilience for Regular Path Queries: Towards a Complexity Classification*
(Amarilli, Gatterbauer, Makhija, Monet, Muñoz). The result is Proposition 4.11 ("Let L be a
reduced language. If there is a gadget Γ for L, then RES_set(L) is NP-hard"). In the full
version it is stated for an "infix-free" language, which is the same notion.

## Definitions and what they formalize

| Lean | Paper |
|---|---|
| `IsStrictInfix` | Section 2: α is a strict infix of β if β = δαγ with δγ ≠ ε. |
| `IsReduced` | Section 2: `reduce(L) = IF(L) = {α ∈ L | no strict infix of α is in L}`; L is reduced (infix-free) if `L = reduce(L)`. |
| `IsWalk`, `walkLabel` | Section 2: a walk is a possibly empty sequence of consecutive edges `v₁ -a₁-> v₂, v₂ -a₂-> v₃, …`, labelled by `a₁⋯a_k`. |
| `Satisfies L D` | Section 2: the Boolean RPQ `Q_L`; `D ⊨ Q_L` iff D has an L-walk. |
| `Hypergraph`, `Hypergraph.incident` | Section 4.3: a hypergraph `(V, E)` and `E(v) = {e ∈ E | v ∈ e}`. |
| `CondenseStep` | Section 4.3: the edge-domination and node-domination condensation rules. |
| `IsCondensationOf` | Section 4.3: "condensed hypergraph": obtained by some sequence of condensation rules, possibly empty (reflexive-transitive closure). |
| `IsOddPath` | Section 4.3: odd path from u to v: a sequence `u = w₁, …, w_{2k} = v` of pairwise distinct nodes with `E = {{wᵢ, wᵢ₊₁} | 1 ≤ i < 2k}`. |
| `matchHypergraph` | Definition 4.7: the hypergraph of matches `H_{L,D}`. Its nodes are the facts of D. Its hyperedges are the matches, i.e. the sets of edges of L-walks. |
| `PreGadget`, `PreGadget.Valid` | Definition 4.3: a pre-gadget `(D, t_in, t_out, a)` with `t_in ≠ t_out`, where no fact of D has `t_in` or `t_out` as its head. |
| `PreGadget.completion`, `fIn`, `fOut` | Definition 4.3: the completion D′ adds fresh distinct `s_in`, `s_out` and the facts `F_in = s_in -a-> t_in`, `F_out = s_out -a-> t_out`. |
| `IsGadget` | Definition 4.9: a pre-gadget such that some condensation of `H_{L,D′}` is an odd path from `F_in` to `F_out`. |
| `Param` | The fixed part of the input: a language L over a finite alphabet that is reduced and has a gadget (the hypotheses of Prop. 4.11). |
| `Instance` | The input of `RES_set(L)` (Section 2, "Problem statement"): a database D and an integer k. |
| `size` | The textbook encoding size of `(D, k)`. |
| `IsYes` | `RES_set(L)`: decide whether `RES_set(Q_L, D) ≤ k` (Definition 2.1 and the problem statement in Section 2). |

## Modeling choices

1. **Alphabet.** The paper's alphabet Σ is an unspecified finite set of letters. It is
   modeled as `Fin n`, with `n` part of `Param`. Every finite alphabet is in bijection with
   some `Fin n`. A gadget contains a label `a ∈ Σ`, so the alphabet is non-empty for every
   `Param`.
2. **Language.** Proposition 4.11 is stated for an arbitrary reduced language, not only a
   regular one. So `L` is an arbitrary `Set (List (Fin n))` with no regularity requirement,
   and no representation of L (automaton, expression) is fixed. L belongs to the fixed part
   (data complexity), so its representation does not affect the instance size.
3. **Param carries proofs.** `Param` bundles `L` with proofs that it is reduced and that a
   gadget for it exists, since the paper restricts the fixed part to such languages.
4. **Database in the instance.** A database is a finite set of facts `(tail, label, head)`.
   Domain elements are natural numbers and letters are natural numbers (`Finset (ℕ × ℕ × ℕ)`).
   The instance type does not depend on the parameter, so a label is not guaranteed to be in
   Σ. Following the instructions, the condition "every label is a letter of Σ (`< n`)" is
   part of `IsYes`: a database that uses a label outside Σ is a no-instance. The language
   used on instances is the image of L under `List.map Fin.val`.
5. **Decision version.** The paper defines `RES_set(L)` itself as the threshold problem
   "given D and k ∈ ℕ, decide whether `RES_set(Q_L, D) ≤ k`" (see also footnote 2: hardness
   statements refer to this threshold problem). `IsYes` says that some `D' ⊆ D` with
   `|D'| ≤ k` satisfies `D \ D' ⊭ Q_L`. This equals `RES_set ≤ k` under the convention that
   the minimum is `+∞` when no contingency set exists (footnote 3), in which case the
   instance is a no-instance.
6. **Size.** The size is the sum, over all facts, of the binary lengths of the tail, the label
   and the head, plus the binary length of k. The paper gives k in binary (an integer). The
   binary length of `m` is `max (Nat.size m) 1`, so `0` has length 1.
7. **Walks.** A walk is a list of facts of D in which the head of each fact is the tail of the
   next one. The empty list is a walk labelled ε, as the paper allows. So if `ε ∈ L` then
   every database satisfies `Q_L`.
8. **Pre-gadget domain.** In a pre-gadget, domain elements are natural numbers and D is a
   finite set of facts. `t_in` and `t_out` are arbitrary natural numbers. They need not
   occur in a fact of D, because the paper leaves the domain V of a database implicit.
   Under the gadget condition this makes no difference: if `t_in` occurred in no fact, `F_in`
   could never belong to a hyperedge of size 2.
9. **Completion.** For the completion, the domain is `ℕ ⊕ Bool`: original elements are
   `inl x`, and the fresh distinct elements are `s_in = inr false` and `s_out = inr true`.
   This makes freshness hold by construction. Any other choice of fresh elements gives an
   isomorphic completion.
10. **Hypergraphs.** Hypergraphs are represented with `Set`s of nodes and of hyperedges, and
    hyperedges are `Set`s of nodes. Hypergraphs that arise from a finite database are
    finite, so no finiteness condition is added. Node-domination yields
    `(V \ {v}, {e \ {v} | e ∈ E})`, and distinct hyperedges may merge in this image, exactly
    as in the paper's set notation.
11. **Node-domination requires `v ≠ v'`.** The published version omits this side condition.
    Without it, any node could be removed (`E(v) ⊆ E(v)`), which would contradict
    Claim 4.8. I follow the full version, which states `v ≠ v'` explicitly. Similarly, the
    published version's odd-path definition does not say "pairwise distinct" but the full
    version does, and I follow the full version.
12. **Odd path.** `IsOddPath H u v` requires that `u, v ∈ V` (as in the paper) and that there
    is a duplicate-free list `w₁ … w_{2k}` (even, non-zero length) of nodes of V with
    `w₁ = u`, `w_{2k} = v` and `E = {{wᵢ, wᵢ₊₁} | 1 ≤ i < 2k}`. All hyperedges then have
    size 2. As in the paper's formal "i.e." clause, V may contain further nodes that lie in
    no hyperedge. Such nodes could in any case be removed by node-domination, so this choice
    does not change which pre-gadgets are gadgets.
