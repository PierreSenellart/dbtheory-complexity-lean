# Notes on Problem.lean

Paper: N. Francis, *View-Based Query Determinacy for Walk-Based Semantics*, ICDT 2026.
Result: Theorem 1. The problem is "Query determinacy under semantics X" from Section 3,
for X ∈ {walk, trail, short}, where the query and view automata are deterministic.

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Semantics`, `Param` | The three walk-based semantics of Section 2.3 (all-walks, trail, shortest walk). The semantics is the fixed part. |
| `Automaton` | Definition 7: automaton `(Σ, S, Δ, I, F)`. Σ is shared by the whole instance and stored in `Instance.numSymbols`. |
| `Automaton.WellFormed` | Definition 7: `Δ ⊆ S × Σ × S`, `I ⊆ S`, `F ⊆ S`. |
| `Automaton.Deterministic` | Definition 7: `|I| ≤ 1` and `|Δ(q,a)| ≤ 1` for all `q, a`. |
| `Automaton.step`, `reach`, `Accepts` | Definition 7: `Δ(K,a)`, `Δ(I,w)`, and `w ∈ L(A)` iff `Δ(I,w) ∩ F ≠ ∅`. |
| `Instance` | The input of "Query determinacy under semantics X": a view `V = (V₁,…,Vₙ)` (Definition 10) and a query `Q`, both given as automata (Section 2.2), plus their common alphabet Σ. |
| `size` | The usual encoding size of the instance (see below). |
| `Database`, `Database.WellFormed` | Definition 4: database `(Σ, Node, Edge, Src, Tgt, Lbl)`. |
| `Walk` | Definition 5 (walk), together with the data along it (the paragraph before Definition 6, and Definition 6). |
| `Walk.IsIn`, `StepsIn` | Definition 5: `π` is a walk in `D`. Its recorded data must agree with `D`. |
| `Walk.src`, `tgt`, `len`, `HasLabel` | Definition 5: `Src(π)`, `Tgt(π)`, `Len(π)`, and `w ∈ Lbl(π)`. |
| `Walk.IsTrail` | Definition 5: a trail has no repeated edge. |
| `Walk.Matches`, `matchSet` | Definition 8: `Lbl(π) ∩ L(Q) ≠ ∅`, and `Match(Q, D)`. |
| `answers` | Section 2.3: `Q_walk(D)`, `Q_trail(D)`, `Q_short(D)`. |
| `Determines` | Definitions 11 and 13: `V ↠_X Q`. |
| `IsYes` | The yes-instances of "Query determinacy under semantics X", restricted to deterministic automata as in Theorem 1. |

## Modeling choices

1. **Input restrictions are part of `IsYes`.** An instance is a yes-instance only if it is
   well formed (`Instance.WellFormed`) and all of its automata, both view and query, are
   deterministic (`Instance.Deterministic`). Inputs that break either condition are
   no-instances. Theorem 1 asks for determinism of "the automata that define the queries
   and views", so this applies to every automaton.
2. **Encoding of Σ and S.** The alphabet is `{0,…,numSymbols-1}`. The state set of an
   automaton is `{0,…,numStates-1}`. Transitions, initial states and final states are
   finite sets of natural numbers. Well-formedness requires every state and symbol they
   mention to be in range.
3. **Size.** The size is `|Σ|` plus, for each automaton, `|S|` plus the binary length
   (`max 1 (Nat.size n)`) of every state or symbol that occurs in Δ, I and F, plus a
   constant 1 per automaton and per instance. Σ and S are finite sets that are listed
   explicitly, so their cardinalities count in unary, as in the usual size `|S| + |Δ|` of
   an automaton. Identifiers are numbers, so they count in binary.
4. **Empty word.** The paper's "Warning" (Section 2.2) assumes languages do not contain ε
   and says this is without loss of generality. Appendix A treats the general case
   directly with Definition 13. `Problem.lean` does not exclude ε. Walks of length 0 are
   allowed (Definition 5 allows `k ≥ 0`), and `Lbl` of such a walk is `{ε}`. So for
   automata that accept ε, the definitions follow Definitions 5, 8 and 13 literally.
5. **Identifiers.** Vertex and edge identifiers are natural numbers. Definition 13 compares
   view images of two databases as sets of walks, so both databases need a common space
   of identifiers. Databases are finite, so any pair of databases can be renamed injectively
   into ℕ. `Database` stores `Src`, `Tgt` and `Lbl` as total functions on ℕ, but only their
   values on `edges` matter, and `Database.WellFormed` only constrains those values.
6. **Answers carry their data.** The paper says a returned walk comes "together with all
   the data that occurs in the vertices and edges along the walk, namely their identifiers
   and labels", and it compares view images through `Data(·)` (Definitions 6 and 14). So
   a returned walk is modeled as the identifier sequence plus the label set of each edge.
   Two walks are equal as answers iff they have the same identifiers and the same edge
   labels. Vertices carry no data besides their identifier (Definition 4). An edge's source
   and target are fixed by its position in the walk.
7. **Database labels.** Database labels are subsets of the instance alphabet Σ, the Σ that
   the automata use (Definition 4 and Definition 7 share Σ).
8. **Shortest walk semantics.** `π ∈ Q_short(D)` iff `π ∈ Match(Q,D)` and
   `Len(π) ≤ Len(π')` for every `π' ∈ Match(Q,D)` with the same endpoints. This is the same
   as `Len(π) = λ_{Src(π),Tgt(π)}`, because the minimum exists and is at most `Len(π)`.
9. **View.** A view is a list of automata `(V₁,…,Vₙ)`, following the problem statement.
   The view image is a tuple (Definition 11), so equality of view images means equality
   for each `Vᵢ`. The paper does not require `n ≥ 1`, so the empty view is allowed.
10. **Language.** `L(A)` uses the literal definition `Δ(I,w) ∩ F ≠ ∅`. Here `Δ(I,w)` is
    computed by folding `Δ(K,a)` over `w`.
