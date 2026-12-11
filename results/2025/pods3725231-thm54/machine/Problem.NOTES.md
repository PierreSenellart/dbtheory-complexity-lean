# Notes on `Problem.lean`

The problem is Theorem 5.4 of García & Riveros, "Complex Event Recognition under
Time Constraints" (PODS 2025):

> Input: a timed CEA `T`. Question: does `T` have synchronous resets?

All references are to the full version (`paper/full-version.txt`).

## Correspondence with the paper's definitions

| Lean | Paper |
|---|---|
| `Cmp`, `Cmp.holds` | the comparison symbols `=, <, ≤, ≥, >` of clock conditions (Sec. 4), also used for the predicates `A ∼ a` (Sec. 2) |
| `Event`, `Event.Valid` | events (Sec. 2, "Events and streams"): a type `type(e) ∈ T` and a partial map `e : A → D` with finite `att(e)` |
| `Pred`, `Pred.Sat` | predicates (Sec. 2, "Predicates of events"): the closure `P` of the basic predicates `P_basic` under intersection and complement `E \ P`; `top` is `E` (`true`); `e ⊨ P` iff `e ∈ P` |
| `Pred.WellFormed` | encoding side condition (nonzero denominators) |
| `ClockCond`, `ClockCond.clocks`, `ClockCond.eval`, `ClockCond.Sat` | clock conditions `γ` over `Z` and `ν ⊨ γ` (Sec. 4): all clocks of `γ` must be in `dom(ν)`, and `γ` must evaluate to true |
| `Valuation`, `.empty`, `.add`, `.reset` | clock valuations (partial maps), the trivial valuation, `ν + t`, and `reset_Z(ν)` (Sec. 4) |
| `Transition` | a tuple `(p, P, γ, L, Z, q) ∈ Q × P × C_Z × 2^X × 2^Z × Q` |
| `Instance` | a timed CEA `T = (Q, P, X, Z, Δ, q₀, F)` (Sec. 4) |
| `Instance.WellFormed` | the typing conditions implicit in the tuple: `q₀ ∈ Q`, `F ⊆ Q`, `Δ ⊆ Q × P × C_Z × 2^X × 2^Z × Q` |
| `TimedStream`, `TimedStream.Valid` | timed streams `(e₁,t₁)…(eₙ,tₙ)` with `tᵢ ∈ Q≥0` strictly increasing (Sec. 3) |
| `TimedStream.δt` | `δtₖ = tₖ − tₖ₋₁`, with `δt₁ = t₁` (Sec. 4) |
| `IsRun` | a run of `T` over `S̄` from position `i` to `j`, with conditions (1)–(4) of Sec. 4; runs need not be accepting |
| `HasSynchronousResets` | "Synchronous resets timed CEA" (Sec. 5): for every `S̄` and every two runs from `i` to `j` with the same `Lᵢ,…,Lⱼ`, `Zₖ = Z'ₖ` for every `k ∈ [i..j]` |
| `IsYes` | `T` is a well-formed timed CEA and has synchronous resets |
| `size` | `\|T\| = \|Q\| + Σ_{(p,P,γ,L,Z,q)∈Δ} \|γ\| + \|P\| + \|L\| + \|Z\|` (Sec. 4), with numbers counted in binary |

## Modeling choices

1. **The predicate set `P`.** The paper leaves the event universe (event types
   `T`, attributes `A`, data values `D`) and the basic predicates `P_basic`
   abstract; it only says that `P` is the closure of `P_basic` under
   intersection and complement, and its examples write basic predicates as
   `A ∼ a`. A finite instance needs a concrete choice, so we take:
   - event types and attribute names are natural numbers, and data values
     are rationals (`D = ℚ`);
   - the basic predicates are `P_R` (all events of type `R`; used in the
     paper's compilation of CEL into timed CEA, proof of Prop. 4.3) and
     `A ∼ a` for `∼ ∈ {=, <, ≤, ≥, >}`, `a ∈ ℚ`. Following the paper's
     definition `{e | e(A) ∼ a}`, `A ∼ a` is false for an event whose
     `att(e)` does not contain `A`;
   - `E` (written `true`) is a constructor of its own.

   The predicates of a transition are syntax trees over these constructors,
   and the semantics `e ⊨ P` is set membership as in the paper.
2. **States, variables, clocks** are natural numbers:
   `Q = {0,…,numStates−1}`, `X = {0,…,numVars−1}`, `Z = {0,…,numClocks−1}`.
   `Δ` is given as a list, read as a set, so duplicate entries do not change
   the semantics. `L` and `Z` in a transition are `Finset ℕ`, so the
   equalities `Lₖ = L'ₖ` and `Zₖ = Z'ₖ` are equalities of sets.
3. **Input conditions go in `IsYes`.** Data that do not describe a timed CEA
   (a state `≥ numStates`, an initial or final state outside `Q`, a
   variable outside `X`, a clock outside `Z` in a reset or a guard, or a zero
   denominator in a constant) are no-instances, via `Instance.WellFormed`.
   The CEL convention `T ⊆ X` (event types are variables) is not used by timed
   CEA and is not imposed.
4. **Rational constants** `c ∈ Q≥0` in clock conditions are given as a pair
   `(num, den)` of naturals, meaning `num/den`. Data values `a ∈ ℚ` are given as
   `(num : ℤ, den : ℕ)`. The fractions need not be reduced.
5. **Clock values.** The paper's valuations take values in `ℝ≥0`. Since
   timestamps are in `Q≥0`, every clock value that occurs in a run is a
   non-negative rational (a sum of rational time differences), so valuations
   take values in `ℚ`. This does not change the semantics.
6. **Satisfaction of clock conditions.** We follow the paper literally:
   `ν ⊨ γ` requires *every* clock occurring in `γ` to be in `dom(ν)`, including
   clocks that occur only in one disjunct.
7. **Streams** are a length `n` with functions `e, t : ℕ → …`; only positions
   `1..n` matter (1-based, as in the paper). Each event must have finitely many
   attributes, timestamps must be non-negative and strictly increasing. Runs
   from `i` to `j` require `1 ≤ i ≤ j ≤ n`. The run is the sequences of states
   `p`, valuations `ν`, and transitions `τ`, indexed by position.
8. **Size.** We use the paper's `|T|` (`|Q|` plus, for each transition,
   `|γ| + |P| + |L| + |Z|`; `|γ|` is the number of operations of `γ`, and `|P|`
   counts basic predicates and complements). We add the binary lengths of all
   numbers (states, variables, clocks, event types, attribute names, and the
   numerators and denominators of constants, with a sign bit for integers),
   plus `|X|`, `|Z|`, the initial state and the final states. Every atomic
   node counts at least 1. `natSize n = max(bit-length(n), 1)`.
9. Theorem 5.4 is about deciding a property, not about computing a value, so
   the problem needs no reformulation as a decision problem.
