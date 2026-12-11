# Notes on `Problem.lean`

The result is Lemma 6, second sentence, of Artale, Gnatenko, Ryzhikov, Zakharyaschev,
*On Deciding the Data Complexity of Answering Linear Monadic Datalog Queries with LTL
Operators* (ICDT 2025; Section 3, appendix B of the full version). For each 2-counter machine
`M` that does not halt, the problem is the answering problem for the query `(π_M, G)` in data
complexity. Both versions of the paper give the same construction (rules (17)–(25)).

## Definitions and what they formalize

| Lean | Paper |
|---|---|
| `Sign`, `Delta`, `Delta.toInt` | `{0, +}` and `{−1, 0, 1}` in the type (15) of the transition function |
| `TwoCounterMachine` | 2-counter machine: states `S = {s₀,…,sₙ}` as `Fin (n+1)` with `s₀ = 0`, and partial `Θ : S × {0,+} × {0,+} → S × {−1,0,1} × {−1,0,1}` (15), where `none` means undefined |
| `TwoCounterMachine.sgn` | `sgn(0) = 0`, `sgn(k) = +` for `k > 0` |
| `Config`, `step`, `run` | configurations and the computation (16) from `(s₀, 0, 0)` (`a₀ = b₀ = 0`) |
| `CountersNonneg` | the assumption "Θ is such that aᵢ, bᵢ ⩾ 0 for all i" |
| `Halts` | "M halts if Θ(sₘ, sgn(aₘ), sgn(bₘ)) is not defined in a computation" |
| `Counter`, `EDB`, `Fact` | the EDB schema `Σ = {T, U₁, U₂}` (binary relations) and ground atoms over it |
| `Instance` | the input of the answering problem (Section 2.1): a temporal database `D = ⟨D_l,…,D_r⟩` (Section 2), a tuple `(d)` (the query is unary) and a timestamp `ℓ` |
| `Instance.HasFact` | `R(d₁,d₂) ∈ D_ℓ` (and the `ℓ ∈ [l, r]` clause of (6)) |
| `Instance.InDomain` | `d ∈ Δ_D` |
| `Instance.InTem` | `ℓ ∈ tem(D) = [l, r]` |
| `IDB` | the IDB symbols of `π_M`: `Sᵢ` (0 ⩽ i ⩽ n), `RV`, `NE_c^ε` (c ∈ {1,2}, ε ∈ {−1,0,1}), `G` |
| `Var`, `TOp`, `Body`, `Rule` | rules (11) of datalog^{⃝♢}, with bodies given by the grammar (5); all rules of `π_M` are monadic with variables among `X, Y, Z` |
| `Body.Holds` | the semantics (6)–(9) (and their past-time mirrors), evaluated in an enrichment `E` of `D` |
| `IsModel` | "E is a model of π and D" (Section 2.1): `E` is an enrichment of `D` (its EDB atoms are exactly those of `D`, its domain is `Δ_D`), and every rule holds for all `ℓ ∈ ℤ` and all tuples of objects of `Δ_D` |
| `Entails` | `D, π, ℓ ⊨ C(d)`: `C(d) ∈ E_ℓ` for every model `E` of `π` and `D` |
| `rules17Left` | rules (17, left) `Sᵢ(X) ← ♢*RV(X)` |
| `rulesRV` | rules (17, right) and (18) |
| `rulesNE` | rules (19)–(22), for each `c ∈ {1, 2}` |
| `violationPairs`, `rules23` | rules (23), for each transition and, when `Θ(sᵢ,α,β)` is undefined, for all `ε₁, ε₂` |
| `diaIf` | `♢^α`, `α ∈ {0, +}` (`♢⁰φ = φ`, `♢⁺φ = ♢φ`) |
| `diaStarAnd` | the shortcut `♢*φ ≡ ♢φ ∨ φ` inside a rule body |
| `rules24` | rules (24), one per defined transition `Θ(sᵢ,α,β) = (sⱼ,ε₁,ε₂)` |
| `rule25` | rule (25) |
| `piM` | the program `π_M` |
| `Param` | the fixed part: a 2-counter machine `M` with `CountersNonneg M` that does not halt |
| `size` | encoding length of an instance (see below) |
| `IsYes` | `⟨d, ℓ⟩` is a certain answer to `(π_M, G)` over `D` |

## Modeling choices

1. **Machines.** States are `Fin (n+1)`, `s₀ = 0`, as in `S = {s₀,…,sₙ}`. `Θ` is a total
   function into `Option`, with `none` for "undefined". Counters are integers in `Config`;
   the paper's assumption that they stay non-negative along the computation is the
   `CountersNonneg` part of `Param`, read semantically (along the computation from
   `(s₀,0,0)`), as the paper states it. It is not read as a syntactic condition on `Θ`.
   `sgn` maps `0` to `0` and every other integer to `+`. Under `CountersNonneg` this agrees
   with the paper's `sgn` on all configurations that are reached.
2. **Non-halting.** `¬ Halts M` says that no reached configuration has an undefined
   transition. Since `M` is deterministic, this is the paper's "goes through infinitely many
   configurations".
3. **The shortcut `♢*`.** The paper says that every rule with `♢*` can be rewritten into an
   equivalent set of rules without it. Each rule whose body is `♢*φ ∧ ψ` (or `♢*φ`) is
   replaced by the two rules with bodies `φ ∧ ψ` and `♢φ ∧ ψ` (resp. `φ` and `♢φ`). These
   are rules (17, left) and (23).
4. **Rules (23) for undefined `Θ(sᵢ, α, β)`.** The rules are generated for all nine pairs
   `(ε₁, ε₂)`. The resulting set of rules is the same as the left rule for every `ε₁` plus the
   right rule for every `ε₂`; the list contains duplicates, which do not matter.
5. **Rules (24)** are generated only for defined transitions `Θ(sᵢ, α, β) = (sⱼ, ε₁, ε₂)`,
   as the paper's reference to `sⱼ` implies.
6. **Rules as data.** The program is a `List` of rules (a program is a finite set of rules).
   Variables are `X, Y, Z`. Satisfaction of a rule quantifies over all assignments
   `Var → Δ_D`. This is equivalent to the paper's quantification over the variables that
   occur in the rule, because `Δ_D ≠ ∅` whenever `d ∈ Δ_D`, which `IsYes` requires.
7. **Enrichments/models.** A model is given by its IDB part `I : IDB → ℤ → ℕ → Prop` (its EDB
   part is forced to be `D`, with empty slices outside `tem(D)`). Its IDB atoms are required to
   use only objects of `Δ_D` (`Δ_E = Δ_D`). `IsYes` quantifies over all such `I`, which
   matches the paper's certain-answer semantics.
8. **Temporal databases.** An instance stores `l` (`start`, an integer) and the list of slices
   `D_l,…,D_r`. Each slice is a list of ground atoms over `{T, U₁, U₂}`, read as a set.
   Objects are natural numbers. The paper defines a temporal database with `l < r`, so a
   list with fewer than two slices is not a temporal database. The paper requires the
   queried object to be in `Δ_D` and the queried timestamp to be in `tem(D)`. These three
   input conditions are put into `IsYes`, not into `Instance`, so an input that violates
   them is a no-instance.
9. **Size.** The size is the encoding length. Each slice costs one symbol plus, for each of
   its atoms, one symbol for the relation and the binary lengths of its two objects. The
   integers `l` and `ℓ` and the object `d` are counted in binary (a sign bit plus the binary
   length of the absolute value; `0` has length 1). Because every slice of `tem(D)` is listed
   explicitly, the size is at least `|tem(D)|` and at least the number of atoms. So it is
   polynomially related to the paper's `|D| = max(|tem(D)|, maxᵢ |Dᵢ|)` together with the
   number of objects.
10. **Decision problem.** The answering problem is already a decision problem ("checking, given
    `d ∈ Δ_D` and `ℓ ∈ tem(D)`, if `⟨d, ℓ⟩` is a certain answer"). No decision version had to be
    chosen.
