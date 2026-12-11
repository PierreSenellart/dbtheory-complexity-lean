# Notes on `Problem.lean`

Paper: Guagliardo, Libkin, Marsault, Martens, Murlak, Peterfreund, Sirangelo,
*Queries with External Predicates*, ICDT 2025. The formalized problem is the one
in Proposition 18, item 3, for effective safety: given an RA expression (with its
access schema `E` and database schema `S`), decide whether it is effectively safe.

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `AccessPattern` | access pattern `I⇝O` (Def. 1) |
| `ExtPred`, `Instance.accSchema` | access schema `E` (Def. 2): for each external predicate `L ∈ E` its arity `ar(L)` and the set `E(L)` |
| `ExtPred.allPatterns` | `E(L)` together with the trivial pattern `[ar(L)]⇝∅`, which Remark 3 says is implicitly always there |
| `AccessSchemaWF` | access patterns in `E(L)` are `ar(L)`-ary, i.e. `I, O ⊆ [ar(L)]` (Defs. 1, 2) |
| `Instance.dbSchema` | database schema `S ⊆ D` together with the arities `ar(R)` |
| `Expr` | grammar of `E`-expressions of RA over `S` (Section 3) |
| `Expr.arity`, `Expr.WellFormed` | `ar(E)` "defined as usual"; operands of `∪`, `−` must have equal arity; `R ∈ S`, `L ∈ E` |
| `Expr.sem` | semantics `⟦E⟧(λ, D)` (Section 3; "as usual" for the RA operators) |
| `restrict`, `Access` | restriction of tuples and `Access^{I⇝O}_R` (Def. 1, Section 2) |
| `Supports` | "R supports `I⇝O`" (Def. 1) |
| `IsInterp` | `E`-interpretation (Def. 5) together with Remark 3 |
| `IsDB`, `dbRel` | database over `S` (Section 2.1) |
| `step`, `Reaches`, `HaltsWith` | deterministic Turing machine with oracles and `M^{Ω₁,…,Ωₖ}(w)` (Def. 8) |
| `oracle` | the oracles `L^{I⇝O}` of an `E`-algorithm, interpreted as `Access^{I⇝O}_{λ(L)}` (Def. 9) |
| `EffectivelySafe` | effective safety (Def. 12 with `I = ∅`), via uniform computability (Def. 9) and overapproximations (Section 2.3) |
| `IsYes` | yes-instances of the problem |
| `size` | standard size of the input |

## Modeling choices

1. **Values.** The countably infinite set `V` of values is `ℕ`. A `k`-ary
   tuple is a `List ℕ` of length `k`. Positions are numbered from 1, as in the
   paper.
2. **Predicate names.** Database predicates are `R₀, R₁, …` and external
   predicates are `L₀, L₁, …`. They are told apart by separate constructors
   (`Expr.rel`, `Expr.ext`), so `D` and `E` are disjoint. The database schema is
   the list of arities of `R₀, …, R_{n−1}`. The access schema is the list of
   declarations of `L₀, …, L_{m−1}`. Because a predicate is named by its index,
   the arity function `ar` that the paper fixes globally is given here as part
   of the instance. The set `E(L)` is given as a list. Repeated entries make no
   difference.
3. **Input restrictions go into `IsYes`.** The paper only considers well-formed
   inputs. An instance whose access patterns are not `ar(L)`-ary
   (`AccessSchemaWF`) is a no-instance. So is an instance whose expression is
   not well formed (`Expr.WellFormed`): a predicate outside the schemas, `∪`/`−`
   with operands of different arities, or a selection/projection index that is
   not a position of the argument.
4. **RA semantics ("as usual").**
   - `σ_{i=j}(E)` keeps the tuples whose entries at positions `i` and `j` are
     equal.
   - `π_s(E)` maps a tuple `u` to `(u_{s₁}, …, u_{s_m})`. Repetitions in `s`
     are allowed, and `s` may be empty, which gives arity 0.
   - `E₁ × E₂` concatenates tuples.
   - A constant `α` denotes `{α}`.

   The paper mentions `∩` alongside `∪` and `−` in the arity constraint, but the
   grammar does not contain it. We follow the grammar.
5. **Partial tuples.** An `I`-tuple for `I ⊆ [k]` is the list of its values in
   increasing order of positions (`restrict`).
6. **Supporting an access pattern.** For a relation `R`, "`Access^{I⇝O}_R` is
   finite and computable" means the following: there is a Mathlib-`Computable`
   function `g : List ℕ → List (List ℕ)` such that `g α` lists exactly the
   elements of `Access^{I⇝O}_R(α)` for every `I`-tuple `α`. The required
   finiteness follows from this. An `E`-interpretation must have
   `λ(L) ⊆ V^{ar(L)}` and must support every pattern in `E(L)` and also
   `[ar(L)]⇝∅` (Remark 3). The values of `λ` on names outside `E` are left
   unconstrained. They never affect the semantics of a well-formed expression.
7. **Oracle Turing machines.** A deterministic Turing machine with oracles
   (Def. 8) is modelled as an *interactive partial recursive procedure*: a code
   `c : Nat.Partrec.Code`.
   - On input word `x` and the transcript `t` of the oracle calls made so far,
     `c` either asks oracle `j` the query word `u` or halts with output word
     `y`.
   - The oracle's answer `Ω j u` is appended to the transcript, and the
     procedure is run again.
   - Words are natural numbers.

   This is the standard equivalent presentation of oracle machines. One code
   `c` is used for all interpretations, which expresses uniformity (Def. 9).
8. **Oracle names and the encoding.**
   - The oracle name `j = ⟨l, m⟩` (Cantor pairing `Nat.pair`) denotes
     `L_l^{I⇝O}`, where `I⇝O` is the `m`-th entry of `allPatterns L_l`. This
     includes the implicit trivial pattern, so there is one oracle for each
     `L ∈ E` and each `I⇝O ∈ E(L)` (Def. 9).
   - A query word `u` is decoded as a list of values (`Denumerable.ofNat`).
   - The answer is the Mathlib `Encodable` encoding of the finite set
     `Access^{I⇝O}_{λ(L)}(α)`.
   - A word that names no oracle, or a query that is not an `I`-tuple, gets the
     fixed answer `0`. Such calls give no information.

   The paper only assumes "some fixed encoding of tuples and relations as
   words". We use Mathlib's `Encodable` encodings: a database is a
   `List (Finset (List ℕ))`, and a set of tuples is a `Finset (List ℕ)`.
9. **Effective safety.** Def. 12 with `I = ∅` asks for a uniformly computable
   overapproximation of `q^{∅⇝F}` where `F = pos(E)`. Since
   `q^{∅⇝F}(λ, D, ()) = q(λ, D)`, we require the following. There is a code `c`
   such that for every `E`-interpretation `λ` and every database `D` over `S`,
   the procedure on input `encode D` halts with an output `y` that decodes to a
   finite set `s` of tuples with `⟦e⟧(λ, D) ⊆ s`. The overapproximation `f` of
   the paper is the function `(λ, D) ↦ s`. It is a well-defined function because
   the procedure is deterministic. The trivial input `()` (the ∅-tuple) is left
   out of the machine input.
10. **Size.**
    - Each natural number counts its binary length `max 1 (Nat.size n)`.
    - An expression counts 1 per operator or atom symbol, plus the binary
      lengths of its predicate indices, constants, selection indices and
      projection lists.
    - The database schema counts the binary lengths of its arities.
    - Each external predicate counts the binary length of its arity, plus, for
      each access pattern, 1 plus the binary lengths of the positions in `I`
      and `O`.
