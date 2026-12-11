# Notes on `Problem.lean`

Paper: Bienvenu, Figueira, Lafourcade, *Shapley Revisited: Tractable Responsibility Measures for
Query Answers* (PODS 2025). The result is Theorem 5.6 of the published paper (Theorem 26 of the
full version). Its #P-hard case is about the problems `SVC_q^w`, where `w` is a reversible
tractable weight function and `q = L(c, d)` is a regular path query with `L` infinite and not both
`ε ∈ L` and `c = d`.

## Declarations and the paper's definitions they formalize

| Lean | Paper |
|---|---|
| `Fact`, `Fact.rel/src/tgt` | A fact `R(a, b)` over a binary relation name (Sec. 2: atoms, facts). Graph facts are written `(R, a, b)`. |
| `IsWalk` | A "directed path from `c` to `d`" in the semantics of path queries (Sec. 2). |
| `Param` | The fixed part: the weight function `w : ℕ × ℕ → ℝ` (Eq. (3), full version Eq. (5)) and the RPQ `q = L(c, d)` (Sec. 2), restricted to `L` infinite (`infinite`) and `¬(ε ∈ L ∧ c = d)` (`not_eps_and_eq`). |
| `Param.LabelIn`, `Param.Satisfies` | Semantics of `L(c, d)`: `D ⊨ q` iff there is a directed path in `D` from `c` to `d` whose label is in `L`. |
| `Param.IsMinimalSupport D S` | `S ∈ MS_q(D)`: `S ⊆ D`, `S` is a support (`S ⊨ q`) and properly contains no other support (Sec. 2). |
| `Param.pairUniverse`, `Param.Closed`, `Param.SatisfiesAux`, the lemmas and `Decidable` instances | Not from the paper. They only provide a decision procedure for `Satisfies`, with a proof (`satisfies_iff_aux`) that it agrees with `Satisfies`, so that `count` can be compiled. They do not change any definition. |
| `Instance` | An input of `SVC_q^w` (Sec. 3.2): a partitioned database `D = Dn ⊎ Dx` (`endo`, `exo`) and a fact `α ∈ Dn` (`fact`). |
| `Instance.db` | `D = Dn ∪ Dx`. |
| `Valid` | The paper's restrictions on inputs: `Dn ∩ Dx = ∅`, `α ∈ Dn`, and `D` is a database over the schema of `q`. |
| `value` | `φ^w_{q,D}(α) = ∑_{S ∈ MS_q(D), α ∈ S} w(|S|, |D|)` if `Dx ⊭ q`, and `0` otherwise (Eq. (3); full version Eq. (5)). By definition of `Ξ^w` (Prop. 4.4 / Prop. 13 and the text after it), this is `Sh(Dn, ξ^w_{q,Dx}, α)`, which is the value that `SVC_q^w` computes. |
| `encodeInt`, `encodeRat` | The natural-number encoding of the rational output (see below). |
| `count` | `SVC_q^w`: `encodeRat (value P I)` on a valid input, `0` otherwise. |
| `bitLen`, `factSize`, `size` | Input size (see below). |

## Modeling choices

1. **Weight function is rational-valued.** The paper takes `w : ℕ × ℕ → ℝ` and requires it to be
   computable in polynomial time ("tractable"). The task statement says the value is a rational
   number, so `w : ℕ → ℕ → ℚ` (curried; `w s n` is `w(s, n)`, with `s = |S|` and `n = |D|`). The
   paper's examples `1/k`, `2^{-kn}` and `1 + 2^{-kn}` are all rational-valued.

2. **"Tractable" and "reversible" are not part of `Param`.** Both conditions on `w` are
   computational-complexity conditions: tractable means "computable in polynomial time", and
   reversible means "the total number of minimal supports can be computed in polynomial time with
   an oracle for the score". The task forbids stating anything about computational complexity,
   so they are not encoded. `Param` allows any `w : ℕ → ℕ → ℚ`, and the problems the theorem is
   about are the members of the family for which `w` satisfies these two conditions. Everything
   else in the hypotheses (`L` regular, `L` infinite, `¬(ε ∈ L ∧ c = d)`) is encoded exactly.

3. **Representation of the RPQ.**
   - Relation names and constants are natural numbers. This is the paper's infinite set `Const`,
     and an infinite supply of relation names.
   - The schema/alphabet of `L` is the set of binary relation names `{0, …, k-1}`. A letter of `L`
     is an element of `Fin k` and stands for the relation name with the same value. `k` is part of
     the query, so the alphabet may contain names that do not occur in any word of `L`.
   - `L : Language (Fin k)` is stored as a language. Its regularity is witnessed by data: a DFA
     with states `Fin n`, transition function `δ`, initial state `q₀`, accepting states `F`, and a
     proof `dfa_accepts` that its language is `L`. This restricts nothing: by Mathlib's
     `Language.IsRegular`, `L` is regular iff some DFA with finitely many states recognizes it, and
     a finite state type can be renumbered as `Fin n`. The DFA is used only to decide `Satisfies`
     (so that `count` compiles). The semantics (`LabelIn`, `Satisfies`) refer to `L` directly.
   - "Path" means a directed path in the graph sense used by RPQ semantics: a sequence of facts
     `R₁(a₀,a₁), …, Rₘ(aₘ₋₁,aₘ)` that may repeat facts and constants, with `a₀ = c` and `aₘ = d`.
     Its label is `R₁⋯Rₘ`. The empty sequence is the empty path from `c` to `c`, with label `ε`.

4. **Databases over the schema; ill-formed inputs give 0.** `Instance` holds data only: two finite
   sets of facts and one fact. The paper's restrictions on inputs are checked by `Valid`:
   - `Dn` and `Dx` are disjoint (a partition);
   - `α ∈ Dn`;
   - every fact of `D` uses a relation name of the query's schema `{0, …, k-1}`.

   `count` is `0` on inputs that violate them. `0` is not the code of any rational (see 6), so it
   cannot be mistaken for a genuine output.

5. **`|D|`** is the number of facts of `D = Dn ∪ Dx`, i.e. `|Dn| + |Dx|` on valid inputs. As in
   Eq. (3), minimal supports are taken in the whole database `D` (they may contain exogenous
   facts). The score is `0` when `Dx ⊨ q`.

6. **From the rational value to a natural number.** The rational `r = value P I` is written in
   lowest terms `num/den` with `den ≥ 1` (Mathlib's normal form). Then
   `count = Nat.pair (encodeInt num) den`, where `encodeInt z = 2z` for `z ≥ 0` and `-2z - 1` for
   `z < 0`, and `Nat.pair a b = b² + a` if `a < b` and `a² + a + b` otherwise (Cantor-like pairing
   from Mathlib).
   - *The rational determines the number:* lowest-terms form is unique.
   - *The number determines the rational:* `Nat.pair` and `encodeInt` are injective. To decode
     `m`, compute `s = ⌊√m⌋`. If `m - s² < s`, then `(a, b) = (m - s², s)`; otherwise
     `(a, b) = (s, m - s² - s)`. Then `num = a/2` if `a` is even and `-(a+1)/2` if `a` is odd, and
     `r = num/b`.
   - *Polynomial time:* both directions are polynomial in the bit length. Encoding needs a gcd (to
     reduce to lowest terms), a few multiplications and an addition. Decoding needs an integer
     square root, subtractions and a halving. The code has bit length `O(log|num| + log den)`.
   - Every code is `≥ 1`, because `den ≥ 1`. So the value `0` that `count` returns on ill-formed
     inputs is not a code.

7. **Input size.** Each number is counted by the length of its binary representation:
   `bitLen m = max 1 ⌈log₂(m+1)⌉`, so `0` has length 1. A fact `R(a, b)` has size
   `bitLen R + bitLen a + bitLen b`. `size` is the sum of the sizes of the facts of `Dn`, the facts
   of `Dx`, and the fact `α`. The query and the weight function are fixed (data complexity) and
   are not measured.

## Addition by the experimenters (2026-11-20)

The result assumes that the weight function is reversible, a condition of computational
complexity that this file does not state (see above). So that a statement file can state it
where its library allows, the experimenters added `MSInstance`, `msSize`, and `msCount`: the
problem of counting the minimal supports, for the queries of this file. The hypothesis is then
that `msCount q` is computable in polynomial time with an oracle for `count q`. Nothing else
in Problem.lean is changed, and the statement and the report of the descriptive arm, made
before the addition, are about the file without it.
