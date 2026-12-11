# Notes on `Spec.lean`

`Spec.lean` states Theorem 4.1 (2) of Standke and Kimelfeld over the concrete problems
of `Problem.lean`. It gives a vocabulary, an encoding of the concrete instances as finite
structures, the counting problem on structures, a first-order well-formedness sentence,
a faithfulness proof, a computable decoder, and `MainStatement`. It also gives two size
certificates (`Spec.Bound`) for the lint of the decoder. Everything except
`MainStatement` is proved, without `sorry` and with only the standard axioms.

## The number computed

`Problem.count q I` is already a natural number. It is `encodeRat` of the Shapley value on
a valid instance, and `0` on an invalid one. The transformation between this number and the
rational Shapley value runs in polynomial time in both directions. It is described in
`Problem.NOTES.md` ("Output encoding"). `Spec` takes this number as the count. It adds no
further transformation and no cap.

## Vocabulary (`Language.shapleyDb`, `L q`)

The vocabulary is the same for every value `q` of the fixed part. `L q` is the abbreviation
`Language.shapleyDb`, which is declared with the library's `fo_language`. It is relational.

| Symbol | Arity | Meaning in an encoded instance |
|---|---|---|
| `pos` | 1 | `p` is a position |
| `lt` | 2 | strict order of the positions |
| `endo` | 1 | the fact element `a` is in `Dⁿ` |
| `exo` | 1 | the fact element `a` is in `Dˣ` |
| `relBit` | 2 | `relBit a p`: bit `rank(p)` of the relation name of the fact of `a` is `1` |
| `arity` | 2 | `arity a p`: `rank(p) <` arity of the fact of `a` |
| `argBit` | 3 | `argBit a i p`: bit `rank(p)` of the argument of index `rank(i)` of the fact of `a` is `1` |
| `tRelBit` | 1 | the same as `relBit`, for the target fact `f` |
| `tArity` | 1 | the same as `arity`, for `f` |
| `tArgBit` | 2 | the same as `argBit`, for `f` |

`rank(p)` is the number of positions strictly below `p` in `lt`.

## The encoding (`encoding q`)

For an instance `I = (Dⁿ, Dˣ, f)`, let `N = Problem.size I`.

- **Universe** (`Univ I`): `Fin N ⊕ {g // g ∈ Dⁿ ∪ Dˣ}`. The first summand holds the
  positions `0, …, N − 1`. The second holds one element per fact of `Dⁿ ∪ Dˣ`. A fact that
  is in both `Dⁿ` and `Dˣ` gets a single element, marked both `endo` and `exo`.
- **Positions and order.** `pos` marks the left summand. `lt` is the order of `Fin N` on
  it, and holds nowhere else. The position `k` has rank `k`.
- **Relation names and constants are written in binary.** The fact `R(a₀, …, a_{m−1})` of
  the element `g` has:
  - `relBit g k` iff bit `k` of `R` is `1`;
  - `argBit g j k` iff bit `k` of `a_j` is `1` (`j`, `k` are positions).

  Binary is needed. `Problem.size` counts constants and relation names by their binary
  length, so a unary representation would break the polynomial bound `card_le`. Constants
  cannot be capped either: the value function `τ` reads their actual values, so replacing a
  constant by a smaller number can change the answer.

  Relation names could have been capped at `1 + max name of S` (every larger name makes
  the instance invalid, and so does the capped one) and then written in unary. They are
  written in binary anyway, like the constants. With this choice the decoding inverts the
  encoding exactly (`decode_encRaw`). No validity reasoning is needed to compare the counts,
  and the encoder makes no case distinction.
- **Arity is written in unary,** as the size of a marked set: `arity g k` iff `k < m`. The
  bounds allow this, because the arity of a fact is at most its size, hence at most `N`.
- **Target fact.** `f` is written by `tRelBit`, `tArity`, `tArgBit` in the same way. These
  relations have no fact argument. So `f` needs no element of its own, and no condition is
  needed to single out a unique target element. `f` is written whether or not it belongs to
  `Dⁿ`.
- **Enough positions.** Every number written has binary length at most `N`, so it is
  `< 2 ^ N`. Every arity is at most `N`. Both follow from the fact that the size of each
  fact of `Dⁿ`, `Dˣ`, and of `f` is at most `N`.
- **Invalid instances** (facts not over the schema, `Dⁿ ∩ Dˣ ≠ ∅`, `f ∉ Dⁿ`) are encoded by
  the same rules, without any check. Their structure decodes back to the same invalid
  instance, so the count is `0` on both sides.
- **Size bounds.** `card(Univ I) = N + |Dⁿ ∪ Dˣ|`, and `|Dⁿ ∪ Dˣ| ≤ N` because every fact
  has size at least `1`. So `N ≤ card ≤ 2N`: `card_le` holds with `(c, d) = (2, 1)` and
  `le_card` with `(1, 1)`. `encoding_size` holds by `rfl`, since the size field is
  `Problem.size`.
- **Computability.** The relations are computed by `relBoolOfRaw (encRaw I)`. This uses
  `Nat.testBit`, `List.getD`, comparisons on `Fin`, and `Finset` membership of facts, all of
  which are computable.

## Reading an instance off a structure (`Raw`, `Raw.decode`)

`Raw α` holds the ten relations as Boolean functions on a finite type `α`. `Raw.decode`
reads an instance off them, for any finite type and any relations:

- `rank a = #{b | pos b ∧ lt b a}`;
- the number written by a set `B` of positions: `num B = Σ_{p pos, p ∈ B} 2 ^ rank p`;
- the number written in unary by `M`: `cnt M = #{p | pos p ∧ p ∈ M}`;
- the argument of index `j`: `num` of the bits `argBit a i ·`, summed over the positions
  `i` of rank `j`. Under a linear order there is exactly one such `i`, when `j` is less
  than the number of positions;
- the fact of an element `a`: `⟨num (relBit a ·), [arg 0, …, arg (cnt (arity a ·) − 1)]⟩`;
- `Dⁿ` (resp. `Dˣ`): the set of the facts of the elements marked `endo` (resp. `exo`);
  `f`: the fact written by the `t…` relations.

Everything is a sum or a filter over the whole universe, so the reading is invariant under
bijections (`Raw.decode_comap`). Relations at non-positions are ignored. Several elements
may carry the same fact; they give one fact of the set.

On a structure with `n` elements, the decoded instance has at most `n` facts in `Dⁿ ∪ Dˣ`,
arities at most `n`, and numbers below `2 ^ n`. So its size is polynomial in `n`.

## Size certificates (`Spec.Bound`) and the lint of the decoder

The decoder must be computable in polynomial time. `scripts/CodingLint.lean` checks this
from the form of the definitions. Two numbers in `Raw.decode` are defined as sums over the
universe, and the linter does not recognize such sums as counts:

- `Raw.rank a`, used as the exponent in `2 ^ rank p` (`Raw.num`);
- `Raw.cnt m`, used as the bound of `List.range` (`Raw.fact`).

Two theorems of the namespace `Spec.Bound` bound them by a count, with no hypothesis:

- `Bound.rank_le : R.rank a ≤ Fintype.card α`;
- `Bound.cnt_le : R.cnt m ≤ Fintype.card α`.

On a presented structure, `α = Fin S.card`, so the bound is the number of elements of the
structure. Therefore `2 ^ rank p` is a number with at most `S.card + 1` binary digits, and
`List.range (cnt …)` has at most `S.card` elements. With these certificates the linter
reports no flag on the decoder, nor on the encoder (which the statement does not need, as
`scripts/lint-sides` is `dec`). The decoder uses no recursion, so `Coding.Budget` is not
needed.

## Changes from the previous statement

The previous statement was rejected by the lint of the decoder (`previous/REPORT.md`):

- a `power` flag on `2 ^ R.rank p` in `Spec.Raw.num`;
- `argument` flags in `Spec.Raw.decode` and `Spec.decoding`, which said that the element,
  the universe, its `Fintype` instance, and the relations had to be fixed.

The `argument` flags came from the same cause. Because `rank` and `cnt` were not counts,
the linter could accept the exponent and the range bound only if every input to them was
fixed, and it passed this requirement up to the callers.

The only change is the addition of the two size certificates above. Nothing else changed:
the vocabulary, the problem on structures, the well-formedness sentence, the encoding, the
decoder, every other definition, and every proof are the same as in the previous statement.
The certificates are theorems, so they change no definition.

## The problem on structures (`problem q`)

`problem q` returns `Problem.count q` of the instance read off the structure (`rawOf A`
holds its relations, decided classically) on a finite structure, and `0` on an infinite
one. It is isomorphism-invariant: an isomorphism maps the relations along a bijection
(`rawOf_equiv`), and the reading does not change (`decode_comap`). It is defined for all
finite structures. Only its restriction to the well-formed ones, with count `0` elsewhere,
appears in the statement.

## Well-formedness (`wfSentence q`, `wellFormed q`)

The sentence says:

1. `lt` relates positions only;
2. `lt` is irreflexive;
3. `lt` is transitive;
4. any two positions are equal or comparable by `lt`.

So `lt` is a strict linear order of the positions, and the rank of a position is its place
in that order. Each position then stands for one bit, one argument index, and one unit of
a counter. This is all that the reading needs. Every other relation is read robustly: by
filtering on positions, and by taking images of sets. So no further condition is imposed.
`realize_wfSentence` gives the meaning of the sentence. The sentence does not depend on
`q`.

`wf_encoding` shows that every encoded structure is well-formed. With `decode_encRaw` this
gives `faithful`: on `(encoding q).Univ I`, `(problem q).restrict (wfSentence q)` returns
`Problem.count q I`.

## The decoder (`decoding q`)

`dec S = some (rawOfPres S).decode` reads the relations of the presentation `S` with
`S.relBool` and applies the same `Raw.decode`. It is a computable definition: sums over
`Fin S.card`, Boolean tests, powers `2 ^ rank` with `rank ≤ S.card`, ranges of length
`cnt ≤ S.card`, and `Finset.image` on facts, which have decidable equality.
It returns an instance on every presentation, so `total` holds by `rfl`. In particular it
returns one on every well-formed presentation. `sound` holds because `problem q` on
`Fin S.card` is, by definition, the count of the same reading (`rawOf_pres`). The
`Fintype` instance plays no role (`decode_fintype_irrel`).

## `MainStatement`

`MainStatement` is the dictated definition:

    ∀ c, ∃ q, Problem.caseOf q = c ∧
      DescriptiveComplexity.SharpP.OneCallHard ((Spec.problem q).restrict (Spec.wfSentence q))

For each case `c = (Q, α)`, with `Q` without self-joins, safe and not all-hierarchical, and
`α ∈ {Min, Max, CDist}`, it asks for a value `q` of the fixed part with that query and
aggregate function. The value `q` also fixes the schema `S` and a localized value function
`τ` that is computable in polynomial time. For that `q`, the problem restricted to the
well-formed structures must be hard for `#P` under the library's one-call reductions.
`MainStatement` is neither proved nor assumed.
