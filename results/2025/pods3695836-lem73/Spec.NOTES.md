# Notes on `Spec.lean` (Lemma 7.3)

`Spec.lean` restates the concrete problem of `Problem.lean` as a problem on finite
structures, using the DescriptiveComplexity library. It also gives the encoding of
concrete instances, its faithfulness, a decoding, and the statement `MainStatement`:

    def MainStatement : Prop :=
      ∀ q, DescriptiveComplexity.NP.Hard (Spec.wellFormed q ⊓ Spec.problem q)

The vocabulary, the encoding and the decoding do not depend on the fixed part `q`. Only
`problem q` does, through `Problem.IsYes q`, that is, through the operator `F_AGG` and the
constants `c₁`, `c₂`.

## Vocabulary (`Spec.glb`, `Spec.L q`)

| symbol | arity | meaning on an encoded instance |
|---|---|---|
| `pos p` | 1 | `p` is a bit position |
| `le p p'` | 2 | order of the bit positions (index order) |
| `s1 f`, `s2 f`, `t f` | 1 | `f` is an `S₁`-, `S₂`-, `T`-fact |
| `bnd f` | 1 | `f` is an entry of the list giving the multiset `X` |
| `fst f p`, `snd f p` | 2 | bit `p` of the first / second component of the fact `f` (for `T`: of `x` / `y`) |
| `num f p`, `den f p` | 2 | bit `p` of `|numerator|` / of the denominator of the rational carried by `f` |
| `neg f` | 1 | the rational carried by `f` is negative |

`L q` is an `abbrev` for `Spec.glb`, the same for every `q`. It has an explicit
`IsRelational` instance.

## Encoding (`Spec.encoding q`, built from `Spec.enc`)

The universe of the encoding of `I` is `Spec.Univ I`, a disjoint union of:

* one element per `S₁`-fact of `I`, one per `S₂`-fact, one per `T`-fact (the elements of
  the `Finset`s, as subtypes);
* one element per index of the list `I.bound`. An element of `X` with multiplicity `k`
  therefore gives `k` elements, matching `Problem.size`, which counts every entry of the
  list;
* `Problem.size I + 1` bit positions, indexed by `Fin (size I + 1)` and ordered by their
  index.

**Every number is written in binary.** The library reads a set of positions as the
binary number `∑ 2 ^ rank` (`DescriptiveComplexity.binNum`, `bitRank`). The encoder
writes the bits with `Nat.testBit`. Every number in the instance fits in the positions:
a number `n` occurring in `I` has `natBits n ≤ size I`, so `n < 2 ^ (size I + 1)`.

* **Components of facts (non-numerical constants, `ℕ`).** These are written in binary
  (`fst`, `snd`) *on the fact element itself*. There are no separate elements for
  constants. A join in the query (the shared `x` between `S₁` and `T`, `y` between `S₂`
  and `T`) and the comparison with `c₁`, `c₂` are comparisons of values read in binary.
  We chose fact elements so that no well-formedness condition such as "distinct constant
  elements have distinct values" is needed. Two fact elements of the same kind that
  carry the same values stand for the same fact: the database is a set of facts.
* **Rationals (the column `r` of `T`, and the elements of `X`).** A rational is written
  as a sign (`neg`), the binary digits of `|num|` (`num`), and those of `den` (`den`).
  This mirrors `Problem.ratBits`. The encoder writes the reduced form (Lean's
  `Rat.num`, `Rat.den`). The reading on structures is `±n/d`, so non-reduced fractions
  and `-0` are read correctly.

**Why there is no unary encoding.** The task asks for unary numbers (the size of a
marked set) wherever the size bounds allow it, and allows capping a number first when
capping does not change the answer. Neither applies to any number of this problem:

* The rationals: `F_AGG` is an arbitrary aggregate operator with a bounded descending
  chain, and its value depends on the exact numbers. Capping changes the answer, and a
  unary encoding of a numerator or denominator of bit length `k` needs `2^k` elements,
  which violates `card_le`.
* The constants: only equality between constants matters, and equality with `c₁`, `c₂`.
  Capping does not preserve equality. A unary encoding of a constant violates `card_le`
  in the same way. Replacing constants by anonymous elements would violate `le_card`
  instead: `Problem.size` counts the bit length of every constant, so a single fact
  `S₁(2^1000, 0)` has size about 1000 and would be encoded by a constant-size structure.
  Binary is the representation that meets both bounds.
* Multiplicities in `X`: each element of `X` is listed once per occurrence, and each
  entry is one universe element, so multiplicities are already counted in unary. This
  is honest, because `Problem.size` counts every entry.

**Gating.** Bits are only set at bit positions. `fst`/`snd` bits are set only on fact
elements, and `num`/`den`/`neg` only on `T`-fact elements and `X` elements: the
encoder's `ratOf` is `0` and `denNat` is `0` on the other elements.

**Size bounds.** `Nat.card (Univ I) = |s₁| + |s₂| + |t| + |bound| + size I + 1`.
Every fact and every entry of `X` contributes at least one bit to `Problem.size`, so
`card ≤ 2 (size I + 1)` (`card_le`), and `size I ≤ card` (`le_card`). Both bounds are
linear. `encoding_size` holds by `rfl`.

**Computability.** `Enc.relBool` is a plain `def`: `Finset` membership, `Nat.testBit`,
comparison of rationals. We checked that `scripts/CheckSpec.lean` compiles it.

## The problem on structures (`Spec.problem q`)

`Spec.Represents A I` reads a structure as an instance:

* `(a, b) ∈ I.s₁` iff some `s1` element has `fstVal = a` and `sndVal = b`, and the same
  for `S₂`;
* `(a, b, r) ∈ I.t` iff some `t` element has components `a`, `b` and rational `r`;
* for every rational `r`, the number of occurrences of `r` in `I.bound` is the number of
  `bnd` elements carrying `r`.

Here `fstVal`, `sndVal` are `binNum` of the `fst`/`snd` bits, and `ratVal` is
`(±binNum num) / binNum den`.

`Spec.Holds q A := Finite A ∧ ∃ I, Represents A I ∧ Problem.IsYes q I`, and
`problem q` bundles it. We use the concrete predicate `Problem.IsYes` directly, through
an explicit reading of the structure, so the semantics of repairs, embeddings and
`GLB-CQA` is that of `Problem.lean` and is not restated. The reading determines the
facts exactly and the list of `X` up to order (`represents_unique`). `IsYes` does not
depend on that order (`isYes_congr`), so on a finite structure the existential is a
function of the structure (`isYes_iff_holds`). The conjunct `Finite A` keeps infinite
structures out, where `Nat.card` would read infinite counts as `0`. Isomorphism
invariance holds because `binNum` and `Nat.card` transport along isomorphisms
(`represents_of_equiv`).

Every structure is read in this way. Elements with no mark are ignored, and so are bits
at non-positions. An element with several marks contributes to each relation it is
marked for.

## Well-formedness (`Spec.wfSentence q`, `Spec.wellFormed q`)

`wfSentence q` is a first-order sentence, written with the library's `fo%` syntax.
`realize_wfSentence` shows it is equivalent to `Spec.WF`:

1. `le` is a linear order on the bit positions (reflexive, antisymmetric, transitive and
   total, each restricted to `pos` elements);
2. every `t` element and every `bnd` element has a nonzero denominator, that is, some
   bit position carries a `den` bit.

Condition 1 means a set of positions is read as a genuine binary numeral, with distinct
place values. Condition 2 excludes reading `x/0` as Lean's junk value `0`. Encoded
instances satisfy both (`Enc.wf_enc`). The order on positions is the index order, and a
denominator `d ≥ 1` has its bit `Nat.log2 d` set, with `Nat.log2 d < size I + 1`.

Nothing else is required. The reading above is total, so other irregularities need not
be excluded: unmarked elements, multiply-marked elements, bits on non-positions, and
duplicate fact elements.

## Faithfulness (`Spec.faithful q`)

The encoded structure represents its instance (`Enc.represents_enc`). This uses the
library's `BinEnum` lemmas, with `posPt` enumerating the positions in order, together
with `Enc.rat_recon`, which reconstructs `r` from the sign, `|num|` and `den`. The
encoded structure is also well-formed. So `IsYes q I ↔ (wellFormed q ⊓ problem q)
(encoding of I)`.

## Decoding (`Spec.decoding q`)

`Spec.decode` is computable and returns `some` on every presented structure. It reads:

* the rank of a position as the number of positions below it (`rankB`);
* a binary number as `∑ 2 ^ rank` over the positions whose bit is set (`readB`);
* the rational `±num/den` (`ratB`).

From these it builds `s₁`, `s₂`, `t` as `Finset.image`s over the marked elements, and
`bound` as the list of the rationals of the `bnd` elements in index order. `readB_eq`
and `ratB_eq` identify these computations with `binNum` and `ratVal`, so the decoded
instance is represented by the structure (`Dec.represents_dec`), and soundness follows
from `isYes_iff_holds`. Totality is immediate.

The decoded instance has at most one fact or `X` entry per element. Every number it
contains is a sum of distinct-rank place values, with ranks below the number of
elements, so its size is polynomial in the size of the structure.

## Checks

* `scripts/check.sh` prints `CHECK PASSED`. The axioms are only `propext`,
  `Classical.choice` and `Quot.sound`. There is no `sorry`. `MainStatement` is neither
  proved nor assumed.
* In a scratch file outside the project, we ran the encoder and the decoder in sequence
  on a sample instance with two `S₁`-facts, one `S₂`-fact, three `T`-facts (including a
  negative and a zero value) and `X = {{1/2, 1/2, 4}}`. The decoder returned exactly the
  original facts and list.
