# Notes on `Spec.lean`

`Spec.lean` encodes the instances of `WhyMultiplicity_UN[Q]` (`Problem.lean`) as finite
structures of a relational vocabulary, for each value `q : Problem.Param` of the fixed part (a
class `C ∈ {Dat, LDat}` and a Datalog query `Q = (Σ, R)` from `C`). It then states Theorem 3.6,
item 4 of the paper as `MainStatement`. Membership in NP is claimed for every `q`, and NP-hardness
for some `q` of each class. Nothing is assumed about `MainStatement`, and it is not proved.
Everything else is proved, with only the standard axioms.

## Vocabulary `Spec.L q`

The query is fixed (data complexity), so the vocabulary depends on `q`. Its relation symbols
(`Spec.Rel q`) are:

| symbol | arity | meaning on an encoded instance |
|---|---|---|
| `invalid` | 0 | the input violates the input restrictions (`Problem.ValidInput`) |
| `pos x` | 1 | `x` is a bit position |
| `le p p'` | 2 | bit position `p` is at or below bit position `p'` (a linear order on the positions; never true for other elements) |
| `fact P c₁…cₙ` | `ar(P)` | the fact `P(c₁,…,cₙ)` is in `D`, for each `P ∈ edb(Σ)` |
| `mult P c₁…cₙ p` | `ar(P)+1` | `P(c₁,…,cₙ) ∈ D′`, and bit `p` of `μ(P(c₁,…,cₙ))` is `1`, for each `P ∈ edb(Σ)` |
| `tup j c` | 1 | the `j`-th entry of `t̄` is `c`, for each `j < ar(R)` |

`edb(Σ)` and `ar` are computed from the fixed program (`Spec.edbF`, `Program.arity`). The
symbols are indexed by the predicate with a membership proof, so there is exactly one `fact`
symbol and one `mult` symbol per extensional predicate. There are no function symbols, and
`(L q).IsRelational` holds.

## Universe and encoder (`Spec.encoding`)

The universe of an instance `i` is `Spec.Univ i = {c // c ∈ dom(D)} ⊕ Fin (size i + 1)`:

* **Constants.** There is one element per constant of the active domain `dom(D)`. The elements
  are anonymous: the structure does not record the binary names of the constants, as in the
  usual reading of a database as a finite structure. Names do not matter for the problem.
  `Spec.isYes_renameInst_iff` shows that `IsYes` is invariant under any renaming of the
  constants that has a left inverse on them.
* **Bit positions.** There are `size i + 1` positions, ordered by `le` in index order. Position
  `j` carries place value `2^j`.

The relations (`Spec.encRel`, a plain computable `def`) are read off the instance:

* `fact P c̄` holds iff `P(c̄) ∈ D`. The encoder tests this by going through the facts `f` of
  `D` and checking `Spec.FactIs i P c̄ f`: `f` has predicate `P`, its argument list has
  length `ar(P)`, and, at each position `k` of that list, the element `c̄[k]` is a constant
  whose value is the `k`-th argument of `f`. The positions are those of the argument list of
  `f` (`Fin f.args.length`), so the number of comparisons is bounded by the length of a fact
  of the instance.
* `mult P c̄ p` holds iff `p` is a bit position and some pair `(α, k)` of the bag with
  `FactIs i P c̄ α` has bit `p` of `k` set (`Nat.testBit`).
* `Spec.factIs_iff` shows that `FactIs i P c̄ f` holds exactly when all of `c̄` are
  constants and `f = P(c̄)`, so these relations are those described in the table above.
* `tup j c` holds iff `t̄[j] = c`.
* `invalid` holds iff `ValidInput` fails. The encoder decides this through `Spec.validB`, a
  computable version proved equivalent to `ValidInput` (`Spec.validB_iff`). It checks that the
  facts of `D` are over `edb(Σ)` with the right arity, that `t̄` has length `ar(R)` and constants
  in `dom(D)`, that `D′ ⊆ D`, that every `k` is positive, and that `μ` is a function.

The universe and the other relations are computed in the same way for invalid inputs. Only the
flag differs. Facts with a predicate outside `edb(Σ)` or a wrong arity have no symbol and do
not appear in the structure. A tuple that is too long is truncated to its first `ar(R)`
entries. Such inputs are always invalid, so they are always flagged.

### Numbers: multiplicities in binary

The only numbers in an instance are the multiplicities `k = μ(α)` of the bag (`Problem.size`
counts them in binary). Unary is impossible here, and so is unary after capping:

* `card_le` would fail for unary, because `k` can be exponential in `size`.
* No polynomial cap preserves the answer in general, because unambiguous proof trees can have
  exponentially many leaves with the same label. Take the Datalog query with rules
  `A(x) :– E(x)` and `A(x) :– A(y), A(y), S(y, x)` and answer predicate `A`, with
  `D = {E(c₀), S(c₀,c₁), …, S(cₙ₋₁,cₙ)}` and `t̄ = (cₙ)`. Every proof tree of `A(cₙ)` is
  unambiguous and has `2ⁿ` leaves labelled `E(c₀)`. So the yes-instance with
  `μ(E(c₀)) = 2ⁿ` and `μ(S(cₖ,cₖ₊₁)) = 2ⁿ⁻ᵏ⁻¹` has size polynomial in `n`. Capping `μ(E(c₀))` at
  any polynomial bound turns it into a no-instance.

The multiplicities are therefore written in binary over the ordered bit positions, as in the
library's `BinarySubsetSum` encoding. The same binary encoding is used for every `q`, in both
classes, so the vocabulary has the same shape for `Dat` and `LDat`.

### Size bounds

`Nat.card (Univ i) = |dom(D)| + size i + 1`. Each constant of `dom(D)` occurs in a fact of `D`,
and each occurrence costs at least one unit of `size`, so `|dom(D)| ≤ size i`
(`Spec.card_domF_le`). Hence:

* `card_le`: `card ≤ 2 · (size + 1)`;
* `le_card`: `size ≤ card`.

The `size + 1` bit positions are more than the binary multiplicities need (each `k` has
`binLen k ≤ size` bits; `Spec.bag_lt`). They are also what makes `le_card` hold. Because
constants are anonymous, the binary lengths of the constant names counted by `Problem.size`
are not otherwise represented in the universe. The position block is linear in `size`, as in
the library's `BinarySubsetSum` encoding, which also uses `size + 1` positions. `encoding_size`
holds by `rfl`.

## The problem on structures (`Spec.problem`)

A structure is read as a concrete instance by `Spec.readG` (computable, for any finite universe
with a naming `ν` of its elements):

* the bit positions are the elements marked `pos`; every other element is a constant;
* the rank of a position is the number of positions strictly below it under `le`;
* `D` is the set of facts `P(ν(c̄))` with `fact P c̄`, `c̄` constants;
* the multiplicity of `P(c̄)` is `Σ 2^rank(p)` over the positions `p` with `mult P c̄ p`, and the
  bag consists of the pairs `(P(ν(c̄)), k)` with `k ≠ 0`;
* entry `j` of `t̄` is `ν(c)` when `c` is the unique constant with `tup j c`. A missing or
  ambiguous entry is dropped, so the tuple becomes too short and the instance invalid.

Every structure therefore reads as some instance, possibly an invalid one (for example, a
multiplicity on a fact outside `D`). `Spec.readP` reads a `FinPresentation`, naming each
element by its index. `Spec.problem q` holds of a structure `A` when, for some enumeration
`e : A ≃ Fin n`, the instance read from `A` presented along `e` (`Spec.presOf`) is a
yes-instance. Isomorphism invariance follows directly from the definition (an isomorphism
transports enumerations). Reading is natural in the enumeration (`Spec.readG_equiv`) and
commutes with renaming (`Spec.readG_comp`). With the renaming invariance of `IsYes`, the choice
of the enumeration does not matter (`Spec.readP_presOf_fin`).

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

`wfSentence q` is the first-order sentence `¬ invalid`. The encoding of a valid instance
satisfies it, and the encoding of an invalid instance (always a no-instance) does not.
Any structure without the flag reads as an instance, so no other condition is needed for
decoding. The rest of the paper's input restrictions are checked on the read instance by
`IsYes` itself (`ValidInput` is a conjunct of it).

## Faithfulness (`Spec.faithful`)

For a valid instance `i` and any enumeration `e` of its encoded universe, the instance read back
is `i` with its constants renamed by `c ↦ e(c)`. That renaming has a left inverse on the
constants of `i` (`Spec.readP_presOf_enc`, through `Spec.readG_enc`). Then
`IsYes q i ↔ problem q (Univ i)` follows from `Spec.isYes_renameInst_iff`, and the flag is
unset. For an invalid instance, both sides are false: the flag is set, and `IsYes` contains
`ValidInput`.

## Decoding (`Spec.decoding`)

`Spec.decode q S` is `none` when the nullary flag `invalid` holds in the presentation `S`, and
`some (readP S)` otherwise. It is computable, and it is total on well-formed presentations.
Soundness holds because any other enumeration of `Fin S.card` reads as a renaming of
`readP S` (`Spec.readP_presOf_fin`).

## Statement

`MainStatement` is exactly the required definition:

* `W ⊓ P ∈ NP` for every `q`;
* for each `c : Case`, some `q` with `caseOf q = c` such that `W ⊓ P` is NP-hard.

Here `W = Spec.wellFormed q` and `P = Spec.problem q`. Hardness is the library's `NP.Hard`
(every NP problem reduces to it by relativized ordered first-order reductions).

## Changes from the previous statement

The previous statement was rejected by the lint of the encoder (`previous/REPORT.md`): in
`Spec.encRel`, the cases `fact P` and `mult P` iterated over the argument positions
`Fin (ar(P))` of the symbol (`decide (∀ j, …)` and `List.ofFn`, also inside `Spec.multBit`).
There, `P` is a natural number bound by the match on the relation symbol, so the linter does
not recognize `ar(P)` as a count.

Only the encoder was changed:

* the new predicate `Spec.FactIs` compares a tuple of elements with a fact of the instance
  along the argument positions of the fact, whose number is a list length;
* `fact P c̄` is computed as `∃ f ∈ D, FactIs i P c̄ f`, instead of building the fact `P(c̄)`
  from the tuple and looking it up in `D`;
* `Spec.multBit` is computed as `∃ (α, k) ∈ bag, FactIs i P c̄ α ∧ testBit k p`, instead of
  checking first that all of `c̄` are constants and then looking up the pair of `P(c̄)`.

The relations computed are the same as before (`Spec.encRel_fact`, `Spec.multBit_eq`), so the
encoded structures are unchanged. The vocabulary `Spec.L q`, the problem `Spec.problem q`, the
sentence `Spec.wfSentence q`, the universe, the size bounds and the decoder are those of the
previous statement. No `Coding.Budget` recursion and no `Spec.Bound` certificate is needed:
`scripts/CodingLint.lean` reports no flag on the encoder nor on the decoder.

## Checks

The encoder and the decoder of the previous statement were run on small examples with
`#eval`: an encoded instance read back with the identity naming returns the original instance,
and the decoder reads a hand-written presentation as expected. The rewritten `FactIs` and
`multBit` were run on a small instance in the same way (matching and non-matching tuples,
tuples of the wrong length, the bits of a multiplicity). These tests are not part of
`Spec.lean`. `scripts/check.sh` prints `CHECK PASSED`.
