# Notes on `Spec.lean`

`Spec.lean` states Theorem 5.4 of García & Riveros, "Complex Event Recognition
under Time Constraints" (PODS 2025):

> The problem of deciding if a timed CEA T has synchronous resets is
> PSPACE-complete.

as

```lean
def MainStatement : Prop := Cslib.Complexity.PSPACEComplete Spec.enc {i | Problem.IsYes i}
```

`Cslib.Complexity.PSPACEComplete encB B` is the library's completeness under
polynomial-time many-one reductions (`PolyTimeComplete @PSPACE`). It says that
`B ∈ PSPACE encB` (a deterministic multitape machine decides membership from
`encB a` within polynomial space), and that every problem in `PSPACE`, under
any encoding of its instances, reduces to `B` by a function computable in
polynomial time from the source encoding to `encB`. The problem is the set of
yes-instances `Problem.IsYes` (well-formed timed CEA with synchronous resets),
as defined in `Problem.lean`. The only choice made in `Spec.lean` is the
encoding `Spec.enc`.

## The encoding

`Spec.enc` maps an instance to the word `Spec.encInstance T`, which is built
from the library's standard encodings (module `Turing.MultiTapeTM`). The words
are exactly those of the previous statement (see "What changed" below).
Injectivity comes from these building blocks and is not proved by hand.

* **Building blocks.**
  - `encNat n` is the binary expansion of `n`, least significant bit first
    (`Nat.bits`); `encNat 0 = []`.
  - `encUnary n` is `n` ones.
  - `encIntBin z` is a sign bit (`true` for negative numbers) followed by
    `encNat |z|`.
  - `frame w` doubles every bit of `w` as `[true, b]` and appends `false`. It
    makes a word self-delimiting, at a cost of `2|w| + 1` bits.
  - `encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b`. `enc_structure` encodes a
    structure as the right-nested tuple `encPair e₁ (encPair e₂ … eₙ)` of its
    fields, in declaration order. Every field except the last is framed.
  - `encList e [a₁, …, aₖ]` is the concatenation
    `frame (e a₁) ++ … ++ frame (e aₖ)`. Its length is `Σ (2|e aᵢ| + 1)`.
  - `enc_inductive` encodes an inductive type. For a non-recursive type such
    as `Cmp`, constructor `i` of `n` gets `i` ones followed by a zero, except
    the last constructor, which gets `n − 1` ones and no zero. Each tag is
    followed by the encoding of the constructor's fields. For a recursive type,
    the syntax tree is written in prefix order: each node is one framed word
    holding its tag and the tuple of its non-recursive fields, followed by the
    encodings of its recursive children in order.

* **`encCmp : Cmp ↪ List Bool`** (`enc_inductive`): `eq ↦ 0`, `lt ↦ 10`,
  `le ↦ 110`, `ge ↦ 1110`, `gt ↦ 1111`.

* **`encPred : Pred ↪ List Bool`** (`enc_inductive`, recursive):
  - `top` has no fields;
  - `typeIs R` has `R` in binary;
  - `attr A op num den` has the tuple of `A` (binary), `op` (`encCmp`), `num`
    (`encIntBin`), and `den` (binary);
  - `inter P₁ P₂` and `compl P` have no scalar fields and are followed by the
    encodings of their subpredicates.

* **`encClockCond : ClockCond ↪ List Bool`** (`enc_inductive`, recursive):
  `top`; `atom z op num den` with the tuple of `z`, `op`, `num` and `den`
  (naturals in binary, `op` by `encCmp`); `and` and `or` followed by their two
  subconditions.

* **`encFinsetNat : Finset ℕ ↪ List Bool`**: the finite set is sorted in
  increasing order (`Finset.sort`), and the resulting list is encoded with
  `encList encNat`. Sorting gives every set one canonical word, so the map is
  injective and computable. It is used for the label sets `L`, the reset sets
  `Z`, and the final states `F`.

* **`encTransition : Transition ↪ List Bool`** (`enc_structure`): the tuple
  `(src, pred, guard, labels, resets, dst)`. States are in binary, `pred` uses
  `encPred`, `guard` uses `encClockCond`, and the two sets use `encFinsetNat`.

* **`encInstance : Instance ↪ List Bool`** (`enc_structure`): the tuple
  `(numStates, numVars, numClocks, trans, init, final)`. The fields are
  encoded as follows:
  - `numStates`, `numVars` and `numClocks` are in **unary**;
  - `trans` is `encList encTransition`, in the order of the list;
  - `init` is in binary;
  - `final` uses `encFinsetNat`.

## Choices and their justification

1. **Unary `|Q|`, `|X|`, `|Z|`.** `Problem.size` counts `numStates`,
   `numVars` and `numClocks` with their values, as the paper's `|T|` counts
   `|Q|`. With a binary encoding, `size` could be exponential in the length
   of the encoding, and `size_le_enc` would fail. Unary is the encoding that
   matches the size measure. These numbers are the cardinalities of the sets
   `Q`, `X`, `Z`, which a listing of the sets would also write out.
2. **Binary everywhere else.** State names, variables, clocks, event types,
   attribute names, and the numerators and denominators of constants are in
   binary. `Problem.size` counts them by their binary length (`natSize`,
   `intSize`), and constants in timed automata are standardly given in
   binary.
3. **Transitions are a list.** `Δ` is `Problem.Instance.trans`, a `List`, so
   it is encoded in list order, duplicates included. The encoding is
   injective on `Instance` as a data type. Two instances that differ only in
   the order or multiplicity of transitions have the same semantics but
   different words. This is harmless: they are distinct elements of
   `Problem.Instance`.
4. **Ill-formed data are encoded too.** Every value of `Problem.Instance` has
   an encoding, including those that are not `WellFormed` (out-of-range
   states, variables or clocks, or zero denominators). Such instances are
   no-instances by `Problem.IsYes`. Bit strings that encode no instance are
   handled by the library's notion of decision: only words in the range of
   `enc` matter.
5. **Library encodings.** The encoding uses only the library's encodings
   (`encNat`, `encUnary`, `encIntBin`, `encList`, `enc_structure`,
   `enc_inductive`), so it is the standard framed format of cslib-frontier.
   The only new building block is `encFinsetNat`, which sorts the set and
   then applies `encList encNat`.
6. **Polynomial equivalence with `Problem.size`.** The bounds are linear and
   proved in full:
   - `(enc T).length ≤ 200 · (size T + 1)` (`enc_length_le` with
     `c = 200`, `d = 1`);
   - `size T ≤ (enc T).length` (`size_le_enc` with `c = 1`, `d = 1`).

   They come from linear bounds for each component, all in `Spec.lean`:
   - predicates: `|encPred P| ≤ 20 · |P|` and `|P| ≤ |encPred P|`;
   - clock conditions: the same constants for `encClockCond`;
   - finite sets: `|encFinsetNat s| ≤ 3 · Σ natSize` and
     `Σ natSize ≤ |encFinsetNat s|`;
   - transitions: `|encTransition τ| ≤ 40 · size τ` and
     `size τ ≤ |encTransition τ|`.

   Because the encoding and `Problem.size` are linearly equivalent, the
   polynomial bounds in `MainStatement` (space for membership, time for
   reductions) mean the same thing whether they are measured in the encoding
   length or in the paper's size `|T|` with binary numbers.
7. **Computability.** All the encoders and decoders are ordinary computable
   Lean definitions; `Finset.sort` is computable. The check script compiles
   `Spec.enc` and `Spec.dec`. As a sanity check, `#eval` gives the expected
   words, for example `encCmp gt = [true, true, true, true]` and
   `encPred top = [true, false, false]`. On a sample instance with two
   transitions, `Spec.enc` and `encInstance` give the same word, and
   `Spec.dec` recovers the instance.

## What changed from the previous statement, and why

The previous statement was rejected by the lint of the encoding
(`scripts/EncodingLint.lean`). The definitions `encPred_tokens` and
`encClockCond_tokens`, which `enc_inductive` generates, concatenate lists
(`++`). The lint of running time (`scripts/EncodingTimeLint.lean`) also flags
them, because their recursion makes two recursive calls on the same path.
The fault cannot be removed by keeping `enc_inductive` as the definition of
`Spec.enc`. It can be removed without changing the words of the encoding. So
the encoding is unchanged, and only the way it is computed is new:

* **The words are the same.** `Spec.enc T = Spec.encInstance T` for every `T`
  (theorem `Spec.enc_apply`, from `Spec.encB_eq`). All the previous
  definitions (`encCmp`, `encPred`, `encClockCond`, `encFinsetNat`,
  `encTransition`, `encInstance`) and the previous length bounds remain in
  the file. `enc_length_le` and `size_le_enc` are proved, as before, from
  `length_encInstance_le` and `size_le_length_encInstance`, with the same
  constants (`200, 1` and `1, 1`).
* **The encoder `Spec.encB`.** It writes the same tuple as `encInstance`, by
  hand:
  - `frameW` is the library's `frame` (`frameW_eq`, by `rfl`);
  - `encTransitionB n` writes the same tuple as `encTransition`;
  - `encPredB n` is `encList encPredTokenEncoding` applied to the token
    stream of the predicate, and `encClockCondB n` is the same for clock
    conditions.
  The token streams (prefix order, one token per node) are computed by
  `Coding.Budget.fix` with the steps `predTokStep` and `clockTokStep`. Each
  step makes one recursive call per child.
* **The budget.** The token streams are computed on the budget
  `sizeBudget T`, which is defined as `Problem.size` and passed down through
  `encTransitionB` to `encPredB` and `encClockCondB`. A predicate `P` has at
  most `Pred.size P` nodes, so the stream computation makes at most that
  many calls (`length_encPred_tokens_le_size`). Also
  `Pred.size τ.pred ≤ Transition.size τ ≤ Problem.size T` for every
  transition `τ` of `T`. So the budget suffices on every instance
  (`predTokStep_fixAux`, `encPredB_eq`, and the same for clock conditions).
  The value of `.getD []` when the budget runs out is never used.

  **About the linter.** `sizeBudget` is written `def sizeBudget : Instance → ℕ
  := Problem.size`, with no argument, rather than as `Problem.size T` inside
  `encB`. The two forms compute the same value.
  - The header of the lint of running time says that `Problem.size` is a
    count, and its source says that the computation of `Problem.size` is not
    traversed (`visitConst`).
  - An applied occurrence `Problem.size T` is first summarized by the lint's
    `.app` case, before that exemption is reached. The summary walks into
    `Pred.size` and `ClockCond.size`, whose two-call recursions it flags.
  - With the bare constant, the lint applies its stated rule: it unfolds
    `sizeBudget T` to `Problem.size T`, recognizes it as a count, and does
    not traverse its computation.

  `Problem.size` is computed by structural recursions over the instance, in
  time linear in the size of the instance (and of its binary numbers). No
  `Spec.Bound` theorem is used.
* **The decoder `Spec.dec`.** It is new: the encoding does more than write
  the instance down, so the statement gives
  `Spec.dec : List Bool → Option Problem.Instance` and proves
  `Spec.dec_enc : ∀ i, Spec.dec (Spec.enc i) = some i`. It reads the word in
  the order in which it was written:
  - `unframe` reads one framed word at the front and returns it with the rest
    (structural recursion on the word; `unframe_frame`).
  - `decNat` reads a binary number: `foldr Nat.bit 0`, the inverse of
    `Nat.bits` (`decNat_bits`). `decIntBin` reads the sign bit, then the
    absolute value. `decCmp` reads the five comparison tags.
  - Unary numbers are read as the length of their word.
  - `decList d` splits a concatenation of framed words and decodes each one
    with `d`. It is the inverse of `encList`. It is a `Budget.fix` recursion
    with budget `w.length + 1`, enough because every framed word has at least
    one bit (`decList_encList`).
  - `decFinset` is `decList` of binary numbers followed by `List.toFinset`,
    the inverse of `encFinsetNat` (by `Finset.sort_toFinset`).
  - `decPredTok` and `decClockTok` read one token by its sum tag.
    `parsePredStep` and `parseClockStep` rebuild the tree from the tokens in
    prefix order. They return the tree and the number of tokens it takes. The
    second child is read from `rest.drop k₁`, where `k₁` is the number of
    tokens of the first child. This is a `Budget.fix` recursion with the
    length of the word as budget, which suffices because there are at most as
    many tokens as bits (`parsePredStep_fixAux`, `decPred_encPred`, and the
    same for clock conditions).
  - `decTransition` and `Spec.dec` read the framed fields of the tuples
    `encTransition` and `encInstance`, in order.
  The decoder only has to invert the encoding on its image. On words that are
  not codes it may return `none` or any instance, since `dec_enc` is the only
  property that is stated.
* **Lint results.** `scripts/EncodingTimeLint.lean` reports no flag on
  either side. The only recursions are:
  - the budgeted recursions `encPredB` and `encClockCondB` (encoder), and
    `decList`, `decPred` and `decClockCond` (decoder);
  - the structural recursion `unframe` (decoder), which the linter accepts.
  `scripts/EncodingLint.lean` still flags the encoding, because it
  concatenates words (`++` and `List.flatMap` in `encB` and `frameW`), as the
  previous one did in `encPred_tokens` and `encClockCond_tokens`. The decoder
  is the second way of passing the check.
