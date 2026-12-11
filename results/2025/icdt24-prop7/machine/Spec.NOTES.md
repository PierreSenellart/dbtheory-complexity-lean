# Notes on `Spec.lean`

`Spec.lean` fixes a bit-string encoding `Spec.enc` of the instances of `Problem.lean`, proves
that it is polynomially (in fact linearly) related to `Problem.size`, and states Proposition 7
of the paper as

```lean
def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}
```

It also gives a computable decoder `Spec.dec : List Bool → Option Problem.Instance` with
`Spec.dec_enc : ∀ i, Spec.dec (Spec.enc i) = some i`.

`Cslib.Complexity.NPHard encB B` (cslib-frontier,
`CslibFrontier/Computability/Complexity/Reduction.lean`) means: every problem in `NP`, with
any encoding of its instances, reduces to `B` by a polynomial-time many-one reduction (a map
computable in polynomial time by a multitape Turing machine with respect to the two
encodings), here with `encB = Spec.enc`. `MainStatement` is stated and not proved.

## The encoding

All the building blocks are the standard encodings of cslib-frontier
(`Turing.MultiTapeTM`, `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings`):

* `encNat n = n.bits`: little-endian binary digits of `n` (`0` is the empty word);
* `frame w`: each bit `b` of `w` becomes `true, b`, followed by a terminating `false`
  (so `|frame w| = 2|w| + 1`);
* `encPair e₁ e₂ (x, y) = frame (e₁ x) ++ e₂ y`;
* `encList e [x₁, …, xₙ] = frame (e x₁) ++ … ++ frame (e xₙ)`.

The encoding of an instance is built in three layers.

1. **Trees → token lists** (`Spec.flat`, `Spec.flatList`). A tree is flattened into the
   list of its nodes in preorder (node, then its children from left to right), each node
   represented by the token `(label, number of children) : ℕ × ℕ`. This list determines the
   tree: `Spec.flat_append_inj` proves that it is uniquely readable (prefix-free), hence
   `Spec.flat_injective`.
2. **Tokens and trees → bits.** A token is encoded with `Spec.encToken = encPair encNat
   encNat` (framed binary label, then binary arity); a tree with
   `Spec.encTree t = encList encToken (flat t)`.
3. **Instances → bits.** An instance (a list of example pairs `(tᵢ, t⋆ᵢ)`) is encoded with
   `Spec.enc = encList (encPair encTree encTree)`: each pair is the framed encoding of
   the source tree followed by the encoding of the target tree, and each pair is framed.

Injectivity follows from the injectivity of `flat` and of the library combinators.
`Spec.enc` is computable (it is compiled by `scripts/CheckSpec.lean`).

## Choices

* **Reuse of library encodings.** Natural numbers, pairs and lists use the library's
  `encNat`, `encPair` and `encList`, as the cslib-frontier manual recommends, rather than
  new representations. Trees are nested inductives (`List (OTree α)` inside `OTree α`),
  which the library's `enc_inductive`/`derive_encoding` do not support; hence the explicit
  flattening of layer 1.
* **Preorder with arities rather than nested framing.** Encoding a tree recursively as
  `frame` of the encodings of its children would double the length at every level of depth,
  giving an encoding exponential in the depth. The preorder token list has constant framing
  depth (four nested frames in total), so its length is linear in the size of the tree.
* **Labels in binary.** Labels are natural numbers written in binary (`encNat`), matching
  `Problem.size`, which counts the bit length of every label. A unary encoding would not be
  polynomially related to `Problem.size`.
* **Arities in binary.** The number of children of a node is also written with `encNat`.
  It is at most the number of nodes, so it costs no more than one bit per child.
* **Binary-tree restriction not built into the encoding.** The encoding covers every
  instance of `Problem.Instance`, including those with non-binary example trees (which are
  no-instances by `Problem.IsYes`, see `Problem.NOTES.md`, choice 1). Nothing in the encoding
  depends on `s = 3` and `r = 2`, which are constants and not part of the input.
* **Order of examples.** Instances are lists, so the encoding records the order of the
  example pairs (and repeated pairs); this follows `Problem.Instance`.

## Size bounds

With `‖t‖ = t.size bitLength` the size of a tree as in `Problem.size`:

* `Spec.length_encList_flat_le`: `|encTree t| + 2 ≤ 8‖t‖`; it uses
  `|encNat a| ≤ bitLength a` and `|encNat k| ≤ k` for the arity `k`, which is at most the
  number of children, each of size at least `1`.
* `Spec.size_le_length_encList_flat`: `‖t‖ ≤ |encTree t|`, using
  `bitLength a ≤ |encNat a| + 1` (the `+ 1` covers the label `0`, encoded by the empty word
  but of bit length `1`).
* For instances: `Spec.length_enc_le_size`: `|enc I| ≤ 32 · Problem.size I`, and
  `Spec.size_le_length_enc`: `Problem.size I ≤ |enc I|`.

Hence the required bounds `Spec.enc_length_le` (with `c = 32`, `d = 1`) and
`Spec.size_le_enc` (with `c = 1`, `d = 1`).

## Changes from the previous statement

The previous statement was rejected by the lint of the encoding
(`scripts/EncodingLint.lean`): `Spec.flat` concatenates lists (`++`) and writes the number of
children `cs.length`, so the encoding does more than write the instance down.

**The encoding is unchanged.** The concatenation in `flat` is what makes the tree
encoding linear in size (see "Preorder with arities" above). A nested encoding that only
writes the tree down would be exponential in the depth. Including the arity is what makes the
flat token list uniquely readable. So the fault cannot be removed without giving up a
polynomial-size encoding of trees. `Spec.enc`, `Spec.encTree`, `Spec.encToken`, `Spec.flat`,
`Spec.flatList` and the size bounds are word for word those of the previous statement.

**What was added** is a decoder `Spec.dec` with the proof `Spec.dec_enc`. Since the
statement is a hardness statement, the lint of running time
(`scripts/EncodingTimeLint.lean`) checks the decoder only. It reports no flag on it. Beyond
the decoder, the only other changes are two more imports
(`…Encodings.Nat.WordsRoundTrip` for `ofBits_bits`, and `Coding`) and one sentence in the
module docstring.

## The decoder

It inverts the three layers of the encoding:

* `Spec.splitFrame w`: the framed word at the start of `w`, with what follows it (`none` if
  `w` does not start with a framed word). It is the inverse of `frame` followed by an
  arbitrary word (`Spec.splitFrame_frame_append`). It is a structural recursion on the word,
  which the linter accepts as it is.
* `Spec.frames w`: the list of framed words whose concatenation is `w`, the inverse of
  `encList` (`Spec.frames_encList`). It reads framed words with `splitFrame` and stops
  when none can be read. The loop is `Coding.Budget.fix Spec.framesStep`, started with the
  budget `w.length + 1`, which counts as an input length. Every call except the last reads
  at least one bit, so this budget suffices (`Spec.fixAux_framesStep`).
* `Spec.natOfBits w = w.foldr Nat.bit 0` reads a binary number (the inverse of `encNat`,
  `Spec.natOfBits_bits`). `Spec.decToken` reads a token `(label, number of children)`
  (`Spec.decToken_encToken`).
* `Spec.parseStep` is a recursive-descent reader of a preorder token list. On `(k, ts)` it
  reads `k` trees from the start of `ts` and returns them with the number of tokens read. To
  read a tree with `m` children, it reads the `m` children from the tokens that follow, then
  reads the remaining `k - 1` trees from `ts.drop n₁`, where `n₁` is the number of tokens
  the children took. The rest is passed on as `drop` of a count that the first call returns,
  not as a list the call returns. That is the form the linter accepts for a parser. The
  recursion is `Coding.Budget.fix Spec.parseStep`. Reading a list of trees with `N` nodes
  in total makes exactly `2N + 1` calls (`Spec.fixAux_parseStep`), so `Spec.decTree`
  starts it with the budget `2 * toks.length + 1`, where `toks` is the token list.
* `Spec.decTree` reads the framed tokens of a tree and parses them as exactly one tree
  (`Spec.decTree_encTree`). `Spec.decPair` reads a framed source tree followed by a target
  tree (`Spec.decPair_encPair`). `Spec.dec` reads the framed example pairs (`Spec.dec_enc`).

Choices in the decoder:

* **Only the codes of instances are required to decode correctly.** On a word that is not a
  code, `Spec.dec` returns `none` or some instance. For example, `frames` stops at the first
  place where no framed word can be read, and `parseStep` ignores tokens left over after the
  tree. `Spec.dec_enc` is the only property the statement asks for.
* **Own helpers instead of the library's `unframe`/`dropFrame`/`ofBits`.** The time linter
  accepts only the library functions it knows, so the decoder defines `splitFrame` and
  `natOfBits` itself. `natOfBits` is definitionally the library's `ofBits`.
* **Budgets.** The budgets (`w.length + 1` and `2 * toks.length + 1`) are input lengths or
  sums and products of them, so the linter recognizes them as counts. No theorem in
  `Spec.Bound` is needed.
