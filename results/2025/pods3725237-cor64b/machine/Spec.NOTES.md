# Notes on `Spec.lean`

`Spec.lean` encodes the instances of `Problem.Instance` as bit strings (`Spec.enc`). It proves
that the encoding length and `Problem.size` are polynomially related, in both directions
(`Spec.enc_length_le`, `Spec.size_le_enc`). It then states Corollary 6.4 (2) as

```lean
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.PSPACEHard Spec.enc {i | Problem.IsYes q i}
```

that is, for both values of the fixed part (`Problem.Param.crpq` and `Problem.Param.ucrpq`), the
minimization problem restricted to forest-shaped input queries is `PSPACE`-hard under
polynomial-time many-one reductions (`Cslib.Complexity.PolyTimeHard @PSPACE`). This is with
respect to `Spec.enc`. `MainStatement` is neither proved nor assumed.

## What changed from the previous statement

The previous statement was rejected by the lint of the encoding (`scripts/EncodingLint.lean`).
It flagged one thing: the `++` in `Spec.encRegex_tokens`, the preorder token stream that
`enc_inductive` generates for regular expressions. Appending the token lists of the two
subexpressions of `plus`/`comp` is a concatenation, which that lint does not accept.

**The encoding is unchanged.** `Spec.enc` and every codec under it are exactly as before, and so
are the proofs of `enc_length_le` and `size_le_enc`. The statement now passes the check the second
way: it adds a computable decoder `Spec.dec : List Bool → Option Problem.Instance` with
`Spec.dec_enc : ∀ i, Spec.dec (Spec.enc i) = some i`. The check script lints the running time of
the decoder (`scripts/lint-sides` is `dec`, the side needed for a hardness statement).

The lint of running time (`scripts/EncodingTimeLint.lean`) raises no flag on the decoder. It
accepts the three recursions of the decoder as structural (`RECOK` for `Spec.Dec.ofBitsL`,
`Spec.Dec.takeFrame`, and `Spec.Dec.splitFrames`), and it accepts the step of the one fold
(`Spec.Dec.step`). The decoder needs no `Coding.Budget.fix` and no `Spec.Bound` theorem. The
lint does flag the encoder side (the two-call structural recursions `Regex.ofRE`, `Regex.toRE`,
and `encRegex_tokens`). That side is not required for a hardness statement, and the check does
not look at it.

I renamed nothing and removed nothing from the previous file. The only additions are the
decoder section (namespace `Spec.Dec`, `Spec.dec`, `Spec.dec_enc`) and a paragraph in the module
docstring.

## The decoder

`Spec.dec` mirrors the encoding layer by layer. Its building blocks are:

- **`Dec.ofBitsL`** reads a bit string as a binary number, least significant bit first:
  `ofBitsL [] = 0` and `ofBitsL (b :: bs) = Nat.bit b (ofBitsL bs)`. It inverts `encNat`
  (`ofBitsL n.bits = n`). It does not reject non-canonical strings (trailing zeros); every bit
  string reads as some number.
- **`Dec.takeFrame`** reads the frame at the start of a word and returns its contents with the rest
  of the word: `takeFrame (frame x ++ w) = some (x, w)`. It fails on a word that does not start
  with a complete frame.
- **`Dec.splitFrames`** splits a whole word into the contents of its successive frames:
  `splitFrames (encList e l) = some (l.map e)`. It fails if the word is not a concatenation of
  frames. It is a single structural recursion over the bits. A `false` bit starts a new (empty)
  current frame, and a pair `true, b` puts `b` in front of the current frame.
- **Regular expressions (`Dec.decRE`).** The code is `encList` of the token stream. So the word is
  first split into the framed token words. Each token word is read by `Dec.decTok` into a token
  of `Dec.Tok`, a type with the six constructors `zero`, `epsilon`, `char a`, `plus`, `comp`,
  `star`. A token word is read by its tag prefix (`0`, `10`, `110`+binary letter, `1110`,
  `11110`, `11111`, as in the table below). The token list is a preorder (Polish) stream, so it
  is read from its end with `List.foldr` and a stack (`Dec.step`):
  - a leaf (`zero`, `epsilon`, `char a`) pushes itself;
  - `star` pops one expression;
  - `plus` and `comp` pop two expressions, with the top one as the left operand.

  The decoder succeeds when exactly one expression is left. The stack holds Mathlib's
  `RegularExpression ℕ` directly, so the decoder does not go through the mirror type. The
  correctness lemma (`Dec.foldr_tokens`) is proved by induction on the expression.
- **Atoms (`Dec.decAtom`):** take the frame of the source, then the frame of the regular
  expression, and read the rest as the target.
- **CRPQs (`Dec.decCRPQ`):** take the frame of the output list and split it into frames of
  numbers. Then split the rest into framed atoms and decode each one (`List.mapM`).
- **Instances (`Spec.dec`):** take the frame of the alphabet, then the frame of the query, and read
  the rest as `k`. The alphabet's frames are read as numbers, and the resulting list is turned
  into a `Finset` with `List.toFinset`. The query's frames are decoded as CRPQs.

The decoder is a left inverse of the encoder on codes, which is all that `dec_enc` asks. It
does not check that the input is a canonical code. Some words that are not codes still decode to
an instance: for example, letters in non-increasing order, repeated letters, or numbers with
trailing zero bits. Every definition is computable, and `#eval` round-trips sample instances.

## The encoding

The library's standard codecs are used throughout (from
`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings`). This is what the operator's
manual ("Choose a model") recommends: "Reuse `encBits`, `encBool`, binary `encNat`, unary
`encUnary`, `encPair` and `encList` before defining another representation." The building blocks
are:

- **Framing.** `frame w` writes each bit `b` of `w` as `true, b` and ends with `false`. It has
  length `2|w| + 1` and is self-delimiting.
- **Natural numbers.** `encNat n = n.bits` is the binary representation of `n`, least significant
  bit first, with no leading zeros. So `encNat 0 = []` and `|encNat n| = Nat.size n`. This covers
  letters, variables and the bound `k`, so `k` is in binary, as in `Problem.size`.
- **Lists.** `encList e l` is the concatenation of `frame (e x)` over the elements `x` of `l`.
- **Records.** `enc_structure` encodes a record as the right-nested tuple
  `encPair e₁ (encPair e₂ … eₙ)` of its fields, in declaration order. `encPair e₁ e₂ (a, b)` is
  `frame (e₁ a) ++ e₂ b`, so every field except the last is framed.

The encodings of the problem's types:

| Type | Encoding | Layout |
|---|---|---|
| `RegularExpression ℕ` | `Spec.encRE` | `encRegex` applied to the mirror `Spec.Regex` (see below) |
| `Problem.Atom` | `Spec.encAtom` (`enc_structure`) | `frame (encNat src) ++ frame (encRE lang) ++ encNat tgt` |
| `Problem.CRPQ` | `Spec.encCRPQ` (`enc_structure`) | `frame (encList encNat out) ++ encList encAtom atoms` |
| `Finset ℕ` (alphabet) | `Spec.encAlphabet` | `encList encNat` of the elements sorted in increasing order |
| `Problem.Instance` | `Spec.encInstance` (`enc_structure`) | `frame (encAlphabet alphabet) ++ frame (encList encCRPQ query) ++ encNat k` |

`Spec.enc` is `Spec.encInstance`. It is computable; the check script compiles it, and `#eval`
runs it.

### Regular expressions

`Spec.Regex` mirrors Mathlib's `RegularExpression ℕ`. It has the same six constructors (`zero`,
`epsilon`, `char a`, `plus`, `comp`, `star`) in the same order. `Spec.regexEquiv` is the
bijection between the two types, given by structural recursion both ways (`Regex.ofRE`,
`Regex.toRE`). `Spec.encRE = encOfEquiv regexEquiv encRegex`.

The mirror type is needed because the library's `enc_inductive` command fails when applied to
Mathlib's `RegularExpression` directly. Its generated proofs do not close: Mathlib writes `zero`,
`epsilon`, `plus` and `comp` with the notations `0`, `1`, `+` and `*`, and the generated `simp`
calls stop on them. On the mirror type, the command succeeds.

`encRegex` is generated by `enc_inductive`. It writes the expression tree in preorder as a stream
of tokens, and frames each token. A token is the constructor tag followed by the token's scalar
data:

| Constructor | Tag |
|---|---|
| `zero` | `0` |
| `epsilon` | `10` |
| `char a` | `110` followed by `encNat a` |
| `plus` | `1110` |
| `comp` | `11110` |
| `star` | `11111` |

The subtrees follow their parent token in order and are not framed again. The token lengths are
3 (`zero`), 5 (`epsilon`), `2·|bits a| + 7` (`char a`), 9 (`plus`), 11 (`comp`) and 11 (`star`).

## Choices

1. **Alphabet as a sorted list.** A `Finset ℕ` has no canonical order, so the encoding uses the
   list `A.sort (· ≤ ·)`. It has no repetitions, and it determines `A` (`Finset.sort_toFinset`),
   so the encoding is injective on alphabets. The sum of the letter lengths over this list
   equals the sum `∑ a ∈ A, bits a` in `Problem.size`.
2. **Lists keep their order and repetitions.** The output tuple of a CRPQ, its list of atoms,
   and the list of disjuncts of the query are all encoded exactly as given, with order and
   repetitions. `Problem.Instance` distinguishes these lists, and an embedding must be injective
   on them.
3. **No well-formedness checks in the encoding.** Every value of `Problem.Instance` has a code.
   This includes values that `Problem.IsYes` rejects: a CRPQ instance whose query does not have
   exactly one disjunct, letters outside the alphabet, mismatched arities, and queries that are
   not forest-shaped. Not every bit string is a code. This is allowed, because the definition of
   hardness only needs an embedding `Problem.Instance ↪ List Bool`.
4. **One encoding for both problems.** The fixed part `q` is not encoded. Both problems share the
   instance type and the encoding; they differ only in the set `{i | Problem.IsYes q i}`.
5. **Binary numbers.** Letters, variables and `k` are in binary, matching `Problem.bits` in
   `Problem.size`. The paper (footnote 1) says that unary or binary `k` does not matter.

## Size bounds

Both bounds are linear (`d = 1`), and the proofs are complete:

- `enc_length_le` holds with `c = 198`. The bounds go up component by component:
  - each framed number is at most `3 · bits n` long;
  - each regular expression code is at most `11 · regSize` long;
  - each framed atom is at most `49 · atomSize` long;
  - each framed CRPQ is at most `99 · crpqSize` long.
- `size_le_enc` holds with `c = 3`. Each component's size is at most the length of its framed
  code: `bits n ≤ 2·|encNat n| + 1`, `regSize r ≤ |encRE r|`, and so on. This gives
  `Problem.size i ≤ 2·|enc i| + 1`.
