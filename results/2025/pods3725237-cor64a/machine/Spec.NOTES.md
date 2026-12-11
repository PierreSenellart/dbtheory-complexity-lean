# Notes on `Spec.lean`

`Spec.lean` encodes the instances of `Problem` as bit strings (`Spec.enc`). It proves that
the code length and `Problem.size` are polynomially related, in fact linearly
(`Spec.enc_length_le`, `Spec.size_le_enc`). It then states Corollary 6.4, item 1, as
`MainStatement`:

```lean
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.PolyTimeHard @Cslib.Complexity.EXPSPACE Spec.enc {i | Problem.IsYes q i}
```

Because the encoding does more than write the instance down (see "Changes from the previous
statement"), `Spec.lean` also gives a decoder `Spec.dec` with `Spec.dec_enc : ∀ i, Spec.dec
(Spec.enc i) = some i`.

`MainStatement` says that for each `q : Problem.Param`, the yes-instances of `q` are
`EXPSPACE`-hard under polynomial-time many-one reductions (`Cslib.Complexity.PolyTimeReducible`),
with the target instances encoded by `Spec.enc`. `q = .crpq` is CRPQ minimization and
`q = .ucrpq` is UCRPQ minimization. In both, the input query has path-width at most 1; for a
UCRPQ, every disjunct does. `MainStatement` is stated and not proved.

## The encoding

The code is self-delimiting (prefix-free) and built from these pieces:

| Object | Code |
|---|---|
| Natural number `n` (`encNat`) | The binary digits of `n`, least significant first (Mathlib's `Nat.bits n`; `0` has no digits). Each digit `b` is written as `true, b`, and the code ends with `false`. Length: `2 · Nat.size n + 1 = 2 · natSize n − 1`. |
| List `[x₁, …, xₘ]` (`encList f`) | `true, f x₁, true, f x₂, …, true, f xₘ, false`. |
| Regular expression (`encRegex`) | Prefix (Polish) notation with a 3-bit tag per node: `0` ↦ `000`, `ε` ↦ `001`, letter `a` ↦ `010` followed by `encNat a`, `r + s` ↦ `011` then the codes of `r` and `s`, `r · s` ↦ `100` then the codes of `r` and `s`, `r*` ↦ `101` then the code of `r`. |
| Atom `(x, r, y)` (`encAtom`) | `encNat x`, then `encRegex r`, then `encNat y`. |
| CRPQ `γ` (`encCRPQ`) | The list code of the output variables (each as `encNat`), followed by the list code of the atoms (each as `encAtom`). |
| Instance `(A, Γ, k)` (`encode`, `enc`) | The list code of the letters of `A` **in increasing order** (`Finset.sort`), each as `encNat`; then the list code of the disjuncts of `Γ`, each as `encCRPQ`; then `encNat k`. |

### Choices

1. **Binary numbers.** Letters, variables and the bound `k` are written in binary, matching
   `Problem.natSize` (binary length plus one). Each bit gets a `true` marker and the number
   ends with `false`, so its code is self-delimiting at a constant-factor overhead. Digits come
   least significant first, as in `Nat.bits`. Leading zeros never occur, so the code is
   injective (`Spec.bits_injective`, through the left inverse `Spec.ofBits`).
2. **Lists by continuation markers.** A list is written without a length prefix: a `true` bit
   comes before each element and a `false` bit ends the list. This applies to the alphabet,
   the disjuncts, the output tuples and the atom lists.
3. **Alphabet as a sorted list.** `Problem.Instance.alphabet` is a `Finset ℕ`, an unordered
   set. To make the code a computable function of the set, the letters are listed in increasing
   order with `Finset.sort (· ≤ ·)`, which is computable (merge sort). Distinct sets give
   distinct sorted lists (`Finset.sort_toFinset`).
4. **Regular expressions as syntax trees.** The code follows the syntax tree of Mathlib's
   `RegularExpression ℕ` exactly, so syntactically different expressions with the same language
   get different codes. This matches `Problem.regexSize`, which counts syntax-tree nodes. The
   six constructors use six of the eight 3-bit tags; `110` and `111` are unused.
5. **Everything encoded, even invalid inputs.** `enc` is defined on every
   `Problem.Instance`, including those that `Problem.IsYes` rejects because they violate the
   input conditions (letters outside the alphabet, path-width above 1, mixed arities, or not
   exactly one disjunct for the CRPQ problem). Such instances are ordinary no-instances, as
   `Problem.NOTES.md` describes. The encoding does not filter them out.
6. **Both problems use the same encoding.** The two values of `Problem.Param` share the instance
   type, so a single `Spec.enc` serves both. For `q = .crpq`, the input CRPQ is the
   one-element list of disjuncts.
7. **Injectivity through prefix-freeness.** `Spec.PrefixFree f` states that
   `f x ++ r = f y ++ s` implies `x = y` and `r = s`. The property holds for single bits and
   is preserved by the list code (`PrefixFree.list`), by concatenation of pairs
   (`PrefixFree.pair`), and by precomposition with an injective map (`PrefixFree.comp`). The
   regular-expression code is shown prefix-free by structural induction. Injectivity of `enc`
   follows (`PrefixFree.injective`).
8. **Computability.** `enc` is built only from structural recursion, `List` operations,
   `Nat.bits` and `Finset.sort`, all of which are compiled. `scripts/CheckSpec.lean` checks this
   by compiling a definition that calls it.

## The decoder

`Spec.dec : List Bool → Option Problem.Instance` reads an instance from the start of a word.
It is built from parsers, `Spec.Parser α := List Bool → Coding.Budget (α × ℕ)`. Each parser
returns the value it read and the number of bits it read. A parser that follows another one is
applied to `l.drop n`, where `n` is that number.

| Parser | Reads |
|---|---|
| `parseBit` | one bit |
| `parseList p` | a list code: on `false` the empty list (1 bit); on `true`, an element read by `p`, then the rest of the list read by a recursive call |
| `parseNat` | `parseList parseBit`, then the digits are turned into a number by `Spec.ofBits` (the left inverse of `Nat.bits`, by structural recursion) |
| `parseRegex` | a 3-bit tag, then the children: `parseNat` for a letter, recursive calls for `+`, `·` and `*`; the unused tags `110`, `111` and a word that is too short fail |
| `parseAtom` | `parseNat`, `parseRegex`, `parseNat` in sequence |
| `parseCRPQ` | `parseList parseNat` (outputs), then `parseList parseAtom` (atoms) |
| `parseInstance` | `parseList parseNat` (letters), `parseList parseCRPQ` (disjuncts), `parseNat` (bound). The letters are turned back into a set with `List.toFinset` |

`Spec.dec w` runs `parseInstance w` with `Coding.Budget.run` and a budget of `w.length`, and
keeps the value, dropping the number of bits read.

### Choices

1. **Recursion on a budget.** The two recursive parsers (`parseList` and `parseRegex`) call
   themselves on a suffix of the word whose length depends on what an earlier call read. The
   time linter does not accept that recursion by itself, so both are written with
   `Coding.Budget.fix`. Each call spends one unit of a budget that all parsers share.
2. **The budget is the length of the word.** Each call of `parseList` reads its own marker bit,
   and each call of `parseRegex` reads its own 3-bit tag, so a code has no more calls than
   bits. The budget `w.length` is a count for the linter (`List.length`), and no `Spec.Bound`
   theorem is needed.
3. **Parsers return the number of bits they read, not the rest of the word.** The time linter
   rejects a recursive call whose argument is built from the result of an earlier call. It
   accepts `l.drop n` for an `n` taken from that result. So the next parser gets
   `l.drop n`.
4. **Partial decoding.** On a word that is not a code, `dec` may return `none`, or the instance
   coded by a prefix of the word, because bits after the code are ignored. Only
   `dec (enc i) = some i` is required and proved.

### Correctness

`Spec.Parses P f` says that `P` inverts `f`. On a word `f x ++ rest`, given a budget `n` of at
least `(f x).length`, it returns `x` and `(f x).length`, and at least `n - (f x).length` of the
budget is left. This is proved for every parser (`parses_bit`, `parses_list`, `parses_nat`,
`parses_regex`, `parses_atom`, `parses_crpq`). The two recursive parsers are handled by
induction on the value, through `Coding.Budget.fixAux` with any depth at least the length of
the code. `parseInstance_encode` and `dec_enc` follow, using `Finset.sort_toFinset` for the
alphabet.

## Changes from the previous statement

The previous statement (`previous/`) was rejected because the encoding lint
(`scripts/EncodingLint.lean`) flagged `HAppend.hAppend` (concatenation) in `encAtom`,
`encCRPQ`, `encList`, `encRegex` and `encode`, and `Nat.bits` in `encList`. It also gave no
decoder.

* **The encoding is unchanged.** `Spec.enc` and all its parts are what the previous statement
  defined, as are the size bounds and their proofs. Concatenation cannot be avoided for
  regular expressions. A regular expression is a tree, and none of the library encodings that
  the lint accepts (numbers, pairs, sums, lists, options, finite types) codes a type that is
  recursive. So no encoding of `RegularExpression ℕ` passes the lint, and the statement gives
  a decoder instead.
* **Added:** `import Coding`; the parsers listed above; `Spec.dec`; the correctness lemmas;
  `Spec.dec_enc`; and a paragraph on the decoder in the module docstring. The time linter
  (`scripts/EncodingTimeLint.lean`) does not flag the decoder, which is the side that a
  hardness statement needs (`scripts/lint-sides`).

## Size bounds

With `Problem.size` as defined in `Problem.lean`, the following hold for every instance `I`:

* `(enc I).length ≤ 3 · (size I + 1)` (`enc_length_le`, with `c = 3`, `d = 1`). Per component:
  `|encNat n| + 1 = 2 · natSize n`, `|encRegex r| ≤ 3 · regexSize r`, and
  `|encCRPQ γ| + 1 ≤ 3 · crpqSize γ`. The list overhead of one bit per element is absorbed
  because every element has size at least 1.
* `size I ≤ (enc I).length` (`size_le_enc`, with `c = 1`, `d = 1`). Each size component is at
  most the length of the corresponding code: `natSize n ≤ |encNat n|`,
  `regexSize r ≤ |encRegex r|`, and `crpqSize γ ≤ |encCRPQ γ|`.

To compare the sum of `natSize` over the `Finset` alphabet with the sum over the sorted list,
the proof uses the fact that the sorted list is a permutation of `Finset.toList`
(`Spec.sum_sortedAlphabet`).

## Statement

* The complexity class is `Cslib.Complexity.EXPSPACE`, the union over `k` of
  `DSPACE (2 ^ n ^ k)`, and the reductions are `Cslib.Complexity.PolyTimeHard`, i.e.
  polynomial-time many-one reductions. These are the paper's "ExpSpace-hard … under
  polynomial-time reductions".
* `MainStatement` quantifies over both values of `q`, so it asserts hardness of both the CRPQ
  and the UCRPQ minimization problems.
* The path-width restriction is not part of `Spec`. It sits in `Problem.IsYes` (through
  `Problem.InputOK`), so each problem in `MainStatement` is already the restricted one.
