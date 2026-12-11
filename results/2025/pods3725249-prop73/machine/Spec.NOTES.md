# Notes on `Spec.lean`

`Spec.lean` imports `Problem`, `Coding` (recursion on a budget, used by the decoder) and two
library modules: `Classes.Oracle.Counting`, which provides
`bitGraph`, `ComputableInPolyTimeWithOracle`, `SharpP` and `encNat`, and `Reduction.ManyOne`,
which provides `HardUnder`. It defines the encoding `Spec.enc` of the instances
`Problem.Instance = (Dn, Dx, α)` as bit strings, proves that the encoding is injective and that
its length is linear in `Problem.size` (in both directions), gives a decoder `Spec.dec` with the
proof `Spec.dec_enc` that it inverts the encoding, and states `MainStatement` in the form that was
prescribed.

## What changed from the previous statement

The previous statement (in `previous/`) was rejected by the lint of the encoding
(`scripts/EncodingLint.lean`). Its encoding uses concatenation (`++`), `List.flatMap` and
`Nat.bits`, which that lint does not accept as "only writing the instance down", and the
statement had no decoder.

**The encoding is unchanged**: `bitsCode`, `natCode`, `listCode`, `factCode`, `setCode`,
`encode`, `enc`, and the proofs of injectivity and of the two length bounds are as before, word
for word. The only changes are additions:

- the import of `Coding`;
- a decoder `Spec.dec : List Bool → Option Problem.Instance`, with the parsers it is built from
  (section "Decoding" of `Spec.lean`), described below;
- the theorem `Spec.dec_enc : ∀ i, Spec.dec (Spec.enc i) = some i`, with the lemmas it uses
  (section "Correctness of the decoder");
- a paragraph about the decoder in the module docstring.

`MainStatement` is unchanged. The fault could be removed without changing the encoding, so it
was kept: the check accepts an encoding that the first lint flags when the statement gives a
decoder, and the decoder passes the lint of running time (`scripts/EncodingTimeLint.lean`). That
lint reports no flag on the decoder, and none on the encoder either.

## The encoding

The encoding is built from self-delimiting codes. A code `e` is *prefix-injective*
(`PrefixInj e`) if `e a ++ s = e b ++ t` implies `a = b` and `s = t`. All the codes below
except `encode` itself are prefix-injective, so they can be concatenated without separators.

| Code | Definition | Length |
|---|---|---|
| `bitsCode w` (bit string) | each bit `b` becomes `true, b`; then a terminating `false` | `2·|w| + 1` |
| `natCode n` (natural number) | `bitsCode (Nat.bits n)`, i.e. the little-endian binary digits of `n` (the digits `encNat` uses), with no leading zero; `0` has no digits | `2·|digits₂ n| + 1` |
| `listCode e l` (list) | each element `a` becomes `true` followed by `e a`; then a terminating `false` | `Σ (|e a| + 1) + 1` |
| `factCode R(c₁,…,c_k)` | `natCode R ++ listCode natCode [c₁,…,c_k]` | |
| `setCode D` (finite set of facts) | `listCode bitsCode` of the list of codes `factCode f` for `f ∈ D`, sorted in increasing lexicographic order on `List Bool` (with `false < true`) | `Σ_{f∈D} (2·|factCode f| + 2) + 1` |
| `encode (Dn, Dx, α)` | `setCode Dn ++ setCode Dx ++ factCode α` | |

`Spec.enc` is `encode` bundled with its injectivity proof `encode_injective`.

### Choices

1. **Relation names and constants** are natural numbers in `Problem.lean`, and they are written
   in binary. The length of `natCode n` is within a constant factor of `bitLength n`, the
   measure that `Problem.size` uses: `bitLength n ≤ |natCode n| ≤ 3·bitLength n`.
2. **The arity is not written separately.** It is the length of the argument list, which
   `listCode` determines. This matches `Problem.lean`, where the arity of a symbol is read off
   from its argument list.
3. **Finite sets** (`Dn`, `Dx`) are quotient types, so a computable encoding needs a canonical
   order. The codes of the facts are sorted with Mathlib's lexicographic order on `List Bool`
   (`Finset.sort`). `factCode` is injective, so each fact gives a different code word, and the
   sorted list determines the set (`Finset.sort_toFinset`, then `Finset.image_injective`). Each
   code word is wrapped again by `bitsCode` inside the list. This doubles its length, but it
   makes the list code prefix-injective without using the structure of the fact codes.
4. **The three components** are concatenated in the order `Dn`, `Dx`, `α`. The two set codes
   are prefix-injective, and the code of `α` comes last.
5. **Invalid inputs are encoded too.** `enc` encodes every `Instance`, including those that
   violate `Problem.Valid` (for example `α ∉ Dn`, or `Dn` and `Dx` overlapping). The validity
   conditions are not built into the encoding. On such inputs `Problem.count` is `0`.
6. **The query `q` is not encoded.** It is the fixed part of the input (data complexity). For
   each `q` there is a separate problem `Problem.count q`.

### The decoder

A *parser* is a function `List Bool → Option (α × List Bool)`: it reads a code word at the front
of a bit string and returns the value it encodes and the rest of the string, or `none` when the
string does not start with a code word. `Reads p e` says that `p (e a ++ s) = some (a, s)` for
all `a` and `s`.

| Parser | Reads | How |
|---|---|---|
| `parseBits` | `bitsCode` | structural recursion on the list: `false` ends the string, `true, b` gives the bit `b` |
| `bitsToNat` | (inverse of `Nat.bits`) | structural recursion: `bitsToNat (b :: l) = Nat.bit b (bitsToNat l)` |
| `parseNat` | `natCode` | `parseBits`, then `bitsToNat` |
| `parseListStep`, `parseListB`, `parseList` | `listCode e`, given a parser of `e` | a recursion on a budget (`Coding.Budget.fix`); each call reads `false` (end of the list) or `true` followed by one element. `parseList p w` runs it with the budget `w.length` |
| `parseFact` | `factCode` | `parseNat`, then `parseList parseNat` |
| `parseSet` | `setCode` | `parseList parseBits` gives the list of fact codes; each is decoded by `parseFact` (the fact is kept, the rest of its string is ignored; codes that do not decode are dropped by `List.filterMap`), and the facts are gathered by `List.toFinset` |
| `dec` | `encode` | `parseSet`, `parseSet`, `parseFact`, then `some ⟨Dn, Dx, α⟩` if nothing is left over, `none` otherwise |

Choices for the decoder:

1. **Budget of the list parser.** Reading `listCode e l` makes `l.length + 1` calls, and each of
   them reads at least one bit, so the length of the input is a large enough budget
   (`listCode_length_ge`, `parseListB_raw`, `parseList_reads`). The budget is the length of the
   string still to be read when the list starts, which the time lint counts as a count.
2. **Strings that are not codes.** `dec` only has to invert `enc`. On other strings it returns
   `none` when a parser fails or when bits are left after `α`. Inside a set it does not check
   that the fact codes are sorted, have no repetitions, or are read without leftover bits; such
   strings can decode to an instance whose code is different. `dec` is therefore a left inverse of
   `enc` (`dec_enc`), not a recognizer of the codes.
3. **Correctness.** `dec_enc` follows from `Reads` for each parser: `parseBits_reads`,
   `parseNat_reads` (using `bitsToNat_bits : bitsToNat n.bits = n`, proved by `Nat.binaryRec'`),
   `parseList_reads`, `parseFact_reads`, and `parseSet_reads`. The last one uses that the codes
   in the list are exactly the codes `factCode f` of the facts `f ∈ D`.

### Size bounds (proved in `Spec.lean`)

- `|factCode f| ≤ 4·Fact.size f` and `Fact.size f ≤ |factCode f|`. These use
  `1 ≤ bitLength n` and the bounds of item 1.
- `|setCode D| ≤ 10·Σ_{f∈D} Fact.size f + 1` and `Σ_{f∈D} Fact.size f ≤ |setCode D|`.
- Hence `enc_length_le` holds with `c = 10, d = 1`: `|enc I| ≤ 10·(size I + 1)`. And
  `size_le_enc` holds with `c = 1, d = 1`: `size I ≤ |enc I| + 1`.

`enc` is a computable definition. It uses `Nat.bits`, `List.flatMap` and `Finset.sort`, and the
check script compiles it.

## The statement

`MainStatement` is the prescribed definition. Its meaning: for the single case `Case.single`,
there is a value `q : Problem.Param` (a CQ, tagged with that case) such that `Problem.count q`
is `#P`-hard. Every function in `#P`, under any encoding of its inputs, must be computable in
polynomial time by a machine with an oracle for the bit graph of `Problem.count q`, the
instances of `SVC_q^R` being encoded by `Spec.enc`. Outputs are encoded by `encNat`.

As explained in `Problem.NOTES.md`, the natural number `Problem.count q I = |Dn|!·Sh(Dn, ξ^R_{q,Dx}, α)`
determines the rational Shapley value `count / |Dn|!`, which the paper's `SVC_q^R` asks for, and
is determined by it. The conversion in each direction is one multiplication or division by
`|Dn|!`, which can be computed in polynomial time.
