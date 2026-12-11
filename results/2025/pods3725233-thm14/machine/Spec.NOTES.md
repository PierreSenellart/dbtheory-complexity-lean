# Notes on `Spec.lean`

`Spec.lean` encodes the instances of `Problem` (the decision version of the normal bound
`DC[N_n]`, see `Problem.NOTES.md`) as bit strings, proves that the encoding length and
`Problem.size` are polynomially related in both directions, and states Theorem 1.4 of the paper
as

    def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}

`Cslib.Complexity.NPHard encB B` (cslib-frontier, `CslibFrontier/Computability/Complexity/Reduction.lean`)
says that every problem in `NP`, under any encoding of its instances, has a polynomial-time
many-one reduction (multi-tape Turing machines, with respect to the encodings) to `B` under `encB`.
The set `B` is the set of yes-instances `Problem.IsYes`, so `MainStatement` says that
deciding `B ≤ DC[N_n]` is NP-hard.

## What changed from the previous statement

The previous statement was rejected by the lint of the encoding (`scripts/EncodingLint.lean`).
Its encoding writes each set `X ⊆ Fin n` as a characteristic vector, using the membership test
`decide (i ∈ X)`. The lint does not accept that test as a step that just writes the instance
down. It also counts the index `i` and the underlying multiset of `X` as parts of the instance
that are never written out. The flags come from the characteristic-vector representation
itself, so no other way of defining `Spec.charVec` can remove them without changing the words
it produces.

**The encoding is unchanged.** `Spec.enc` and all the definitions and proofs of the previous
statement are kept as they were. Instead, the statement now adds a decoder:

    def Spec.dec : List Bool → Option Problem.Instance
    theorem Spec.dec_enc : ∀ i : Problem.Instance, Spec.dec (Spec.enc i) = some i

For a hardness statement, `scripts/check.sh` runs the lint of running time
(`scripts/EncodingTimeLint.lean`) on the decoder. That lint flags nothing in `Spec.dec`.
It accepts the decoder's helper recursions as follows:

- `Spec.splitFrame` and `Spec.natOfBits`: structural recursions;
- `Spec.framesB`: a recursion on a budget (`Coding.Budget.fix`);
- `Spec.frames`: starts that recursion with `Coding.Budget.run … (w.length + 1)`, and the
  length of the input word plus one is a count.

No `Spec.Bound` certificate was needed. `Coding.lean` is imported for the budgeted recursion.

The encoder side of the time lint reports one item (`Spec.dcRaw` gets the argument `I.n`, which
it does not recognize as a count). For a hardness statement the check does not use that side
(`scripts/lint-sides` is `dec`), and the encoder was not changed.

## The decoder

`Spec.dec w` reverses each step of the encoding:

1. **Framed components.** `Spec.splitFrame w` returns the framed word at the start of `w` and
   the rest. It reads pairs `true, b` until it finds a terminating `false`, and returns `none`
   if the word is not of that form. It is a structural recursion on the word. Three calls
   split `w` into the unary word `nw` for `n`, the word `dcw` for the list of constraints, the
   word `aw` for `bNum`, and the remaining word `bw` for `bDen`.
2. **`n`.** The decoder checks that `nw` contains only `true` (`nw.all id`) and takes
   `n = nw.length`.
3. **The list of constraints** (`Spec.decInst`).
   - `Spec.frames dcw` splits `dcw` into its framed elements. It is the recursion `Spec.framesB`
     on a budget: every call removes one framed word, which is at least one bit, from a
     nonempty word, so `|dcw| + 1` calls are enough. `Spec.frames_flatMap` proves that this
     budget suffices on every concatenation of framed words.
   - Each element is decoded by `Spec.decDC n` (via `List.mapM`). That function splits off the
     framed vectors of `X` and `Y` and the framed `cNum`, leaving `cDen`. It checks that both
     vectors have length `n`. It reads each vector back as the set of its `true` positions
     (`Spec.setOfVec`, a filter of `Finset.univ : Finset (Fin n)`), and each number as the
     value of its binary expansion (`Spec.natOfBits`, least significant bit first, a structural
     recursion with `Nat.bit`).
4. **Threshold.** `bNum = natOfBits aw` and `bDen = natOfBits bw`.

The decoder returns `none` on the malformed words that it detects, namely:

- a missing frame terminator;
- a unary component with a `false` in it;
- a characteristic vector of the wrong length.

It does not check that a binary expansion has no trailing `false` (no most significant zero
bit), or that nothing follows the last component of a constraint. Such words are not codes.
On them the decoder returns some instance or `none`. `Spec.dec_enc` only concerns codes.

`Spec.dec_enc` is proved from:

- `Spec.splitFrame_frame_append`: `splitFrame (frame u ++ v) = some (u, v)`;
- `Spec.frames_flatMap`: `frames (l.flatMap frame) = some l`;
- `Spec.setOfVec_charVec`;
- `Spec.natOfBits_bits`;
- `Spec.decDC_enc`.

`#print axioms Spec.dec_enc` lists only `propext`, `Classical.choice`, `Quot.sound`.

## The encoding

`Spec.enc` is the composition of two maps.

1. **`Spec.toRaw : Problem.Instance → Spec.Raw`** maps an instance to plain, non-dependent
   data:
   `Raw = ℕ × List RawDC × ℕ × ℕ`, i.e. `(n, constraints, bNum, bDen)`, where each degree
   constraint `(X, Y, cNum, cDen)` becomes `RawDC = List Bool × List Bool × ℕ × ℕ`,
   `(charVec X, charVec Y, cNum, cDen)`.
   `charVec X` is the characteristic vector of `X ⊆ Fin n`: the list of length `n` whose
   `i`-th entry is `decide (i ∈ X)`.
   The map is injective (`Spec.toRaw_injective`): `n` is stored, so `X` and `Y` can be
   recovered from their characteristic vectors (`Spec.charVec_injective`), and the order and
   repetitions of the constraint list are preserved.

2. **`Spec.encRaw : Raw ↪ List Bool`** is built only from the library's encodings in
   `Turing.MultiTapeTM`:

       encRaw   = encPair encUnary (encPair (encList encRawDC) (encPair encNat encNat))
       encRawDC = encPair encBits (encPair encBits (encPair encNat encNat))

   - `encUnary n` is `n` copies of `true`;
   - `encBits` is a list of Booleans as itself (used for the characteristic vectors);
   - `encNat m` is the binary expansion of `m`, least significant bit first (`Nat.bits`,
     so `0` is the empty word);
   - `encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b` and `encList e [a₁, …, a_k] =
     frame (e a₁) ++ … ++ frame (e a_k)`, with `frame w` the word in which each bit `b` of `w`
     becomes `true, b`, followed by a terminating `false`. Framing makes every component
     self-delimiting, so both combinators are injective.

   The library provides the injectivity of `encRaw`, so `Spec.enc` is an embedding
   (`Function.Embedding.trans`). All parts are computable definitions; the encoder is compiled.

## Choices

- **`n` in unary.** `Problem.size` counts `n` in unary. Writing `n` in binary would break
  `size_le_enc`: the instance with `n = 2^k` variables and no constraints has size at least
  `2^k`, but its binary encoding would have length `O(k)`. In unary, the encoding length and
  `Problem.size` are polynomially related, in agreement with the modeling choice of
  `Problem.NOTES.md` that each variable is an object of the input.
- **Sets as characteristic vectors.** `X` and `Y` are written as bit vectors of length `n`,
  not as lists of variable indices. This representation is canonical (a `Finset` has no order
  to choose) and makes injectivity immediate. It costs `n` bits per set instead of
  `|X|` indices of `O(log n)` bits. That is within a polynomial factor of `Problem.size`,
  because `n` is itself part of the size. Each constraint has size at least `2`, so the
  number of constraints is at most the size.
- **Numbers in binary.** `cNum`, `cDen`, `bNum`, `bDen` are written in binary (`encNat`),
  matching the bit lengths `Problem.bitLength` used in `Problem.size`. `encNat m` has
  `Nat.size m` bits, and `Nat.size m ≤ bitLength m ≤ Nat.size m + 1`
  (`Spec.size_le_bitLength`, `Spec.bitLength_le_size`). The only difference is that `0` has
  the empty encoding but bit length `1`.
- **No validity filtering.** The encoding is defined on every value of `Problem.Instance`,
  including those with `X ⊄ Y` or zero denominators (which `IsYes` rejects). This matches
  `Problem.lean`, where `Instance` holds data only. No numerator/denominator pair is reduced:
  `(2, 4)` and `(1, 2)` are different instances with different encodings.
- **Order of fields.** The fields appear in the order of the `Problem.Instance` and
  `Problem.DegreeConstraint` structures. The last component of every pair is unframed, as
  `encPair` defines.

## Proved bounds

`Spec.length_enc` gives the exact length

    |enc I| = 2n + 1 + 2·Σ_d (2·(4n + 3 + 2·|cNum|₂ + |cDen|₂) + 1) + 1 + 2·|bNum|₂ + 1 + |bDen|₂,

where `|m|₂ = Nat.size m`. From it:

- `Spec.enc_length_le`: `|enc I| ≤ 30 · (size I + 1)^2`. Each constraint `d` contributes at most
  `(8n + 11) · d.size` (`Spec.encDC_le`, using `d.size ≥ 1`).
- `Spec.size_le_enc`: `size I ≤ |enc I| + 1`. Each constraint has `d.size ≤ 2·|encRawDC d| + 1`
  (`Spec.dcSize_le`, using `|X|, |Y| ≤ n`).

Both are proved without `sorry`, as is `Spec.dec_enc`. `#print axioms` lists only `propext`, `Classical.choice`
and `Quot.sound`. `MainStatement` is stated only; it is neither proved nor assumed.
