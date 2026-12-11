# Notes on `Spec.lean`

`Spec.lean` states Theorem 4, second claim, for linear queries in data complexity, of
Artale, Gnatenko, Ryzhikov, Zakharyaschev ("answering linear (monadic) datalog^○◇ queries
is NL-complete") as `MainStatement`. It says that for every linear query `q : Problem.Param`,
the yes-instances `{i | Problem.IsYes q i}` are in `Cslib.Complexity.NL Spec.enc`, and that
for some `q` they are `LogSpaceHard NL Spec.enc`, meaning hard under logspace many-one
reductions. The query `(π, G)` is the fixed part. It is not encoded. Only the instance
`(D, d̄, ℓ)` is the machine's input.

## Library pieces used

The encoding uses only existing encodings from cslib-frontier (`Turing.MultiTapeTM`):

- `encNat n = n.bits`: binary digits, least significant first, with `encNat 0 = []`.
- `encIntBin z = decide (z < 0) :: encNat z.natAbs`: binary sign-magnitude.
- `frame w`: each bit `b` becomes `true, b`, then a final `false` is added. Its length is
  `2|w| + 1`, and it is self-delimiting.
- `encPair e₁ e₂ (x, y) = frame (e₁ x) ++ e₂ y`.
- `encList e [x₁, …, xₙ] = frame (e x₁) ++ ⋯ ++ frame (e xₙ)`.
- `encBits`: a list of Booleans encoded as itself.

## The encoding, layer by layer

1. **Ground atom** `R(d₁, …, dₘ)`, with `R = (name, arity)` (`Spec.encAtom`):
   `encPair encNat (encPair encNat (encList encNat)) (name, arity, [d₁, …, dₘ])`.
   This is the framed binary name, then the framed binary arity, then each argument in
   binary and framed.
2. **Slice** `D_t`, a `Finset GroundAtom` (`Spec.encSlice`): the atom codes (step 1) are
   sorted in increasing lexicographic order on `List Bool` (Mathlib's `List` linear order,
   with `false < true` and a proper prefix before its extensions). The sorted list has no
   repetitions and is written with `encList encBits`, so each atom code is framed.
3. **Instance** `(D, d̄, ℓ)` with `D = (l, [D_l, …, D_r])` (`Spec.enc`):
   `encPair encIntBin (encPair (encList encSlice) (encPair (encList encNat) encIntBin))
   (l, [D_l, …, D_r], d̄, ℓ)`.
   This is the framed first timestamp `l`, the framed list of slices (each slice framed), the
   framed tuple `d̄` (each object framed), and finally the timestamp `ℓ`, which is not framed
   because it comes last.

Each layer is injective because every component is self-delimiting through framing, and
`Finset.sort` together with `Finset.map` by an embedding determines the finite set
(`Spec.sliceCodes_injective`). The encoder is computable: `Finset.sort` is merge sort on
the underlying multiset, and `#eval Spec.enc …` runs.

## Choices

- **Reusing library encodings.** Following the library manual ("Reuse `encBits`,
  `encBool`, binary `encNat`, … `encPair` and `encList` before defining another
  representation"), no new primitive encoding is defined.
- **Binary numbers.** Objects, relation names, arities and timestamps are written in
  binary. This matches `Problem.size`, which counts binary lengths. Timestamps are
  sign-magnitude integers (`encIntBin`), which matches `Problem.intBits`, the bit length
  plus a sign bit.
- **Timeline representation.** As in `Problem.TemporalDB`, the database is given by its
  first timestamp `l` (in binary) and the explicit list of all slices `D_l, …, D_r`, empty
  slices included. The length of `tem(D)` therefore shows up in the input length
  (one framed slice code, at least one bit, per timestamp). This is the paper's measure,
  in which `|tem(D)|` counts towards `|D|`.
- **Canonical order of a slice.** A `Finset` has no order of its own. A computable
  injective encoding has to fix one. The atoms are listed in lexicographic order of their
  own codes, without duplicates. This order is defined from the code alone and does not
  depend on any other choice. Any order computable from the atoms would give an encoding
  related by sorting.
- **Relation symbols carry their arity.** As in `Problem.RelSym`, every atom encodes both
  the name and the arity of its relation symbol. Atoms with the wrong number of arguments,
  or over non-EDB symbols, can be encoded. Such instances are no-instances by
  `Problem.IsYes` (`OverEDB`).
- **Field order.** The fields appear in the order of the structures (`db.start`,
  `db.slices`, `tuple`, `time`; `rel.name`, `rel.arity`, `args`), nested to the right as in
  `encPair`.
- **No tag bits or headers.** The fields are distinguished only by position and framing.
  The query is not part of the input.

## Size bounds

Both are proved with exponent `d = 1`, so the bounds are linear:

- `Spec.enc_length_le` (constant `c = 30`). An atom code is at most `2 · bits(a)`, and a
  slice in its list frame is at most `10 · (1 + Σ bits)`. The tuple and the timestamps
  are at most twice their `natBits`/`intBits`. The constant comes from the outer framing.
- `Spec.size_le_enc` (constant `c = 1`). Every binary number `n` takes
  `natBits n = size n + 1 ≤ 2 · size n + 1` bits once framed. The single unframed number,
  the timestamp `ℓ`, takes one bit fewer than `intBits ℓ`, and the `+1` absorbs that bit.
  Every slice takes at least `1 + Σ bits(a)` bits once framed.

The helper lemmas (`length_frame`, `length_encAtom`, `length_encSlice`, `length_enc`, …)
compute the exact code lengths.
