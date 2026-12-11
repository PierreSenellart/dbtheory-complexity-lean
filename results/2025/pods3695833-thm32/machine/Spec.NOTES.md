# Notes on Spec.lean

`Spec.lean` fixes a bit-string encoding `Spec.enc : Problem.Instance ↪ List Bool` of the
instances of DiversityComputation[δ_W] (decision variant, 5-tuples, Hamming distance). It proves
that the encoding length and `Problem.size` are polynomially related, and states Theorem 3.2 as
`MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}`. Nothing proves
or assumes `MainStatement`.

## The encoding

An instance `I = ⟨S, th⟩` is encoded as

    Spec.enc I = encPair (encList (encList encNat)) encNat (sortedTuples S, th)

and is built only from the library's standard encodings in `Turing.MultiTapeTM`:

- **Numbers** (tuple components and the threshold) use `encNat`, the little-endian binary
  digits `Nat.bits n`. It has length `Nat.size n`, and `0` is the empty word.
- **A tuple** `t : Fin 5 → ℕ` is first turned into the list `[t 0, t 1, t 2, t 3, t 4]`
  (`Spec.tupleToList`, which is `List.ofFn`). That list is encoded with `encList encNat`, the
  concatenation of the framed binary encodings of the five components.
- **The set `S`** is turned into a list by `Spec.sortedTuples`. The function maps every tuple
  to its component list and sorts the resulting `Finset (List ℕ)` in increasing order for
  Mathlib's lexicographic linear order on `List ℕ` (`Finset.sort`). This list is then encoded
  with `encList`, so each tuple's encoding is framed in turn.
- **The instance** is the pair (sorted tuple list, threshold), encoded with `encPair`: the framed
  encoding of the list followed by the binary encoding of `th`.

Here `frame w` (from the library) doubles every bit of `w` (`b ↦ true, b`) and appends a
terminating `false`, so `|frame w| = 2|w| + 1`. This framing makes the concatenations uniquely
decodable.

## Choices and their reasons

- **Canonical order for the set.** `Finset` is a quotient, so a computable encoding must list
  its elements in an order that depends only on the set. Lexicographic order on the component
  lists is computable and total. Because `tupleToList` is injective, the sorted list determines
  the set (`Spec.sortedTuples_injective`, proved through `Finset.sort_toFinset` and
  `Finset.map_injective`). Each set therefore has exactly one encoding, and `enc` is injective.
- **Tuples as lists of length 5.** The arity is fixed, so every tuple is written in full
  (5 framed numbers). The arity is not part of the encoding. The library's `encPi` is
  noncomputable because it goes through `Fintype.equivFin`, so it is not used. Encoding through
  `List.ofFn` gives the same layout, a framed list of all entries in index order, computably.
- **Binary numbers.** Data values and the threshold are written in binary, which matches
  `Problem.size` (binary lengths). Under a unary encoding the length would not be polynomially
  bounded in `Problem.size`.
- **Library encodings.** `encPair`, `encList` and `encNat` are the encodings that the library's
  polynomial-time machinery (`ComputableInPolyTime`, `fun_prop`/`polytime`) and its other
  problems use, so `MainStatement` is stated in the library's standard model:
  `Cslib.Complexity.NPHard` is polynomial-time many-one hardness for `NP` (multitape Turing
  machines), and polynomial time is measured with respect to `enc`.
- **Order of the pair.** The tuple list comes first and the threshold second. This order is
  arbitrary; another order would be related to this one by a linear-time rearrangement.
- **Empty set and conventions.** The empty set is encoded like any other set (the empty list,
  i.e. the empty word, framed as `[false]`). It is a no-instance by `Problem.IsYes`, so the
  encoding covers every term of `Problem.Instance`.

## Size bounds (proved in Spec.lean)

`Spec.length_enc` gives the exact length:

    |enc I| = 2 · Σ_{t ∈ S} (2 · Σ_{i<5} (2·size(t i) + 1) + 1) + 1 + size(th)

where `size` is `Nat.size`. Here `Problem.bitLength n = max 1 (Nat.size n)` lies between
`Nat.size n` and `Nat.size n + 1`. From this:

- `Spec.enc_length_le` holds with `c = 15, d = 1`: `|enc I| ≤ 15 · (Problem.size I + 1)`.
  Each tuple contributes at most `7 ×` its share of `Problem.size`.
- `Spec.size_le_enc` holds with `c = 1, d = 1`: `Problem.size I ≤ |enc I| + 1`.

Both bounds are linear. Their proofs, and the proof that `enc` is injective, use only the
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). `enc` is a computable
definition: `#eval` on sample instances runs, and the check script compiles a definition that
uses it.
