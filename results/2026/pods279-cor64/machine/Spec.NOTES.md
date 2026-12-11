# Notes on `Spec.lean`

`Spec.lean` states Corollary 6.4 of the paper ("The evaluation problem for PGQext is NL
complete"), in data complexity, as `MainStatement`:

- **Membership.** For every fixed well-formed query over a schema (`q : Problem.Param`), the
  yes-instances `{i | Problem.IsYes q i}` are in `Cslib.Complexity.NL Spec.enc`.
- **Hardness.** For some fixed query, they are `LogSpaceHard NL Spec.enc`. This means hardness
  under logspace many-one reductions, from every problem in `NL` under any encoding of that
  problem's instances.

The classes, reductions and machine model are the library's (`CslibFrontier.Computability.
Complexity.Classes.LogSpace`). `Spec.lean` adds only the encoding of instances and its size
bounds.

## The encoding `Spec.enc`

An instance `(D, ā)` (`Problem.Instance`: a database `db : List (Finset (List ℕ))` and a
candidate tuple `tuple : List ℕ`) is encoded by the library's framed encodings
(`Turing.MultiTapeTM`):

- `frame w` writes each bit `b` of `w` as `true, b` and ends with `false`, so its length is
  `2|w| + 1`.
- `encList e` concatenates `frame (e a)` over the elements `a` of the list.
- `encPair e₁ e₂ (a, b)` is `frame (e₁ a) ++ e₂ b`.

The levels are:

1. **Domain elements.** A domain element `n : ℕ` is encoded by `encNat`: its binary digits,
   least significant first (`Nat.bits`). `0` is the empty word. Numbers are in binary, as in
   `Problem.size` (item 13 of `Problem.NOTES.md`).
2. **Tuples.** A tuple is encoded by `Spec.encTuple = encList encNat`, its framed entries in
   order.
3. **Relations.** A relation `R : Finset (List ℕ)` is encoded by `Spec.encRel`, which applies
   `encList encTuple` to `Spec.relList R`. That list holds the tuples of `R` in increasing
   lexicographic order on `List ℕ` (Mathlib's `List.instLinearOrder`, with `Finset.sort`).
   - A finite set has no intrinsic order, so a canonical one is needed for the encoder to be a
     computable injective function. Sorting gives a unique word per set, and the encoder
     compiles (`Finset.sort` is computable).
   - The lexicographic order compares entries as numbers, and a proper prefix comes first. In
     a database over the schema, all tuples of one relation have the same length.
   - Words that list a set's tuples in another order, or with repetitions, are not
     encodings of any instance.
4. **Databases.** A database is encoded by `Spec.encDb = encList encRel`, its relations in
   schema order (relation name `r` is the `r`-th element). Relation names and arities are not
   written: they belong to the fixed part (`Param`), not the instance.
5. **Instances.** `Spec.enc` is `encPair encDb encTuple` composed with the equivalence
   `Spec.toPair : Instance ≃ List (Finset (List ℕ)) × List ℕ`. The result is the framed
   database followed by the candidate tuple.

Injectivity comes from the library's `encList`/`encPair` embeddings, plus the injectivity of
`relList`, which `Finset.sort_toFinset` gives. All levels are defined as computable functions,
and `scripts/CheckSpec.lean` compiles the encoder.

The encoding is not restricted to well-formed inputs. Every value of `Problem.Instance` has an
encoding, including databases that do not conform to the schema; `IsYes` makes those
no-instances.

## Size bounds

Both bounds are linear (`d = 1`) and are proved in full:

- `Spec.enc_length_le` with `c = 31`: `|enc i| ≤ 31 · (size i + 1)`.
- `Spec.size_le_enc` with `c = 1`: `size i ≤ |enc i| + 1`.

They are built level by level:

- `|bits n| ≤ bitLength n ≤ |bits n| + 1`.
- `|encTuple t| ≤ 3 · tupleSize t` and `tupleSize t ≤ |encTuple t| + 1`.
- `|encRel R| ≤ 7 · relSize R` and `relSize R ≤ |encRel R| + 1`, where
  `relSize R = 1 + ∑ t ∈ R, tupleSize t` is the per-relation term of `Problem.size`.
- `|encDb D| ≤ 15 · ∑ relSize` and `∑ relSize ≤ |encDb D|`.
- `|enc i| = 2 |encDb| + 1 + |encTuple|`.

## Other choices

- The comment above `MainStatement` is an ordinary `--` comment, not a docstring. A docstring
  cannot come before `open … in`, and the definition is kept exactly in the required form.
- Lemmas in `Spec` other than `enc`, `enc_length_le` and `size_le_enc` only support the two
  bounds: the length formula for `encList`, the bit-length comparisons, and the sums over
  `relList`.
