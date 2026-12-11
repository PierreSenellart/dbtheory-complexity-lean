# Notes on Spec.lean

`Spec.lean` states Theorem 4.4 of "A Unifying Algorithm for Hierarchical Queries" ("For any
non-hierarchical SJF-BCQ Q, the Bag-Set Maximization Decision problem for Q is NP-complete")
as

    def MainStatement : Prop :=
      ∀ q, Cslib.Complexity.NPComplete Spec.enc {i | Problem.IsYes q i}

with `Cslib.Complexity.NPComplete` from cslib-frontier
(`CslibFrontier/Computability/Complexity/Reduction.lean`): membership in `NP Spec.enc`
(polynomial-time verifiers on multitape Turing machines, with polynomially long certificates)
and hardness under polynomial-time many-one reductions from every NP problem under every
encoding. The query `q : Problem.Param` is the fixed part: it is not encoded, and one problem
is stated for each `q`. The problem's definitions (`Problem.lean`, `Problem.NOTES.md`) are
used unchanged.

## The encoding `Spec.enc`

`Spec.enc : Problem.Instance ↪ List Bool` is built only from the library's standard
encodings (`encNat`, `encPair`, `encList`, `encBits`, from
`CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/`), plus one helper,
`encFinsetBy`, for finite sets. Recall the library's conventions:

* `encNat n` is the binary representation of `n`, least significant digit first
  (`Nat.bits`); `0` is the empty word.
* `frame w` doubles every bit of `w` and appends a terminator, so its length is
  `2 * |w| + 1`; `encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b`.
* `encList e [a₁, …, aₙ] = frame (e a₁) ++ … ++ frame (e aₙ)`; `encBits` is the identity
  on words.

Layers, bottom up:

| Lean | Object | Encoding |
|---|---|---|
| `encEntry` | a (variable, value) pair `(v, a)` of a tuple | `encPair encNat encNat`: `frame (bin v) ++ bin a` |
| `encTuple` | the graph of a tuple, `Finset (ℕ × ℕ)` | `encFinsetBy encEntry` |
| `encFact` | a fact `R_i(x)`, i.e. `(i, graph of x)` | `encPair encNat encTuple`: `frame (bin i) ++ encTuple x` |
| `encDatabase` | a database, `Finset Fact` | `encFinsetBy encFact` |
| `encFields` | `(D, Dr, θ, τ)` | `encPair encDatabase (encPair encDatabase (encPair encNat encNat))` |
| `enc` | an `Instance` | `encFields (i.D, i.Dr, i.θ, i.τ)` |

`encFinsetBy e s` encodes a finite set `s` by the list of the words `e x`, `x ∈ s`, sorted
in increasing lexicographic order on `List Bool` (Mathlib's `List` order: `false < true`, and
a proper prefix comes first), then written with `encList encBits` (each word framed, words
concatenated). Injectivity: `encList` is injective, the sorted list determines the finite set
of words (`Finset.sort_toFinset`), and `Finset.map e` is injective because `e` is.

Choices made:

* **Canonical form of sets.** `Finset` is a quotient, so a function on it must not depend on
  the order of the elements. Sorting the encoded words gives each set exactly one word, and
  is a definition that Lean compiles (`Finset.sort` with the decidable lexicographic order;
  the check script compiles `Spec.enc`). Sorting the *encoded words*, rather than defining
  an order on facts, treats the tuple and database levels uniformly.
* **Numbers in binary.** Relation symbols, variable names, domain values, `θ` and `τ` are
  all written with `encNat` (binary), as in the size measure `Problem.size`, which counts
  `θ` and `τ` in binary because the paper does not say they are given in unary.
* **Variables are written out.** A tuple is written as its set of (variable, value) pairs,
  as in `Problem.lean`'s representation, rather than as a sequence of values in a fixed
  variable order. This matches `Problem.factSize`, which counts both numbers of every pair.
* **Ill-formed instances are encoded too.** `Instance` does not depend on the query, so it
  contains "facts" that are not facts for `q` (wrong relation index, tuple not a function on
  the atom's variables). They are encoded like every other instance, and `Problem.IsYes`
  makes them no-instances. Every word in the range of `enc` thus decodes to exactly one
  instance; words outside the range are not instances (the library's classes only consider
  encoded instances).
* **Field order and framing.** The fields are laid out in their declaration order in
  `Problem.Instance`, as a right-nested `encPair` tuple, the layout that the library's
  `enc_structure` command would also produce; every field except the last is framed, so the
  fields can be separated. The embedding is written by hand rather than with
  `enc_structure`, since only the embedding itself is needed here.

## Length bounds (proved)

Write `|w|` for the length of a word and `nb` for `Problem.numBits`. Since
`|encNat n| = (Nat.digits 2 n).length` (`Nat.digits_two_eq_bits`), we have
`|encNat n| ≤ nb n ≤ |encNat n| + 1` and `1 ≤ nb n`. Exact length formulas are proved for
each layer (`length_encFinsetBy`, `length_encTuple`, `length_encFact`, `length_encDatabase`,
`length_enc`), from which:

* `|encTuple t| ≤ 7 · ∑_{(v,a) ∈ t} (nb v + nb a)`, `|encFact f| ≤ 7 · factSize f`,
  `|encDatabase D| ≤ 15 · databaseSize D`, and
  **`enc_length_le`**: `|enc i| ≤ 30 · (size i + 1)` (constants `c = 30`, `d = 1`);
* `factSize f ≤ |encFact f|`, `databaseSize D ≤ |encDatabase D|`, and
  **`size_le_enc`**: `size i ≤ |enc i| + 1` (constants `c = 1`, `d = 1`).

So the encoding length and `Problem.size` are linearly related, in both directions.

## Statement

`MainStatement` is the definition required by the task, verbatim. It quantifies over every
`q : Problem.Param`, i.e. every non-hierarchical self-join-free Boolean conjunctive query, and
asserts `NPComplete Spec.enc {i | Problem.IsYes q i}` for each. It is neither proved nor
assumed. Everything else in `Spec.lean` is proved without `sorry`; `scripts/check.sh`
reports only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Imports

`Spec.lean` imports `Problem`, `CslibFrontier.Computability.Complexity.Reduction` (for
`NPComplete`, `NP`, the encodings) and
`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length` (for
`length_encList`).
