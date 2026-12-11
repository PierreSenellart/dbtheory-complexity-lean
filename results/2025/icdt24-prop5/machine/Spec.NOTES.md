# Notes on `Spec.lean`

`Spec.lean` states Proposition 5 of Neider, Sabellek, Schmidt, Vehlken, Zeume, *Learning Tree
Pattern Transformations* (ICDT 2024): the decision version of LearningTreeTransformations, with
`s = 1` fixed and all trees binary over a binary alphabet, is NP-hard. The problem
(`Problem.Instance`, `Problem.size`, `Problem.IsYes`) comes from `Problem.lean`.

```lean
def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}
```

`Cslib.Complexity.NPHard enc B` (cslib-frontier,
`CslibFrontier/Computability/Complexity/Reduction.lean`) says that every problem in NP, with any
encoding of its instances, has a polynomial-time many-one reduction to `B`. Polynomial time is
measured on multi-tape Turing machines working on the bit strings `enc`, so the meaning of the
statement depends on `Spec.enc`, described below.

## The encoding `Spec.enc`

`Spec.enc : Problem.Instance ↪ List Bool` is `Spec.encode` with its proof of injectivity. It is
computable (`#eval` works).

### Trees (`Spec.encTree`, `Spec.encForest`)

A tree `node a [c₁, …, cₖ]` over `Bool` is encoded in preorder, with explicit brackets:

    encTree (node a [c₁, …, cₖ]) = true, a, encTree c₁, …, encTree cₖ, false

The bit `true` opens a node, the next bit is its label (`Problem.Sigma2 = Bool`, so one bit per
label), and `false` closes the node after its children. `encForest` concatenates the encodings
of a list of trees. Example: `node true [node false []]` is `1 1 1 0 0 0`.

* Each node takes exactly 3 bits: `(encTree t).length = 3 * numNodes t` (`Spec.length_encTree`).
* The code is prefix-free: `encTree t ++ r = encTree t' ++ r'` implies `t = t'` and `r = r'`
  (`Spec.encTree_append_inj`). In the same way, a forest encoding followed by `false` determines
  the forest, because every tree encoding starts with `true` (`Spec.encForest_append_inj`).
* Any tree can be encoded, not only binary trees. `Problem.Instance` allows arbitrary trees, and
  `Problem.IsYes` rejects instances that contain a non-binary tree. The encoder must therefore be
  injective on all of `Problem.Instance`. Recording the number of children in a fixed-width field
  would only work for binary trees, so the brackets are used instead.

A nested encoding with the library's `encList`/`encPair` was not used. Those combinators frame
each level, which doubles the length at each level of nesting, so the length would be
exponential in the depth of the tree. The flat bracketed encoding has linear length.

### Instances (`Spec.pairTrees`, `Spec.encode`)

An instance with pairs `(t₁, t₁⋆), …, (tₙ, tₙ⋆)` and bound `r` is encoded as

    encTree t₁ ++ encTree t₁⋆ ++ … ++ encTree tₙ ++ encTree tₙ⋆ ++ [false] ++ encNat r

* The pairs are listed in their order in `Problem.Instance.pairs` (repetitions kept). In each
  pair the source tree comes before the target tree. `Spec.pairTrees` flattens the pairs into
  this list of `2n` trees. It is injective (`Spec.pairTrees_injective`), so no separator between
  pairs is needed.
* The single bit `false` ends the list of trees. It cannot be the start of a tree encoding.
* `r` is written in binary with the library's `Turing.MultiTapeTM.encNat r = r.bits`: least
  significant bit first, no leading zeros, `0` written as the empty word. It is the last field and
  runs to the end of the word, so it needs no delimiter. This matches `Problem.size`, which
  counts `Nat.size r` (the length of the binary representation of `r`; `Nat.size_eq_bits_len`).

Injectivity of `encode` (`Spec.encode_injective`) follows from the prefix-freeness of the forest
encoding, injectivity of `pairTrees`, and injectivity of `encNat`.

Example: the instance with the single pair `(node true [node false []], node false [])` and
`r = 5` is encoded as `111000 100 0 101`.

### Length (`Spec.length_enc`, `Spec.enc_length_le`, `Spec.size_le_enc`)

The length is exact:

    (enc I).length = 3 * (total number of nodes of all trees) + 1 + Nat.size I.r

`Problem.size I` is `(total number of nodes) + Nat.size I.r`, so

* `(enc I).length ≤ 3 * (Problem.size I + 1)` (`enc_length_le`, with `c = 3`, `d = 1`);
* `Problem.size I ≤ (enc I).length + 1` (`size_le_enc`, with `c = 1`, `d = 1`).

The encoding and `Problem.size` are therefore linearly related, and polynomial time in the length
of `enc I` is the same as polynomial time in `Problem.size I`.

## The decoder `Spec.dec`

The encoding concatenates lists (`++` in `encForest` and in `encode`). The lint of
`scripts/EncodingLint.lean` does not accept that as "only writing the instance down". The
statement therefore also gives a decoder

```lean
def Spec.dec : List Bool → Option Problem.Instance
theorem Spec.dec_enc : ∀ i : Problem.Instance, Spec.dec (Spec.enc i) = some i
```

Both are computable and fully proved. `dec_enc` depends only on `propext`, `Classical.choice`
and `Quot.sound`. The decoder is written so that `scripts/EncodingTimeLint.lean` accepts it with
no flag. It is built from these parts:

* **`parseStep`, `parseForest`.** `parseForest l` parses the list of trees at the start of `l`.
  It returns that list and the number of bits it takes. It is a recursion written with
  `Coding.Budget.fix parseStep`. One step `parseStep rec l` works as follows:
  * If `l = true :: a :: rest`, it parses the children with a recursive call `rec rest`, which
    returns `(cs, k)`. It checks that `rest.drop k` starts with the closing bit `false`. It then
    parses the following siblings with a second call `rec (rest.drop (k + 1))`, which returns
    `(ts, m)`. The result is `(node a cs :: ts, k + m + 3)`.
  * If `l` does not start with `true` and a label bit (for example, if it starts with `false` or
    is empty), it returns `([], 0)` and reads nothing.
  * If the bit after the children is not `false`, it fails.

  A recursive call returns the number of bits it read, not the rest of the word. The second call
  works on `rest.drop (k + 1)`, a suffix of the step's own argument. So a result of a recursive
  call never becomes an argument of another call; it is only used as the count `k` given to
  `List.drop`. This is the form that the time lint accepts for a parser.
* **Budget.** `dec` runs the parser with `Coding.Budget.run (parseForest l) l.length`. The budget
  is the length of the input word, which the lint recognizes as a count.
  * On the encoding of a list of trees `cs` followed by `false`, the parser makes exactly
    `parseCalls cs = 2 * numNodesList cs + 1` calls: one per node, plus one call per node and one
    at the top level that each end a list of trees.
  * The encoding has `3 * numNodesList cs + 1` bits at least, so the budget suffices.
  * The lemma `parseStep_fixAux` proves this by recursion over the list of trees. It shows that,
    for any recursion depth and any budget of at least `parseCalls cs`, the parser returns
    `(cs, (encForest cs).length)` and spends exactly `parseCalls cs` units.
  * `parseForest_run` specializes this to the run with the length of the word as budget.
* **`unpairTrees`.** This is the inverse of `pairTrees`. It turns `t₁, t₁⋆, …, tₙ, tₙ⋆` into the
  list of pairs, and returns `none` for a list of odd length. It is a structural recursion on
  lists (`unpairTrees_pairTrees`).
* **`bitsToNat`.** This is the inverse of `Nat.bits = encNat`: `bitsToNat (b :: bs) =
  Nat.bit b (bitsToNat bs)`, and `bitsToNat [] = 0`. It is a structural recursion
  (`bitsToNat_bits`).
* **`dec l`.** It runs the parser on `l` with budget `l.length` and obtains `(ts, k)`. It checks
  that `l.drop k` is `false :: rest`. It pairs up `ts` with `unpairTrees`, and returns the
  instance `⟨ps, bitsToNat rest⟩`. Any failure gives `none`.

The decoder is only required to invert the encoding (`dec_enc`). It does not check that its
input is a code. For example, a word that is not a code may have trailing `false` bits after
`r`, which `bitsToNat` accepts. On such words `dec` can return `some` of an instance whose code
is a different word.

Running the time lint with `scripts/lint-sides = dec` (hardness needs the decoder side) gives:

* `BUDGET` for `Spec.parseForest`;
* `RECOK` for `Spec.unpairTrees` and `Spec.bitsToNat`;
* no `FLAG` on the decoder side.

The flags that the lint reports on the encoder side are about `encTree`/`encForest`, which are
mutually recursive. That side is not required for a hardness statement.

## Changes from the previous statement

The previous statement (`previous/Spec.lean`) was rejected because its encoding uses `++` (in
`Spec.encForest` and `Spec.encode`) and the statement had no decoder. The fault is not in the
encoding itself, which is linear in size and easy to invert, but in the missing decoder.
Following the second way of passing the check, **the encoding is unchanged**: `encTree`,
`encForest`, `pairTrees`, `encode`, `enc` and the length lemmas are exactly as before. The
following were added: the decoder `Spec.dec` with its parts (`parseStep`, `parseForest`,
`unpairTrees`, `bitsToNat`), the call count `parseCalls`, the lemmas `parseStep_fixAux`,
`parseForest_run`, `unpairTrees_pairTrees`, `bitsToNat_bits`, the theorem `Spec.dec_enc`, the
import of `Coding`, and a paragraph on the decoder in the module docstring.

## Other choices

* **Which hardness notion.** `MainStatement` is given verbatim by the task. It uses the
  library's `NPHard` (polynomial-time many-one, i.e. Karp, reductions from every NP problem).
  This is the standard notion of NP-hardness for a decision problem, and the paper uses it for
  the decision version (footnote 2).
* **Imports.** `Spec.lean` imports `Problem`, `Coding` (for `Coding.Budget`, used by the
  decoder), `CslibFrontier.Computability.Complexity.Reduction` (for `NPHard`) and
  `CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits` (for `encNat`).
* **Auxiliary declarations.** Everything else in `Spec.lean` (`encTree`, `encForest`,
  `pairTrees`, `encode`, the lemmas on injectivity and length, and the decoder with its parts
  `parseStep`, `parseForest`, `unpairTrees`, `bitsToNat`, `parseCalls` and their lemmas) is in
  the namespace `Spec`. It only serves to define `enc` and `dec`, to prove the two length bounds,
  and to prove `dec_enc`. Nothing about `MainStatement` is proved or assumed.
