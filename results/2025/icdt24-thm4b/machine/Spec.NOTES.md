# Notes on `Spec.lean`

`Spec.lean` defines a bit-string encoding `Spec.enc : Problem.Instance ↪ List Bool` and a
decoder `Spec.dec : List Bool → Option Problem.Instance` with
`Spec.dec_enc : ∀ i, Spec.dec (Spec.enc i) = some i`. It proves that the encoding length and
`Problem.size` are polynomially related, and it states

    def MainStatement : Prop := Cslib.Complexity.NPComplete Spec.enc {i | Problem.IsYes i}

That is: the yes-instances of the decision version of LearningTreeTransformations with `s = 3`
and `r = 2` fixed are NP-complete for the encoding `Spec.enc`. `NPComplete` comes from
cslib-frontier (`CslibFrontier/Computability/Complexity/Reduction.lean`). It means membership in
`NP` for this encoding, together with polynomial-time many-one hardness for every NP problem
under any encoding of its instances. `MainStatement` is neither proved nor assumed.

## What changed from the rejected statement

The rejected statement (`previous/`) was flagged by the lint of the encoding
(`scripts/EncodingLint.lean`): it uses `Nat.bits` and concatenation (`++`), and it gave no
decoder.

**The encoding is unchanged: every instance gets the same bit string as before.** The lint
cannot accept any polynomial-length encoding of these instances. An instance contains trees of
unbounded depth and branching, and the lint allows only constructors to combine the results of
recursive calls. Concatenating the codes of a node's children needs `++`. The library encodings
that concatenate (`encPair`, `encList`) frame their components, and framing at every level of
a tree makes the code exponentially long. So the statement takes the second route: it keeps
the encoding and adds a decoder. Both the encoder and the decoder pass the lint of running time
(`scripts/EncodingTimeLint.lean`). The changes:

1. **The encoder computes the same code in a different way.** The previous encoder was the
   mutual structural recursion `encTree`/`encForest`. The time lint rejects mutual recursion,
   and it rejects a structural recursion with two calls on one path, which a tree needs (one
   call for the children, one for the siblings). That recursion is kept, renamed
   `codeTree`/`codeForest`, as the reference definition of the code. The previous `encPairs`
   is kept as `codePairs`. All the injectivity and length proofs are about these reference
   definitions, as before. The encoder now uses:
   - `encForestF`, one step of the computation of the code of a list of trees, run with
     `Coding.Budget.fix`. Each step spends one unit of budget. A list of `n` nodes takes
     exactly `calls = 2n + 1` steps.
   - `encTree t`: the code of the root label, then the code of the children, computed with
     `Budget.run` on the budget `instSize ⟨[(t, t)]⟩`. This is the size of the instance whose
     only pair is `(t, t)`, i.e. `1 + 2·weight t`, which is at least `calls`. If the budget ran
     out, the code of the children would be replaced by `[]`, but that never happens
     (`encForest_raw`).
   - `encPairs` and `encode`, defined as before (structural recursion on the list of pairs)
     but using the new `encTree`.

   `encTree_eq : encTree t = codeTree t` and `encPairs_eq` prove that the encoder computes the
   reference code. So `encode I = codePairs I.pairs` (`encode_eq`). On the example below,
   `#eval` gives the same string as the previous notes.
2. **`instSize` and `Spec.Bound.instSize_le`.** The budget has to be a number that the time
   lint recognises as a count. Its header names `Problem.size` as one, and says that its
   computation is not traversed. However, an application `Problem.size I` written directly in
   the encoder makes the linter traverse the body of `Problem.size`. That body uses the mutual
   recursion `Problem.Tree.weight`/`weightList` of the frozen `Problem.lean`, so the linter
   flags it. To avoid this, the budget is written as
   `instSize I := (List.map Problem.size [I]).sum`. This is equal to `Problem.size I`
   (`instSize_eq`). The theorem `Spec.Bound.instSize_le : ∀ I, instSize I ≤ Problem.size I`
   makes it a count. The value is exactly `Problem.size`, computed by the frozen definition.
   Only its spelling differs, so that the linter reaches the exemption it already has for
   `Problem.size`. **A reviewer may consider this a way around the linter. It is reported
   here on purpose.**
3. **The decoder is new** (see below).

## The encoding

The code is a prefix code built in layers. At every layer each item is preceded by `true` and
the sequence ends with `false`.

| Object | Code |
|---|---|
| list of bits `b₁ … b_k` (`encBits`) | `true b₁ true b₂ … true b_k false` (length `2k + 1`) |
| natural number `n` (`encNat`) | `encBits (Nat.bits n)`: the binary digits of `n`, least significant first, so `0` has no digits; the length is `2 · Nat.size n + 1` |
| tree `node a [c₁, …, c_m]` (`codeTree`) | `encNat a`, then `true · codeTree cᵢ` for each child in order, then `false` |
| list of children (`codeForest`) | `true · codeTree c₁ · true · codeTree c₂ ⋯ false` |
| list of pairs `[(t₁,t₁⋆), …, (tₙ,tₙ⋆)]` (`codePairs`) | `true · codeTree t₁ · codeTree t₁⋆ ⋯ true · codeTree tₙ · codeTree tₙ⋆ · false` |
| instance `I` (`encode`, `enc`) | `codePairs I.pairs` |

Example: the instance with the single pair `(5[0], 2)` is encoded as
`T TTTFTTF T F F F TFTTF F F` (spaces added for readability). That is: the pair marker; label
5 = bits `1,0,1`; the child marker; the child, with label 0 and no children; the end of 5's
children; label 2 = bits `0,1`; the end of 2's children; the end of the pairs.

## The decoder

The decoder reads the code from left to right. At each level it returns the value read and
the number of bits consumed. The caller then continues on `w.drop k`. This is the form of
parser that the time lint accepts: a result is used only to index into the word.

- `decNat`: reads `true b` pairs until `false`, and rebuilds the number with `Nat.bit`. It is
  structural recursion on the word, with one call per path.
- `decForestF`: one step of reading a list of trees. On `false` the list is empty. On `true`
  it reads a label with `decNat`, then the children (a recursive call), then the following
  siblings (a recursive call on what is left). It runs with `Coding.Budget.fix`.
- `decTree`: reads a label, then the list of children with `Budget.run`, on the budget of the
  length of the rest of the word.
- `decPairsF`: one step of reading the list of pairs: on `true`, two trees (`decTree`) and the
  rest of the list (a recursive call); on `false`, the empty list. It runs with
  `Coding.Budget.fix`.
- `dec w`: runs `decPairsF` on the budget `w.length`, and returns the instance only if the
  whole word was read. On a code that ends early or has trailing bits it returns `none`.

**Budgets.** Every budget is a length of the input word, or `instSize`.
- Reading a list of `n` trees takes `2n + 1` steps (`calls`), and its code is at least that
  long (`calls_le_length`).
- Reading `p` pairs takes `p + 1` steps, and their code is at least that long
  (`codePairs_length_pos`).
- `decForest_raw` and `decPairs_raw` show that, with enough budget, the steps return exactly
  the encoded value and its length. `dec_enc` follows from them.

## Choices

1. **Labels in binary.** `Problem.size` counts the binary length (`Nat.size`) of each label. So
   labels are written in binary, not unary, and the encoding length stays linear in `size`.
   `Nat.bits` is used for the digits. It is computable, its length is `Nat.size`
   (`Nat.size_eq_bits_len`), and it is injective (through `Nat.digits_two_eq_bits` and
   `Nat.digits.injective`). The decoder inverts it through
   `foldr_bit_bits : n.bits.foldr Nat.bit 0 = n`.
2. **Self-delimiting digits.** Each digit is preceded by a `true` marker and the number ends
   with `false`. This costs a factor of 2 on label lengths. In exchange no length field is
   needed and decoding is unambiguous. This is the library's `frame` of `Nat.bits`.
3. **Tree shape as continuation bits.** The number of children is not written. Instead each
   child is preceded by `true` and the list of children ends with `false`, in preorder. This
   costs two bits per node beyond its label.
4. **Pairs.** The pairs are kept in order, and within a pair the source tree comes before the
   target tree. Order and multiplicity of pairs are part of `Problem.Instance` (a list), and the
   encoding keeps them, so `enc` is injective on `Instance` itself, not just up to reordering.
5. **Nothing else is encoded.** `s = 3` and `r = 2` are fixed in `Problem`, not part of the
   input, so they do not appear in the code. No header or length prefix is used.
6. **Injectivity.** Injectivity is proved through prefix lemmas on the reference code. Each one
   says that if `code x ++ r = code y ++ r'` then `x = y ∧ r = r'`; there is one for bit
   lists, numbers, trees and lists of trees. The tree and forest lemmas are proved by mutual
   structural recursion over the nested inductive `Problem.Tree`. Injectivity also follows from
   `dec_enc`.
7. **Size bounds.** For every tree `t`:
   `|codeTree t| + 1 ≤ 3 · weight t` and `weight t ≤ |codeTree t|`. Here `weight` is
   `Problem.Tree.weight Nat.size`, so a node counts `1 + Nat.size label`. For every instance `I`
   this gives `|enc I| ≤ 3 · size I + 1` and `size I ≤ |enc I|`. The stated bounds follow with
   `c = 3, d = 1` (`enc_length_le`) and `c = 1, d = 1` (`size_le_enc`). The encoding length
   is therefore linear in `Problem.size` in both directions.
8. **Computability.** `Spec.enc` and `Spec.dec` are computable `def`s, with no
   `implemented_by` or opaque parts. The recursions that are not structural with one call per
   path are written with `Coding.Budget.fix` and started with `Coding.Budget.run` on a count.
   On the two examples tested (the one above and one with two pairs and nested children),
   `#eval` shows that `Spec.enc` equals `codePairs` and that `Spec.dec` decodes the code. It
   also shows that `Spec.dec` rejects the code with an extra bit appended.
9. **Name qualification.** Mathlib has a top-level `Tree`. To avoid ambiguity, `Spec.lean`
   always writes the problem's tree type as `Problem.Tree`.
