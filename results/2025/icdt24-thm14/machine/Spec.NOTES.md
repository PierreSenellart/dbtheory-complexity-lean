# Notes on `Spec.lean`

`Spec.lean` states Theorem 14 of the paper as

```lean
def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}
```

`Cslib.Complexity.NPHard` (from `CslibFrontier.Computability.Complexity.Reduction`) says
that every problem in `NP`, under any encoding of its instances, reduces to the given set by
a function that is computable in polynomial time relative to the encodings, here
`Spec.enc`. Polynomial time is measured in the length of the encoded words, so the theorem's
meaning depends on `Spec.enc`. `MainStatement` is stated and not proved.

## The encoding `Spec.enc : Problem.Instance ↪ List Bool`

The encoding is a self-delimiting serialization written for this file. It is assembled from
the following pieces.

1. **Natural numbers (`natCode`).** A number `n` is written by its binary digits `Nat.bits n`,
   least significant first. The list is empty for `0` and has length `Nat.size n` in general.
   Each digit `b` becomes the pair `true, b` (`bitsCode`), and the terminator `false, false`
   follows. Length: `2 * Nat.size n + 2`. A pair that begins with `false` can only be the
   terminator, so the code is prefix-free: `natCode n ++ r = natCode m ++ r'` implies
   `n = m` and `r = r'` (`natCode_prefix`). This uses the injectivity of `Nat.bits`, which
   follows from Mathlib's `Nat.digits_two_eq_bits` and `Nat.digits_inj_iff`.
2. **Pattern labels (`plabelCode`).** A label of `Σ ⊎ N ⊎ T ⊎ I` gets a two-bit kind tag:
   `lab` = `false,false`, `nvar` = `false,true`, `tvar` = `true,false`,
   `ivar` = `true,true`. The `natCode` of its index follows. Length: `2 * bits + 4`, where
   `bits` is `PLabel.bits`, the measure used by `Problem.size`. The code is prefix-free
   (`plabelCode_prefix`).
3. **Trees (`encTree lc`, `encForest lc`).** Given a prefix-free code `lc` of labels, a tree
   `node a cs` is coded in preorder as `true`, then `lc a`, then the codes of the children in
   order, then `false`. Each child's code begins with `true`, so the closing `false` marks
   the end of the children. The tree code is prefix-free (`encTree_prefix`, proved together
   with `encForest_prefix` by mutual structural recursion). Its length is
   `OTree.weight (fun a => 2 + (lc a).length) t` (`length_encTree`).
4. **Instances (`encode`, `enc`).** An instance is coded as the concatenation of
   `encTree plabelCode body`, `encTree plabelCode head`, `encTree natCode source`,
   `encTree natCode target`, in the order of the fields of `Problem.Instance`. Because each
   part is prefix-free, the parts can be peeled off one by one, so `encode` is injective
   (`encode_injective`). `enc` is `encode` packaged with this proof.

All of these definitions are computable. `scripts/check.sh` compiles a definition that uses
`Spec.enc`, and `#eval` of `Spec.enc` on sample instances runs.

## Size bounds

Per node, the encoding spends:
- `2 + (2 * bits + 4) = 2 * bits + 6` bits for a pattern node;
- `2 + (2 * Nat.size a + 2) = 2 * Nat.size a + 4` bits for a node of `source`/`target`.

`Problem.size` charges `1 + bits` (respectively `1 + Nat.size a`) per node. The encoding
therefore costs between 1 and 6 times what `size` charges, node by node. `weight_le_mul`
lifts such node-by-node bounds to whole trees. So:

- `enc_length_le`: `(enc i).length ≤ 6 * (size i + 1) ^ 1`, i.e. `c = 6`, `d = 1`;
- `size_le_enc`: `size i ≤ 1 * ((enc i).length + 1) ^ 1`, i.e. `c = 1`, `d = 1`.

The encoding length and `Problem.size` are therefore linearly equivalent. Polynomial time in
the length of `enc i` is the same as polynomial time in `Problem.size i`, which counts the
nodes of the four trees plus the binary lengths of all labels and variable names.

## Choices made

- **Custom encoding rather than the library's generators.** The library's `enc_inductive` /
  `derive_encoding` handle directly recursive constructor fields, but `OTree` is nested: its
  children sit inside a `List`. So the tree code is written by hand, with proofs of
  injectivity and of the length bounds.
- **Binary numbers.** Labels and variable indices are written in binary rather than unary,
  matching `Problem.size`, which charges their bit length. Doubling the bits (`true, b`) plus
  a two-bit terminator is a simple prefix-free binary code with linear overhead.
- **Instances with ill-formed patterns are encoded too.** `Problem.Instance` carries only
  data. Well-formedness, the condition that head variables occur in the body, and the
  at-most-once restriction on interval variables are all part of `Problem.IsYes`. `enc` codes
  every instance, including those that break these conditions; such instances are
  no-instances of the set in `MainStatement`.
- **No separate alphabet.** In line with `Problem.NOTES.md`, the alphabet `Σ` and the
  variable sets are not encoded separately: they consist of the labels and variables that
  occur in the trees.
- **Field order.** The four trees are encoded in the declaration order of
  `Problem.Instance` (`body`, `head`, `source`, `target`). Any fixed order would give the
  same bounds.

## What changed from the previous statement

The previous statement was rejected by the lint of the encoding (scripts/EncodingLint.lean). Its
encoding uses `List.flatMap`, `Nat.bits` and concatenation (`++`), so the encoding does more than
write the instance down, and the statement had no decoder.

**The encoding is unchanged.** `natCode`, `plabelCode`, `encTree`/`encForest`, `encode`, `enc`,
and the proofs `enc_length_le` and `size_le_enc` are the same as before. The fault cannot be
removed without replacing the encoding. `OTree` is a nested inductive type, with children
inside a `List`, so no encoding of the library applies to it directly. A tree code written down
by constructors alone also needs the codes of the children joined together, and the linter
counts that as concatenation. So the statement keeps the encoding and adds a decoder, the second
way to pass the check. `Spec.lean` now also imports `Coding`.

## The decoder `Spec.dec : List Bool → Option Problem.Instance`

`dec` reads a word from left to right. Each reader returns the value it read together with
the **number of bits it read**. The caller continues on the word with those bits dropped
(`List.drop`), never on a word assembled by the reader.

1. **`decNat`** reads a `natCode`. A pair `true, b` contributes a bit `b`, least significant
   first: the value becomes `Nat.bit b n`, where `n` is the value of the rest. The pair
   `false, false` ends the number, with value `0`. Any other start fails. This is a structural
   recursion on the word, with one recursive call per path.
2. **`decPLabel`** reads the two-bit kind tag, then a `decNat`.
3. **`forestStep` / `decForest`** read a list of trees followed by its closing `false`, which
   is the code `encForest lc cs ++ [false]`. On `true`, the reader reads a label with `ld`,
   the children by a recursive call (up to and including their closing `false`), and the
   following siblings by a second recursive call on the word that is left. On `false`, it
   returns the empty list and has read 1 bit. This recursion makes two calls per path and is
   not structural on the word. It is therefore written with `Coding.Budget.fix`
   (`decForest ld w = Coding.Budget.fix (forestStep ld) w`).
4. **`decTree`** reads `true`, a label, and then the children with `decForest`. The children
   are started by `Coding.Budget.run … w.length`: the budget is the length of the word that
   `decTree` is given, which the linter accepts as a count.
5. **`dec`** reads `body` and `head` with `decTree decPLabel`, then `source` and `target` with
   `decTree decNat`, each on the word left by the previous one. `dec` does not check that the
   whole word has been read. It only has to invert `enc`; how it behaves on words that are not
   codes is not part of the statement.

The readers of numbers and labels are passed to `decTree`/`decForest` as a parameter `ld`.
This mirrors the parameter `lc` of `encTree`/`encForest`.

### Proofs (`dec_enc`)

- `decNat_bitsCode`, `foldr_bit_bits` (`n.bits.foldr Nat.bit 0 = n`, proved by
  `Nat.binaryRec'` and `Nat.bits_append_bit`) and `decNat_natCode`: for every `r`,
  `decNat (natCode n ++ r) = some (n, (natCode n).length)`.
- `decPLabel_plabelCode`: the same for pattern labels.
- `forest_spec`: for every depth bound `d` and budget `n` that are at least
  `OTree.weightList (fun _ => 2) cs + 1`, the budgeted reader at
  `encForest lc cs ++ false :: r` returns `(cs, (encForest lc cs).length + 1)` and spends exactly
  that many units. One unit is spent per node of `cs` and one per closing `false` (one per node
  and one for `cs` itself). The proof is by induction on `d`.
- `decTree_encTree`: the budget `w.length` suffices. The code of the children is at least
  `2 · (number of nodes)` long, because each node costs `2 + (lc a).length` bits
  (`weightList_le_mul`, `length_encForest`).
- `dec_enc`: the four readers are chained.

### Time lint

`scripts/lint-sides` is `dec` because the statement is a hardness statement. On the decoder,
scripts/EncodingTimeLint.lean reports `RECOK` for `Spec.decNat` (accepted structural
recursion), `BUDGET` for `Spec.decForest` (recursion on a budget), and no flag. The only counts
used are `List.length` of words. No theorem of the namespace `Spec.Bound` is needed. The linter
does flag the mutual recursion `encTree`/`encForest` of the encoder (field `enc`), but the
encoder side is not required for hardness.
