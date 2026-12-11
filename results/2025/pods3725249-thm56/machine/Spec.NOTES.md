# Notes on `Spec.lean`

`Spec.lean` encodes the instances of the two problem families of `Problem.lean` as bit strings,
proves that the code lengths are polynomially related to the sizes `Problem.size` and
`Problem.msSize`, and states `MainStatement` exactly in the required form. The encodings are
built from the library's encodings in `Turing.MultiTapeTM` (`encNat`, `encPair`, `encList`,
`encBits`, `frame`). Every encoder is a computable definition, and `#eval` runs it.

## Building blocks from the library

* `encNat m = Nat.bits m`: the binary digits of `m`, least significant first. `0` is the empty
  word. Its length is `Nat.size m`. This is also the output encoding used in `MainStatement`,
  and `bitGraph` uses it for the bit index.
* `frame w`: every bit `b` of `w` becomes `true, b`, and a final `false` is added. A framed word
  is self-delimiting, and `(frame w).length = 2·|w| + 1`.
* `encPair e₁ e₂ (x, y) = frame (e₁ x) ++ e₂ y`.
* `encList e [x₁, …, xₘ] = frame (e x₁) ++ … ++ frame (e xₘ)`.
* `encBits`: a list of Booleans encoded as itself.

## The encodings

1. **Facts** (`Spec.encFact`). A fact `(R, a, b)` is encoded as
   `encPair encNat (encPair encNat encNat) (R, (a, b))`, that is,
   `frame(bin R) ++ frame(bin a) ++ bin b`. Its length is
   `2·size R + 1 + 2·size a + 1 + size b`.

2. **Finite sets of facts** (`Spec.codeList`, `Spec.encSet`). A `Finset` has no order, so a
   canonical one is needed to obtain a function. The set is mapped to the finite set of its fact
   codes (`Finset.map encFact`). These codes are sorted increasingly in Mathlib's lexicographic
   order on `List Bool` (`false < true`, and a proper prefix comes first), using `Finset.sort`.
   The resulting list of words is encoded with `encList encBits`, i.e. each code is framed and the
   framed codes are concatenated. The order depends only on the set, so equal sets give equal
   codes. Injectivity holds because the sorted list determines the set of codes
   (`Finset.sort_eq`), and `encFact` and `encList` are injective. The set is a set, so no fact
   occurs twice in the code.

3. **Instances of `SVC_q^w`** (`Spec.enc`). An instance `(Dn, Dx, α)` is encoded as
   `encPair encSet (encPair encSet encFact) (Dn, (Dx, α))`, that is,
   `frame(encSet Dn) ++ frame(encSet Dx) ++ encFact α`. Every `Problem.Instance` has a code,
   including ill-formed ones (`Dn ∩ Dx ≠ ∅`, `α ∉ Dn`, relation names outside the schema). On
   these inputs `Problem.count` is `0`. The encoding does not check `Problem.Valid`.

4. **Databases** (`Spec.encMS`). The instances of the second family are databases
   (`Problem.MSInstance = Finset Fact`). They are encoded by `encSet`, as in item 2.

The query and the weight function (`Problem.Param`) are fixed and are not encoded (data
complexity). This matches `Problem.size` and `Problem.msSize`, which do not measure them.

## Length bounds

Write `fs = Problem.factSize`, and recall `bitLen m = max 1 (size m)`. So
`size m ≤ bitLen m ≤ size m + 1` and `fs f ≥ 3`. Then:

* `|encFact f| ≤ 3·fs f` and `fs f ≤ |encFact f| + 3` (`encFact_le`, `factSize_le`);
* `|encSet s| = ∑_{f ∈ s} (2·|encFact f| + 1)` (`length_encSet`), so
  `|encSet s| ≤ 7·∑_{f ∈ s} fs f` and `∑_{f ∈ s} fs f ≤ 3·|encSet s|`;
* `|enc I| = 2·|encSet Dn| + 1 + 2·|encSet Dx| + 1 + |encFact α|`.

The four required bounds therefore hold with degree `d = 1`:

| Theorem | Constants |
|---|---|
| `enc_length_le` | `|enc I| ≤ 16·(size I + 1)` |
| `size_le_enc` | `size I ≤ 3·(|enc I| + 1)` |
| `encMS_length_le` | `|encMS D| ≤ 7·(msSize D + 1)` |
| `msSize_le_encMS` | `msSize D ≤ 3·(|encMS D| + 1)` |

So the encodings are linear in the sizes of Problem.lean, in both directions.

## Decoding

The encodings are standard and easy to parse in polynomial (indeed linear) time. A framed word
is read pair by pair until its terminating `false`. A set code is a sequence of framed fact
codes. A fact code is two framed numbers followed by a final number, which is the remainder of
the frame that contains it. A decoder can also check that a word is a code: every frame is well
formed, and the fact codes of a set are strictly increasing. This is not proved in Lean, because
no statement here needs it.

## The statement

`MainStatement` is the definition required by the task, copied verbatim (as checked by
`scripts/CheckSpec.lean`). For every value `q` of the fixed part, it reads: if `Problem.msCount q`
(counting minimal supports, with databases encoded by `encMS` and the output in binary with
`encNat`) is computable in polynomial time with an oracle for the bit graph of `Problem.count q`
under `enc`, then `Problem.count q` is `#P`-hard. Hardness means that every `#P` function (with
any encoding of its instances) is computable in polynomial time with an oracle for the bit graph
of `Problem.count q` under `enc`, with binary output.

* **Reversibility.** The hypothesis expresses that `w` is reversible for `q`. `Problem.NOTES.md`
  (item 2 and the addition of 2026-11-20) explains why this hypothesis is about counting minimal
  supports.
* **Tractability of `w`.** `w` is not assumed tractable, as `Problem.Param` allows every
  `w : ℕ → ℕ → ℚ` (Problem.NOTES.md, item 2). This hypothesis is not stated, so the statement
  claims hardness for every such `w`. As the task says, the strength of the claim is fixed.
* **Output.** The bits queried are those of `Problem.count q`, the natural-number code
  `encodeRat` of the rational score (Problem.NOTES.md, item 6). `encNat` writes the number in
  binary.
* **Additional imports.** `Spec.lean` imports the cslib-frontier modules defining
  `ComputableInPolyTimeWithOracle`, `bitGraph`, `SharpP` and `HardUnder`. Nothing else is
  imported.
