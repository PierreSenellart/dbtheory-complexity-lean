# Notes on `Spec.lean`

`Spec.lean` fixes a binary encoding `Spec.enc : Problem.Instance ↪ List Bool` of the
instances of `Problem.lean`. It proves that the encoding's length and `Problem.size` are
polynomially related, and states Theorem 6.2 of the paper as

    def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}

`Cslib.Complexity.NPHard encB B` (in `CslibFrontier/Computability/Complexity/Reduction.lean`)
says that every problem in `NP`, under any encoding of its instances, reduces to `B` by a
many-one reduction computable in polynomial time on multi-tape Turing machines. The reduction
must be polynomial-time with respect to the source encoding and to `encB`. This is the
standard notion of NP-hardness that the paper uses ("It is NP-hard to decide if …").
`MainStatement` is stated, not proved and not assumed.

## The encoding

The encoding uses only the library's standard encodings from
`CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/`:

| Component | Encoding | Code of a value |
|---|---|---|
| `ℕ` (node indices, denominators) | `encNat` | The binary digits, least significant first (`Nat.bits`). `0` is the empty word, and `n` takes `Nat.size n` bits. |
| `ℤ` (numerators) | `encIntBin` | A sign bit (`true` iff negative) followed by `encNat` of the absolute value. `z` takes `Nat.size z.natAbs + 1` bits. |
| pairs | `encPair e₁ e₂` | `frame (e₁ a) ++ e₂ b`. `frame w` writes every bit `b` of `w` as `true, b` and ends with `false`, so it takes `2·|w| + 1` bits. |
| lists | `encList e` | The concatenation of `frame (e a)` over the elements. |
| structures | `enc_structure` | The fields, in declaration order, as the right-nested tuple `encPair e₁ (encPair e₂ …)`. |

The encodings are defined in this order:

* `Spec.encWeight : Problem.Weight ↪ List Bool` encodes `⟨num, den⟩` as the pair `(num, den)`,
  with `num` in `encIntBin` and `den` in `encNat`.
* `Spec.encEdge : Problem.Edge ↪ List Bool` encodes `⟨src, tgt, weight⟩` as
  `(src, (tgt, weight))`, with `src` and `tgt` in `encNat` and `weight` in `encWeight`.
* `Spec.encInstance : Problem.Instance ↪ List Bool` encodes `⟨bias, edges⟩` as
  `(bias, edges)`, with `bias` in `encList encWeight` and `edges` in `encList encEdge`.
* `Spec.enc` is `Spec.encInstance`.

Each encoding is injective, because `frame` is self-delimiting. The `enc_structure` command
builds the embedding together with its injectivity proof. All of these are ordinary computable
definitions: `#eval Spec.enc ⟨[⟨0,1⟩, ⟨-1,2⟩], [⟨0,1,⟨3,1⟩⟩]⟩` returns a 74-bit word.

## Choices

1. **Library encodings, not a custom format.** `enc_structure`, `encPair`, `encList`, `encNat`
   and `encIntBin` are the encodings the library uses for its other problems (for example
   Knapsack and Clique). `enc_structure` also generates the field-projection and constructor
   rules registered with `fun_prop` (`encWeight_num_polyTime`, `encEdge_mk_polyTime`,
   `encInstance_bias_polyTime`, …). These rules are scoped to the `Spec` namespace.
2. **Binary numbers.** Every number is written in binary. This matches `Problem.size`, which
   counts the binary length of numbers (Problem.NOTES.md, choice 8), and the paper's bit size of
   rational structures (Section 5). Nothing is written in unary.
3. **Integers in sign-magnitude form.** A numerator is written as a sign bit plus its binary
   magnitude (`encIntBin`), the same convention as `Problem.intBits`. Zero has the single code
   `[false]`, so the code is unique.
4. **Rationals stored as given.** A weight is encoded as its stored pair `(num, den)`, without
   reducing the fraction. Distinct pairs denoting the same rational get distinct codes, as
   needed for `enc` to be injective on `Problem.Instance`. A zero denominator can be encoded,
   and such an instance is a no-instance (`WellFormed` fails).
5. **Every instance is encodable.** The encoding covers every value of `Problem.Instance`,
   including ill-formed ones (out-of-range endpoints, duplicate or cyclic edges, wrong numbers
   of sources and sinks). These are no-instances of the problem, as in `Problem.lean`. The
   encoding does not check well-formedness.
6. **Field order.** Fields are encoded in declaration order: biases before edges, and within an
   edge, source, target and weight. `enc_structure` requires this order.
7. **Bias of the input node.** The input node's bias entry is encoded like any other entry.
   It is part of the instance and counts toward `Problem.size` (Problem.NOTES.md, choice 5).

## Size bounds

`Spec.length_encWeight`, `Spec.length_encEdge` and `Spec.length_enc` give the exact lengths:

* `|encWeight w| = 2·(size |num| + 1) + 1 + size den`;
* `|encEdge e| = 2·size src + 1 + 2·size tgt + 1 + |encWeight weight|`;
* `|enc N| = 2·|encList encWeight bias| + 1 + |encList encEdge edges|`, where
  `|encList e l| = Σ_{a ∈ l} (2·|e a| + 1)`.

Here `size` is `Nat.size`. `Problem.bitLen n = max (Nat.size n) 1` differs from it only at
`n = 0`.

Each list element satisfies these bounds:

* `2·|encWeight w| + 1 ≤ 7·w.bits` and `w.bits + 1 ≤ 2·|encWeight w| + 1`;
* `2·|encEdge e| + 1 ≤ 11·e.bits` and `e.bits ≤ 2·|encEdge e| + 1`.

Summing them gives the two required bounds, both linear:

* `Spec.enc_length_le`, with `c = 15` and `d = 1`: `|enc N| ≤ 14·size N + 1 ≤ 15·(size N + 1)`.
* `Spec.size_le_enc`, with `c = 1` and `d = 1`: `size N ≤ |enc N| ≤ |enc N| + 1`. The `+ 1` per
  bias in the bound on `w` covers the `numNodes` term of `Problem.size`.

Both are proved in full. Their axioms are only `propext`, `Classical.choice` and `Quot.sound`.
