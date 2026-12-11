# Notes on `Spec.lean`

`Spec.lean` states Theorem 3.3 of Standke–Kimelfeld, *Tractability Frontiers of the
Shapley Value for Aggregate Conjunctive Queries*, for the problem family defined in
`Problem.lean`. It contains:

* `Spec.enc : Problem.Instance ↪ List Bool`, the encoding of instances as bit strings;
* `Spec.enc_length_le` and `Spec.size_le_enc`, which show that the length of the encoding
  and `Problem.size` are each bounded by a polynomial in the other. Both bounds are linear;
* `MainStatement`, the statement, in exactly the form the task requires.

## The encoding

All the building blocks come from the library (`Turing.MultiTapeTM`). All of them are
computable definitions.

* **Natural numbers** (relation names and constants): `encNat n = n.bits`. This is the
  binary representation, least significant bit first. It has `Nat.size n` bits, so `0` is
  the empty string.
* **Framing**: `frame w` doubles every bit of `w` and appends an end marker. Its length is
  `2|w| + 1`. Framing makes concatenations uniquely decodable.
* **Pairs**: `encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b`.
* **Lists**: `encList e [x₁, …, x_m] = frame (e x₁) ++ … ++ frame (e x_m)`.
* **A fact** `R(a₁, …, a_k)`, i.e. `(R, [a₁, …, a_k]) : ℕ × List ℕ`:
  `encFact = encPair encNat (encList encNat)`. The relation name is written in binary and
  framed, followed by the list of constants, each written in binary and framed.
* **An instance** `⟨endo, exo, fact⟩`: it is first sent to the triple
  `(endo, (exo, fact))` by the equivalence `Spec.toTriple`, and then encoded with
  `encPair (encList encFact) (encPair (encList encFact) encFact)`. The result is the framed
  list of endogenous facts, then the framed list of exogenous facts, then the fact `f`.

The encoding is injective because it is a composition of an equivalence with the
library's embeddings.

### Choices

1. **Lists are encoded as given.** `endo` and `exo` are lists, and the encoding keeps their
   order and any repeated elements. This is what makes `enc` injective on
   `Problem.Instance`, which is a structure of lists. `Problem.size` also counts repeated
   facts, so the size bounds hold with repetitions.
2. **No validity check in the encoding.** Every instance is encoded, whether or not it is
   `Problem.Valid` for a given parameter. On an invalid instance `Problem.count` is `0`. The
   parameter (schema, query, `c`, `α`) is fixed and is not part of the encoding.
3. **Binary numbers.** Numbers are written in binary, which matches `Problem.bitLength`.
   One difference: `encNat 0` is empty, whereas `bitLength 0 = 1`. The framing adds a
   constant overhead to each number, so the two measures stay within a constant factor of
   each other.
4. **Library encodings.** Using `encNat`, `encPair` and `encList` makes the encoding the
   same as the one used throughout the library's complexity classes, together with their
   decoders. The output encoding in `MainStatement` is `encNat`, as the task specifies. The
   oracle `bitGraph Spec.enc (Problem.count q)` contains the words
   `encPair Spec.enc encNat (I, i)` such that bit `i` of `count q I` is `1`.

### Size bounds (proved in `Spec.lean`)

For a fact `g`, `|encFact g| = 2·size(R) + 1 + Σᵢ (2·size(aᵢ) + 1)`, where `size` is
`Nat.size`. From `size n ≤ bitLength n ≤ size n + 1`:

* `|encFact g| ≤ 2·factSize g` and `factSize g ≤ 2·|encFact g|`;
* `|encList encFact l| ≤ 5·Σ factSize` and `Σ factSize ≤ |encList encFact l|`;
* `|enc I| = 2|encList endo| + 1 + 2|encList exo| + 1 + |encFact f|`.

Therefore `|enc I| ≤ 22·(size I + 1)` (`enc_length_le`, with `c = 22`, `d = 1`) and
`size I ≤ 2·(|enc I| + 1)` (`size_le_enc`, with `c = 2`, `d = 1`).

## The statement

```
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.HardUnder
    (fun enc f g => Cslib.Complexity.ComputableInPolyTimeWithOracle
      (Cslib.Complexity.bitGraph Spec.enc g) f enc Turing.MultiTapeTM.encNat)
    @Cslib.Complexity.SharpP (Problem.count q)
```

For every parameter `q` (an aggregate CQ satisfying the hypotheses of Theorem 3.3), every
`#P` function, under any encoding of its instances, can be computed by a polynomial-time
oracle machine with binary output. The machine's oracle answers the bits of
`Problem.count q`, with instances encoded by `Spec.enc`.

This is `#P`-hardness under polynomial-time Turing reductions, which is the `FP^#P`-hardness
part of the paper's "FP^#P-complete". The paper says that it proves only hardness, and that
membership follows from standard techniques. `Problem.NOTES.md` describes how
`Problem.count` is related to `Shapley(f, A)[D]` in polynomial time, in both directions.

`MainStatement` is neither proved nor assumed anywhere.
