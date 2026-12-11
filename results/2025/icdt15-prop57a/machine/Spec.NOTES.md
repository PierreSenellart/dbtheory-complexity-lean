# Notes on Spec.lean

`Spec.lean` states Proposition 5.7, first sentence, of ten Cate, Kolaitis and Lutz, *Query
Repairs*: "Testing whether edit-dist(q₁, q₂) ≤ n (on input q₁, q₂, n) is DP-hard and in Σᵖ₂".
The problem `{i | Problem.IsYes i}` is the one defined in `Problem.lean`. The statement has two
parts:

- membership in `Cslib.Complexity.SigmaP 2 Spec.enc`, the second level of the polynomial
  hierarchy, defined through alternating polynomial-time verifiers;
- `Cslib.Complexity.DPHard Spec.enc`, meaning every language in `DP` (intersections of an NP and a
  coNP language), under any injective binary encoding, reduces to the problem by a
  polynomial-time many-one reduction.

Both classes are taken from cslib-frontier as they are (`Classes/PH.lean` and `Classes/DP.lean`).
They are the textbook classes, and the reductions are the standard Karp reductions, which is what
"DP-hard" means in the paper. As the task requires, the upper and lower bounds are stated
together and do not meet.

## The encoding `Spec.enc`

The encoding is built only from the library's standard encoding combinators
(`Turing.MultiTapeTM`):

| Object | Encoding |
|---|---|
| natural number (relation symbol, variable, bound `n`) | `encNat`: binary, least significant bit first (`Nat.bits`). `0` is the empty word. |
| list | `encList e`: the concatenation of `frame (e x)` over the elements. |
| pair | `encPair e₁ e₂`: `frame (e₁ a) ++ e₂ b`. |
| fact `R(a₁,…,a_m)` = `(R, [a₁,…,a_m])` | `Spec.encFact = encPair encNat (encList encNat)` |
| CQ `(answerVars, body)` | `Spec.encCQ`, declared with `enc_structure`: the fields `answerVars : encList encNat` and `body : encList encFact`, i.e. `frame (encList encNat answerVars) ++ encList encFact body`. |
| instance `(q₁, q₂, n)` | `Spec.enc`, declared with `enc_structure`: the fields `q1 : encCQ`, `q2 : encCQ`, `bound : encNat`, i.e. `frame (encCQ q₁) ++ frame (encCQ q₂) ++ encNat n`. |

`frame w` writes each bit `b` of `w` as `true, b` and appends `false`. Its length is
`2 * |w| + 1`, and it makes concatenations uniquely decodable. Injectivity of `Spec.enc` comes
from the combinators, so `Spec.enc` is a genuine embedding `Problem.Instance ↪ List Bool`. It is
a computable definition: the check script compiles a definition that uses it.

### Choices made

1. **Binary numbers.** Relation symbols, variables and the bound `n` are written in binary. This
   matches `Problem.size`, which counts each of them by the length of its binary representation.
   It also matches Problem.NOTES.md, which reads the bound `n` as binary because the paper does
   not say it is unary.
2. **Lists and pairs.** Lists and pairs are encoded by the library's `encList` / `encPair`
   (framing), not by a custom scheme. These are the encodings for which the library supplies
   polynomial-time combinator rules. `enc_structure` is the library's command for structures. It
   also generates the field-projection and constructor rules (`Spec.enc_q1_polyTime`, …) for the
   two structures `Problem.CQ` and `Problem.Instance`.
3. **Field order.** The order is the declaration order of the structures in `Problem.lean`:
   answer variables before body, and `q₁`, `q₂`, `n`. A fact is encoded relation symbol first,
   then its argument list.
4. **Lists are encoded as given.** The body is encoded as the list given in the input, including
   repeated atoms and their order. No normalization happens: `Problem.IsYes` reads the body as a
   set, and the encoding only has to be injective on `Problem.Instance`.
5. **Malformed inputs are still instances.** Inputs that are not well formed (unsafe queries,
   repeated answer variables, mismatched arities or schemas) are elements of `Problem.Instance`
   and are encoded like any other. `Problem.IsYes` classifies them as no-instances. Bit strings
   that are not in the image of `Spec.enc` are not instances at all. This follows the library's
   convention that languages are sets of instances, with `enc` an injective encoding.

## Size bounds

Write `|w|` for the length of a word and `sz m = Nat.size m = |encNat m|`. Two facts are used:
`sz m ≤ numSize m` and `numSize m ≤ sz m + 1`. Here `numSize m = Nat.log2 m + 1` is
`Problem.numSize`, and the facts follow from `Nat.log2_lt` and `Nat.lt_size_self`. From them, by
induction on lists, we get:

- `|encFact f| ≤ 3 · factSize f` and `factSize f ≤ |encFact f| + 1`;
- `|encCQ q| ≤ 7 · cqSize q` and `cqSize q ≤ |encCQ q| + 1`;
- `|enc i| ≤ 15 · (size i + 1)` (`enc_length_le`, with `c = 15`, `d = 1`);
- `size i ≤ 3 · (|enc i| + 1)` (`size_le_enc`, with `c = 3`, `d = 1`).

The encoding length and `Problem.size` are therefore linearly related. Polynomial time with
respect to `Spec.enc` is the same as polynomial time in the paper's input size.

## Other declarations

`Spec.length_encNat`, `Spec.size_le_numSize`, `Spec.numSize_le_size`, `Spec.length_encFact*`,
`Spec.length_encCQ*`, `Spec.length_enc` and the list lemmas are the auxiliary length
computations behind the two bounds. `MainStatement` is stated at top level, exactly in the
required form. It is neither proved nor assumed.
