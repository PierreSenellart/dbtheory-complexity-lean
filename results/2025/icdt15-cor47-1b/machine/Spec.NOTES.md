# Notes on `Spec.lean`

`Spec.lean` states Corollary 4.7(1), second sentence, of ten Cate, Kolaitis, Lutz, *Query
Repairs*: "For inputs consisting of a bounded number of examples, [⪯^cod-generalization-existence]
is coNP-complete." The fixed part is the bound `b : Problem.Param` on `|E⁺| + |E⁻|`, as in
`Problem.lean`.

## The statement

`MainStatement` is the required definition, word for word:

* `∀ q, {i | Problem.IsYes q i} ∈ coNP Spec.enc`. For every bound `b`, the problem is in coNP.
  This is `Cslib.Complexity.coNP`: the complement has a polynomial-time verifier with
  polynomial-length certificates, relative to `Spec.enc`.
* `∃ q, coNPHard Spec.enc {i | Problem.IsYes q i}`. For some bound `b`, the problem is coNP-hard
  under polynomial-time many-one reductions (`Cslib.Complexity.coNPHard`, which is
  `PolyTimeHard @coNP`). Every coNP problem reduces to it, whatever the encoding of its instances.

The statement is not proved and is not assumed anywhere.

## The encoding `Spec.enc`

The encoding is built from the library's standard encoders in `Turing.MultiTapeTM`:

* `encNat`: a natural number written in binary, least significant bit first (`Nat.bits`). The
  number `0` is the empty word.
* `frame w`: each bit `b` of `w` becomes `true, b`, and a final `false` closes the word. This
  makes concatenated words uniquely decodable.
* `encList e`: the concatenation of the framed encodings of the list's elements.
* `encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b`.

The components are then encoded as follows:

| Object | Encoding |
|---|---|
| Relation symbol, variable, value (`ℕ`) | `encNat` |
| Tuple (`List ℕ`): answer variables, atom or fact arguments, example tuple | `encList encNat` |
| Fact or atom `(R, args)` (`Spec.encFact`) | `encPair encNat (encList encNat)` |
| Finite set (`Spec.encFinset e`) | `encList encBits` of the list of encodings `e a` of the elements, sorted lexicographically (`List.instLinearOrder` on `List Bool`) |
| Database instance (`Spec.encDB`) | `encFinset encFact` |
| Data example `(I, a)` (`Spec.encExample`) | `encPair encDB (encList encNat)` |
| CQ (`Spec.encCQ`) | `encPair (encList encNat) (encList encFact)` applied to `(head, body)` |
| Instance `(q, E⁺, E⁻)` (`Spec.enc`) | `encPair encCQ (encPair (encFinset encExample) (encFinset encExample))` applied to `(query, pos, neg)` |

## Choices

1. **Library encoders.** I used `encNat`, `encList`, `encPair` and `encBits` rather than a custom
   bit format. They are the encoders the library's polynomial-time machinery
   (`ComputableInPolyTime`, the `polytime` tactic, `ListEncoding` and `PairEncoding` instances)
   is built around.
2. **Finite sets.** A `Finset` has no order of its own. `encFinset` first maps the set into
   `Finset (List Bool)` through the (injective) element encoder. It then sorts the encoded words
   with `Finset.sort` in the lexicographic order of `List Bool`, and encodes the sorted list as a
   list of framed bit words. The result does not depend on how the set is represented
   internally. Injectivity follows from `Finset.sort_toFinset` and the injectivity of
   `Finset.map`. Sorting the encoded words, not the elements, avoids needing a linear order on
   `ℕ × List ℕ` or on data examples. Each element is encoded once, so the length is
   `∑_{a ∈ s} (2·|e a| + 1)`.
3. **Structures.** `CQ` and `Instance` are encoded via their fields as nested pairs, in
   declaration order: `(head, body)` and `(query, (pos, neg))`. The body of a CQ is a `List`, so
   it is encoded in its given order, repetitions included, as in `Problem.lean`.
4. **No well-formedness in the encoding.** Every value of `Problem.Instance` has an encoding,
   including ill-formed ones (mixed arities, unsafe queries, wrong tuple lengths). Those are
   no-instances of `Problem.IsYes`, as `Problem.NOTES.md` explains. The encoding does not record
   the bound `b`, which is the fixed part, not part of the input.
5. **Computability.** `Spec.enc` is an ordinary computable Lean definition (it is compiled by
   `scripts/CheckSpec.lean`). I evaluated it on a sample instance: two instances whose finite sets
   were written in different orders got the same encoding.

## Length bounds

Write `L` for encoding length and `S` for the corresponding `Problem` size function. The proof
checks the following linear bounds, level by level. It uses `|encNat n| = Nat.size n` and
`Problem.bits n = max 1 (Nat.size n)`.

| Level | `L ≤ …` | `S ≤ …` |
|---|---|---|
| number | `bits n` | `L + 1` |
| tuple | `2·tupleSize` | `2·L + 1` |
| fact | `3·factSize` | `2·L` |
| database | `7·dbSize` | `L + 1` |
| example | `15·exampleSize` | `2·L` |
| set of examples | `31·Σ exampleSize` | `L` |
| CQ | `7·cqSize` | `L + 1` |
| instance | `62·size` | `L + 1` |

So `Spec.enc_length_le` holds with `c = 62, d = 1`, and `Spec.size_le_enc` holds with
`c = 1, d = 1`. Each level of nesting at most doubles the length because of framing, which is
where the constant comes from. The nesting depth is fixed, so both bounds are linear. Only the
standard axioms `propext`, `Classical.choice` and `Quot.sound` are used.
