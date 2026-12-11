# Notes on Spec.lean

Paper: N. Francis, *View-Based Query Determinacy for Walk-Based Semantics*, ICDT 2026.
Result: Theorem 1. For each of the all-walks, trail and shortest walk semantics, determinacy
for regular path queries and views is PSpace-hard, even when every automaton is deterministic.

## The statement

```lean
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.PSPACEHard Spec.enc {i | Problem.IsYes q i}
```

`q` ranges over `Problem.Param = Problem.Semantics`, so the statement covers all three
semantics. `Cslib.Complexity.PSPACEHard encB B` is `PolyTimeHard @PSPACE encB B`. It says that
every problem in `PSPACE`, under any encoding of its instances, reduces to `B` under `encB` by
a polynomial-time many-one reduction. This is the standard notion of PSpace-hardness. The
determinism restriction and the well-formedness of instances are part of
`Problem.IsYes` (see Problem.NOTES.md). The statement uses no other hypotheses.

## The encoding `Spec.enc : Problem.Instance ↪ List Bool`

The encoding is built from the library's standard encodings in
`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings`, as the library manual
recommends:

* `frame w` writes each bit `b` of `w` as `true, b` and ends with `false`, so it has length
  `2|w| + 1`;
* `encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b`;
* `encList e [a₁, …, aₙ] = frame (e a₁) ++ … ++ frame (e aₙ)`;
* `encNat n = Nat.bits n`, binary and least significant bit first, of length `Nat.size n`;
* `encUnary n` is `n` copies of `true`;
* `encBits` is the identity on bit strings.

These are combined as follows:

* **Finite sets** (`Spec.encFinset e`): a `Finset α` is encoded by encoding every element with
  `e`, sorting the resulting bit strings in the lexicographic order of `List Bool`, and writing
  the sorted list with `encList encBits`. Sorting makes the result independent of how the
  `Finset` is represented, so the function is well defined and computable. It is injective
  because the set of encoded elements is the `toFinset` of the sorted list, and `Finset.map`
  along an embedding is injective. The length is `∑_{x ∈ s} (2|e x| + 1)`.
* **Transitions** (`Spec.encTriple`): `(q, a, p)` is encoded as
  `encPair encNat (encPair encNat encNat)`, that is, as three binary numbers.
* **Automata** (`Spec.encAut`): `(numStates, trans, initial, final)` is encoded as
  `encPair encUnary (encPair (encFinset encTriple) (encPair (encFinset encNat) (encFinset encNat)))`.
  The number of states is in **unary** and every state or symbol occurring in Δ, I or F is in
  **binary**. This matches `Problem.Automaton.size` (Problem.NOTES.md, choice 3), which counts
  `|S|` in unary and identifiers in binary.
* **Instances** (`Spec.enc`): `(numSymbols, view, query)` is encoded as
  `encPair encUnary (encPair (encList encAut) encAut)`. The size of the alphabet is in
  **unary**, as in `Problem.size`. The view is the framed list of its encoded automata, and
  the query automaton comes last.

The tuple maps `Spec.autToTuple` and `Spec.instToTuple` send a structure to the tuple of its
fields and are proved injective. The encoders are compositions of these embeddings
(`Function.Embedding.trans`), so injectivity is part of the definition. Every component is
computable. `Finset.sort` is merge sort on the underlying multiset, and `List Bool` has a
decidable linear order.

Ill-formed and nondeterministic instances are encoded in the same way as all other
instances. `Problem.IsYes` makes them no-instances, and the encoding does not treat them
specially.

## Size bounds

Write `bits n = max 1 (Nat.size n)` as in Problem.lean. Then `|encNat n| = Nat.size n`, so
`|encNat n| ≤ bits n ≤ |encNat n| + 1`. From the exact lengths of the encodings:

* `enc_length_le` holds with `c = 100`, `d = 1`. Each transition costs at most
  `9 (bits q + bits a + bits p)` bits, each initial or final state at most `3 · bits`, and an
  automaton at most `20 · Automaton.size`. One framed automaton in the view costs at most
  `41 · Automaton.size`. In total, `|enc I| ≤ 100 (size I + 1)`.
* `size_le_enc` holds with `c = 1`, `d = 1`. Each summand of `Automaton.size` is bounded by
  the corresponding part of `encAut A`: the frames pay for the `+1` of each binary length and
  for the constant `+1`. So `Automaton.size A ≤ |encAut A|` and `size I ≤ |enc I|`.

So the encoding length and `Problem.size` are linearly related in both directions. Both bounds
are proved in full in Spec.lean (`Spec.enc_length_le`, `Spec.size_le_enc`).

## Choices

1. **Unary counts.** `numSymbols` and `numStates` are encoded in unary, because
   `Problem.size` counts them in unary. A binary encoding would make `size_le_enc` false,
   because an instance with many states and no transitions would have size exponential in its
   encoding length.
2. **Binary identifiers.** States and symbols that occur in Δ, I and F are encoded in binary,
   because `Problem.size` counts them by their binary length.
3. **Canonical order of sets.** Finite sets are written in sorted order of their encoded
   elements, so that the encoding is a function of the set and not of its representation.
4. **Self-delimiting framing.** All components except the last are framed with the library's
   `frame`, so the encoding can be parsed and is injective. The `encPair`/`encList` layout is
   the library's standard tuple and list layout.
5. **No validity bits.** The encoding does not record well-formedness or determinism. These
   are properties of the instance, and `Problem.IsYes` checks them.
