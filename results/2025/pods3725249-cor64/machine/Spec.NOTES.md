# Notes on `Spec.lean`

`Spec.lean` states Corollary 6.4 of the paper (Corollary 32 of the full version): `SVC^w_ACQ` is
`#P`-hard for every reversible weight function `w`. The statement is `MainStatement`, with the
exact form the task prescribes. This file explains the encodings `Spec.enc` and `Spec.encMS`
and the choices made in them.

## The statement

For each weight function `q : Problem.Param`:

* **Hypothesis (reversibility of `q`).** `Problem.msCount q` is in
  `ComputableInPolyTimeWithOracle (bitGraph Spec.enc (Problem.count q)) · Spec.encMS encNat`.
  This means it can be computed in polynomial time by an oracle machine that, on a query
  `encPair Spec.enc encNat (I, i)`, learns bit `i` of `Problem.count q I`. Its inputs are encoded
  by `Spec.encMS` and its output is binary (`encNat`). This is the paper's definition of
  reversibility: the number of minimal supports, `#ms_q(D)`, can be computed in polynomial time
  with an oracle for `SVC^w`. The oracle answers through the natural number `count`. `count`
  and the rational value determine each other in polynomial time (see Problem.NOTES.md).
* **Conclusion.** `HardUnder … @SharpP (Problem.count q)`. For every type `α`, encoding
  `enc : α ↪ List Bool` and `f ∈ SharpP enc`, `f` can be computed in polynomial time (output in
  binary) with an oracle for the bits of `Problem.count q` under `Spec.enc`. This is `#P`-hardness
  under polynomial-time Turing reductions, the notion the paper uses.

## Encodings

All encodings are built from the library's combinators in
`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings`:

* `encNat n = n.bits`: binary, least significant bit first; `encNat 0 = []`.
* `encSum l r`: one tag bit (`false` for `inl`, `true` for `inr`) followed by the payload.
* `frame w`: each bit `b` of `w` becomes `[true, b]`, followed by `[false]`. Its length is
  `2|w| + 1`.
* `encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b`.
* `encList e l`: the concatenation of `frame (e a)` over the elements `a` of `l`.

On top of these:

| Lean | Encoding |
|---|---|
| `Spec.encTerm` | `Term.var x ↦ false :: encNat x`, `Term.const c ↦ true :: encNat c` (i.e. `encSum encNat encNat` after `termToSum`) |
| `Spec.encAtom` | `encPair encNat (encList encTerm) (rel, args)` |
| `Spec.encFact` | `encPair encNat (encList encNat) (rel, args)` |
| `Spec.enc` | `encPair (encList encAtom) (encPair (encList encFact) (encPair (encList encFact) encFact)) (query, (endo, (exo, fact)))` |
| `Spec.encMS` | `encPair (encList encAtom) (encList encFact) (query, db)` |

Each map is injective because the combinators are embeddings and the maps from the structures to
the tuples are injective. Each is a computable definition (the check script compiles both
encoders).

### Choices

* **Library combinators rather than a custom bit format.** The encodings are compositions of
  `encNat`, `encSum`, `encPair` and `encList`. The library already provides decoders and
  polynomial-time projections for these, which keeps the encodings standard.
* **Exactly the data of the instance.** The code holds exactly the fields of
  `Problem.Instance` (resp. `Problem.MSInstance`), in order, and the lists keep their order and
  repetitions. So every value of the type has its own code, including inputs that are not
  well-formed. On those, `count` and `msCount` are `0` by definition (Problem.NOTES.md). Nothing
  about well-formedness (schema, partition, `α ∈ Dn`, acyclicity) goes into the encoding.
* **Terms.** Variables and constants share the type `ℕ` of names. The tag bit of `encSum` keeps
  them apart, matching the tag bit counted in `Problem.Term.size`.
* **Order of the fields.** `enc` nests the pairs to the right: query, `Dn`, `Dx`, then `α`.
  `encMS` is query, then database.
* **The weight function is not encoded.** It is the fixed part of the problem (`q` in
  `MainStatement`), not part of the input.

## Length bounds

The length of each code is linear in the size of `Problem.lean`, in both directions. The proofs
are `enc_length_le`, `size_le_enc`, `encMS_length_le` and `msSize_le_encMS`, all with `d = 1`.

* `(encNat n).length = n.size`, and `bitLength n = max n.size 1`. So
  `bitLength n ≤ 2(encNat n).length + 1 ≤ 3·bitLength n`.
* `(encTerm t).length = 1 + size(name)`. So `Term.size t ≤ 2|encTerm t| + 1 ≤ 3·Term.size t`.
* `Atom.size a ≤ 2|encAtom a| + 1 ≤ 7·Atom.size a`, and the same holds for facts
  (`Fact.size f ≤ |encFact f| + 1` and `|encFact f| ≤ 3·Fact.size f`).
* For lists, `|encList e l| = ∑ (2|e a| + 1)`. The per-element bounds therefore add up
  (`length_encList_le`, `le_length_encList`).
* The constants are: `|enc I| ≤ 14·(size I + 1)` and `size I ≤ |enc I| + 1`, and the same for
  `encMS` with `msSize`.
