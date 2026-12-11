# Notes on `Spec.lean`

`Spec.lean` states Theorem 5.15(2), second sentence, of ten Cate, Kolaitis and Lutz, "Query
Repairs" (ICDT 2025; Theorem 5.17(2) in the full version) as `MainStatement`. For every bound
`b : Problem.Param` on the number of examples, `{i | Problem.IsYes b i}` is in `coNP Spec.enc`. For
some bound `b`, it is `coNPHard Spec.enc`, meaning hard for coNP under polynomial-time many-one
reductions (`Cslib.Complexity.coNPHard`, i.e. `PolyTimeHard @coNP`). `MainStatement` is neither
proved nor assumed.

## The encoding `Spec.enc : Problem.Instance ↪ List Bool`

The encoding is assembled from three library encodings in `Turing.MultiTapeTM`:

* `encNat n = n.bits`: binary, least significant bit first (`0` is the empty word);
* `frame w`: each bit `c` of `w` written as `true, c`, then a terminating `false`
  (length `2|w| + 1`);
* `encList e [x₁,…,xₙ] = frame (e x₁) ++ … ++ frame (e xₙ)`;
* `encPair e₁ e₂ (x, y) = frame (e₁ x) ++ e₂ y`.

Layer by layer:

| Object | Encoding |
|---|---|
| natural number (variable, value, relation symbol) | `encNat` |
| list of numbers (answer variables, argument tuple, example tuple) | `encList encNat` |
| `Atom` `⟨rel, args⟩` | `encAtom = encPair encNat (encList encNat)` applied to `(rel, args)` |
| `CQ` `⟨head, body⟩` | `encCQ = encPair (encList encNat) (encList encAtom)` applied to `(head, body)` |
| `Finset α` (given `e : α ↪ List Bool`) | `encFinset e s = encList encBits (sort (s.map e))` |
| `DataExample` `⟨facts, tuple⟩` | `encExample = encPair (encFinset encAtom) (encList encNat)` applied to `(facts, tuple)` |
| `Instance` `⟨query, pos, neg⟩` | `enc = encPair encCQ (encPair (encFinset encExample) (encFinset encExample))` applied to `(query, (pos, neg))` |

Each structure is turned into its tuple of fields by an explicit computable `Equiv`
(`atomEquiv`, `cqEquiv`, `exampleEquiv`, `instanceEquiv`). The encoding is then the composition
of the `Equiv`, as an embedding, with the library pair and list encodings, so it is injective.

## Choices

1. **Numbers in binary.** `Problem.size` counts each number by the length of its binary
   representation, so numbers are encoded in binary with the library's `encNat`. A number `n`
   takes `Nat.size n` bits. `numBits n = max 1 (Nat.size n)` differs from this only for `n = 0`.
2. **Self-delimiting components.** All components except the last of a pair, and all list
   elements, are framed, which doubles their length plus one. The nesting depth is constant,
   so the total blow-up is a constant factor.
3. **Finite sets (`encFinset`).** A `Finset` has no order, and `Atom` and `DataExample` have no
   linear order. To compute a canonical list, each element is encoded first. The resulting
   finite set of bit strings is then sorted in increasing order by Mathlib's lexicographic
   linear order on `List Bool`: `false < true`, and a proper prefix comes before its
   extensions. The sort uses `Finset.sort`, which is computable (merge sort). The sorted list is
   encoded with `encList encBits`, i.e. each element's code is framed. Sorting the codes makes
   the encoding depend only on the set, so it is well defined. It is injective because the
   sorted list determines the set of codes (`Finset.sort_toFinset`), and `Finset.map` along an
   embedding is injective. The facts of a data example and the sets `E⁺` and `E⁻` are encoded
   this way.
4. **Query body as a list.** `CQ.body` is a `List` in `Problem.lean`, so it is encoded in its
   given order, repetitions included, as `encList encAtom`. `Problem.size` also counts
   repetitions (`Problem.NOTES.md`, item 5).
5. **No separate arity or schema information.** As in `Problem.lean`, an atom's arity is the
   length of its argument list, and the schema is implicit. The encoding carries exactly the
   fields of the structures.
6. **The fixed parameter is not encoded.** The bound `b` is a parameter of the family of
   problems `{i | Problem.IsYes b i}`, not part of the instance. Only the `Instance` is encoded.
7. **All instances are encoded,** including ill-formed ones (`Instance.WellFormed` false) and
   those with more than `b` examples. These belong to the instance type, and they are
   no-instances of `IsYes`. Bit strings that are not the code of any instance are not
   instances of the problems: the classes `coNP enc` and the reductions only consider strings
   in the image of `enc`.

## Size bounds

`length_encList`, `length_encFinset` and the `length_enc…` lemmas give the exact encoded
lengths. Comparing each layer with the corresponding size function of `Problem.lean`
(`numBits`, `listSize`, `atomSize`, `cqSize`, `exampleSize`, `size`) gives linear bounds in
both directions:

* `(enc i).length ≤ 52 * size i` (`enc_le`), hence `enc_length_le` with `c = 52, d = 1`;
* `size i ≤ (enc i).length` (`enc_ge`), hence `size_le_enc` with `c = 1, d = 1`.

These two statements, all the lemmas, and the injectivity of the embeddings are proved in full.
They use no `sorry` and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
`Spec.enc` is a computable definition; `scripts/CheckSpec.lean` compiles a definition that
calls it.
