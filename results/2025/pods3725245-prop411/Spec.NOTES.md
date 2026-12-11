# Notes on `Spec.lean`

Statement of Proposition 4.11 ("Let L be a reduced language. If there is a gadget Γ for L,
then RES_set(L) is NP-hard") on finite structures, for the problems `Problem.IsYes q` of
`Problem.lean`. The fixed part `q : Problem.Param` gives the alphabet `Σ = Fin q.n` and
the language `q.L`.

## Vocabulary `Spec.L q`

Relational, with function symbols `Empty` and relation symbols `Spec.Rel q.n`:

| symbol | arity | meaning |
|---|---|---|
| `edge a`, one per letter `a : Fin q.n` | 2 | `edge a x y`: the fact `x -a-> y` |
| `foreign` | 2 | `foreign x y`: some fact from `x` to `y` has a label outside `Σ` |
| `marked` | 1 | the marked set; its cardinality is the bound `k` |

The vocabulary depends on `q` only through `q.n`, the size of the alphabet. A letter is a
relation symbol, not an element of the universe. This works because the alphabet is part
of the fixed part.

## The problem `Spec.problem q`

`Spec.Holds q A` holds iff
1. `A` is finite (the library's convention for cardinality thresholds, as in
   `GraphCrawling`);
2. no pair is related by `foreign`; and
3. `ResLe q.L (factsOf q A) |marked|`. Here `factsOf q A ⊆ A × Fin q.n × A` is the
   database `{(x, a, y) | edge a x y}`. `ResLe Lang D k` says that some finite
   `C ⊆ D` with `|C| ≤ k` makes `D \ C ⊭ Q_Lang` (`Problem.Satisfies`, reused verbatim
   from `Problem.lean`, with domain elements in `A` and letters in `Fin q.n`).

Walks, matches and `Q_L` are those of `Problem.lean`, instantiated at the structure's
elements. Isomorphism invariance (`holds_iso`) is proved by transporting the database
along the isomorphism (`resLe_tmap_id`).

## The encoding `Spec.encoding q`

An instance `I = (D, k)` with `D : Finset (ℕ × ℕ × ℕ)` is encoded as follows.

* **Universe** `Univ I = {x // x ∈ adom I} ⊕ Fin (Problem.size I)`:
  * `inl v` for each element `v` of the active domain `adom I`, the set of tails and
    heads of the facts of `D`;
  * `inr j`, for `j < size I`, which are padding elements. They lie in no fact. They
    hold the marked set and make the universe as large as the declared size.
* **Domain elements.** A natural number used as a domain element becomes a universe
  element. Its numeric value is not represented, because the problem depends only on
  equality of elements.
* **Labels.** A fact `(v, a, v')` with `a < q.n` is the tuple `(inl v, inl v')` of
  `edge ⟨a, _⟩`. A fact whose label `a ≥ q.n` lies outside `Σ` is recorded by
  `foreign(inl v, inl v')`. Such an instance is a no-instance of `Problem.IsYes`, and
  `foreign` makes it a no-instance of `problem q`. All labels outside `Σ` are collapsed
  into this single relation, because the answer does not depend on which one occurs.
* **The bound `k`.** `k` is written in binary in the instance, so a unary `k` would break
  the size bound `card_le` (`k` can be exponential in `size I`). The encoder therefore
  first **caps** it: `cappedK I = min k |D|`. This does not change the answer, because a
  contingency set is a subset of `D` and has at most `|D|` facts (`resLe_min`). The capped
  number is then written **in unary** as the marked set. `marked` holds exactly on the
  padding elements `inr j` with `j < min k |D|`. There are always enough padding
  elements, since `|D| ≤ size I`.
* **Size.** `(encoding q).size = Problem.size` (`encoding_size`, by `rfl`). The cardinality
  of the universe is `|adom I| + size I`:
  * `card_le`: `|adom I| ≤ 2|D| ≤ 2 · size I`, since each fact contributes at least 1
    (in fact at least 3) to the size. So the cardinality is at most `3 (size I + 1)`.
  * `le_card`: `size I ≤ card`, because of the padding.

  The padding is needed. Domain elements and labels are written in binary in the
  instance, so a database with a few facts on huge numbers has a large size but a tiny
  active domain. Without padding, the universe could not bound the size polynomially.
  The padding is linear in the size, so it does not inflate the instance either.
* **Computability.** `relBool` is a plain `def`. It reads the three helper functions
  `edgeB`, `foreignB` and `markedB`, which are `decide`s of `Finset` membership, of a
  bounded existential over `D`, and of a comparison.

`faithful` follows from `faithful_aux`, which identifies both sides with a contingency
statement on the database `D₀` over the active domain:
* the concrete database is the image of `D₀` under the injective map
  `(v, a, v') ↦ (v, a, v')` into `ℕ × ℕ × ℕ`, provided every label is `< n`;
* the encoded database is the image of `D₀` under the injective map `inl`.

`ResLe` is invariant under injective images (`resLe_tmap`), and the language of the
concrete side is `List.map Fin.val '' q.L`, as in `Problem.IsYes`.

## Well-formedness

`wfSentence q = ⊤`, so `wellFormed q` holds for every structure. No well-formedness
condition is needed, because every finite structure of `L q` decodes to an instance
with the same answer (see below). Junk features of a general structure do not affect
the decoded answer:
* marked elements that are also endpoints of facts;
* more marked elements than facts;
* isolated elements;
* `foreign` tuples.

A non-trivial condition would only remove structures that the decoder already handles.
`wellFormed q ⊓ problem q` therefore has the same yes-instances as `problem q`.
The library has a precedent for the trivial condition: `bwDecoding` in
`Encoding/BinarySubsetSum.lean`, whose `W` is `⊤`.

## The decoding `Spec.decoding q`

The decoder reads a presented structure `S` on `Fin S.card` as follows:
* the facts `(x, a, y)` with `edge a x y`, as `(x.val, a.val, y.val)` (`decEdges`);
* a fact `(x.val, q.n, y.val)` for every `foreign x y` (`decForeign`). Its label `q.n` lies
  outside `Σ`, so the decoded instance is a no-instance exactly when the structure has a
  `foreign` pair;
* `k` = the number of marked elements (`decK`). It is not capped, since the concrete
  instance accepts any `k`.

The decoder always returns `some _`, so `total` is immediate. `sound` uses the same
injective-image transport as `faithful`. The decoder is computable: it consists of
`Finset.filter`, `Finset.image` and `Finset.card` over `Fin`-indexed types.

## Statement

`MainStatement : Prop := ∀ q, NP.Hard (Spec.wellFormed q ⊓ Spec.problem q)`. It is stated
for every value of the fixed part: every reduced language over a finite alphabet that has
a gadget. It is neither proved nor assumed.
