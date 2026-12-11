# Notes on `Spec.lean`

`Spec.lean` states Theorem 4.1, item (2) of the paper (*k-Minimum Sufficient
Reason({0,1}, D_H) is NP-hard, for every fixed odd integer k ≥ 1*) with the
DescriptiveComplexity library:

```lean
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.NP.Hard (Spec.wellFormed q ⊓ Spec.problem q)
```

`MainStatement` is neither proved nor assumed. Everything else is proved without `sorry`,
and the only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## Vocabulary `Spec.L q`

`L q` is the same for every `q`: the fixed part `k` appears only in the semantics. All symbols
are relations.

| Symbol | Arity | Meaning |
|---|---|---|
| `coord` | 1 | the element is a component index `i ∈ {1,…,n}` |
| `pos` | 1 | the element is a vector of `S⁺` |
| `neg` | 1 | the element is a vector of `S⁻` |
| `query` | 1 | the element is the input vector `x` |
| `bit` | 2 | `bit v i`: component `i` of vector `v` is `1` |
| `budget` | 1 | the element is in the marked set whose size is the bound `ℓ` |
| `pad` | 1 | the element is a padding element, one per binary digit of `ℓ` |

## The encoding `Spec.encoding q`

**Universe.** For an instance `I = (n, S⁺, S⁻, x, ℓ)`, the universe is
`Fin n ⊕ (↥(S⁺ ∪ S⁻) ⊕ (Unit ⊕ Fin (Nat.size ℓ)))`:

* one element per component (`Fin n`), marked `coord`;
* one element per *distinct* vector of `S⁺ ∪ S⁻`, marked `pos` if the vector is in `S⁺` and
  `neg` if it is in `S⁻`. A vector in both sets is a single element with both marks. This
  matches `Problem.knnPos`, where such a point is one point of `S⁺ ∪ S⁻` and counts as a
  member of `S⁺`;
* one element for `x`, marked `query`. It is a separate element even when `x` equals a vector
  of `S⁺ ∪ S⁻`;
* `Nat.size ℓ` padding elements, marked `pad`.

**Bits.** `bit v i` holds when `v` is an example or the query element, `i` is a component, and
component `i` of the vector of `v` is `1`. No other pair is in `bit`.

**Numbers.**

* `n` is written in unary: it is the number of `coord` elements. This is allowed by the size
  bounds because `n ≤ size I`.
* `ℓ` cannot be written in unary directly, because `size I` counts only its binary length
  `Nat.size ℓ`, and `card_le` would fail. The encoder therefore **caps** it: it writes
  `min ℓ n` in unary, as the number of `budget` elements. These are the components `j` with
  `j < ℓ`, and there are `min ℓ n` of them. The bound `n` is at most the size of the instance.
  Capping does not change the answer, because a sufficient reason `X` is a set of components,
  so `|X| ≤ n` always holds. Also, given `n > 0`, `ℓ > 0` holds exactly when `min ℓ n > 0`.
  This is the lemma `Spec.gYes_cap`.
* With `ℓ` capped, an instance whose size is mostly the binary length of a large `ℓ` would
  have a universe much smaller than its size, and `le_card` would fail. So the universe
  contains `Nat.size ℓ` padding elements, one per binary digit of `ℓ`. They are marked `pad`
  and play no role in the semantics.

**Size.** `(encoding q).size = Problem.size` holds by `rfl` (`Spec.encoding_size`). The
universe has `n + |S⁺ ∪ S⁻| + 1 + Nat.size ℓ` elements. The bounds proved are:

* `card_le`: `card ≤ 3·(size + 1)`. When `n = 0`, `|S⁺|, |S⁻| ≤ 1`.
* `le_card`: `size ≤ 4·(card + 1)²`. Here `Nat.size n ≤ n` and
  `|S⁺| + |S⁻| ≤ 2·|S⁺ ∪ S⁻|`.

**Computability.** The encoder `Spec.encRel` is a plain `def` that returns `Bool`. The universe
has computable `DecidableEq` and `Fintype` instances. The `#guard`s at the end of `Spec.lean`
run the encoder on a small instance.

## The problem on structures `Spec.problem q`

The semantics is defined once, over arbitrary types `C` of components and `E` of examples
(`Spec.GKnn`, `Spec.GYes`). `Spec.GKnn` is the optimistic `k`-NN classifier, with the Hamming
distance over `C`. `Spec.GYes` is the question together with the input requirements
`0 < n`, `k ≤ |S⁺ ∪ S⁻|` and `0 < ℓ`, as in `Problem.IsYes`. `Spec.isYes_iff` proves that
`Problem.IsYes q I` is `GYes` with `C = Fin n` and `E = S⁺ ∪ S⁻`.

On a structure `A`, `Spec.Holds q A` says that `A` is finite and that, for some element `x₀`
marked `query`, `GYes k` holds with:

* `C` = the elements marked `coord`;
* `E` = the elements marked `pos` or `neg`, positive when marked `pos`;
* the vector of an element `v` = `i ↦ bit v i` on `C`;
* `x` = the vector of `x₀`;
* `ℓ` = the number of elements marked `budget`.

The vectors `y` of the sufficient-reason condition range over all functions `C → Bool`, and
`X` over the finite sets of elements of `C`. Isomorphism invariance is `Spec.holds_of_equiv`.

## Well-formedness `Spec.wfSentence q`

The sentence is first-order and is the conjunction of five conditions:

1. every element has exactly one of four sorts: component (`coord`), example (`pos` or `neg`),
   input vector (`query`), padding (`pad`);
2. exactly one element is marked `query`;
3. `bit` relates only an example or the query element to a component;
4. every `budget` element is a component;
5. distinct examples have distinct vectors: if two examples agree on `bit` at every component,
   they are equal.

`Spec.wellFormed_iff` proves that the sentence means the Lean predicate `Spec.WF`, and
`Spec.wf_univ` proves that every encoded instance is well-formed.

Two properties of encoded structures are not part of `W`. Neither is first-order expressible
without an order:

* the number of `pad` elements is the binary length of some `ℓ` compatible with the number
  of `budget` elements;
* the `budget` elements are an initial segment of the components (there is no order on the
  components).

Neither affects the semantics. A well-formed structure with any number of `pad` elements and
any set of `budget` components decodes to an instance with the same answer (see below).

## The decoding `Spec.decoding q`

`Spec.dec` is a plain `def` taking a presented structure on `Fin card`. It:

1. lists the `query` elements and returns `none` unless there is exactly one, `x₀`;
2. returns `none` unless distinct examples have distinct `bit` rows over the components
   (`Spec.extensional`, decided by brute force over `Fin card`);
3. otherwise returns the instance with:
   * `n` = the number of `coord` elements, ordered by the order of `Fin card`;
   * `S⁺` (resp. `S⁻`) = the vectors of the elements marked `pos` (resp. `neg`);
   * `x` = the vector of `x₀`;
   * `ℓ` = the number of `budget` elements.

`pad` elements are ignored. The decoded `ℓ` is the encoded, capped value, not the original
`ℓ`; it gives the same answer. `Spec.dec_sound` needs only the two checks made by the decoder,
not `W`. `Spec.dec_total` proves that conditions 2 and 5 of `W` make both checks succeed.
A `#guard` decodes a hand-written presentation of the worked instance.

## Faithfulness

`Spec.faithful` proves that for every instance `I`, `Problem.IsYes q I` holds exactly when
`(wellFormed q ⊓ problem q)` holds on the encoding of `I`. This combines `Spec.holds_univ`
(the problem computes `Problem.IsYes` on encoded instances) with `Spec.wf_univ`.

## Other choices

* **Fixed part.** `k` enters only through `q.val` in `Spec.Holds`. The vocabulary, the
  encoding, the well-formedness sentence and the decoder do not depend on it.
* **Junk structures.** On structures that are not well-formed, `Spec.Holds` is still defined
  and isomorphism-invariant. Several `query` elements are read existentially, extra `bit`
  pairs are ignored, and `budget` elements are counted whatever their sort. Only
  `wellFormed q ⊓ problem q` is used in `MainStatement` and `faithful`.
* **Degenerate instances.** Instances with `n = 0`, `ℓ = 0` or `|S⁺ ∪ S⁻| < k` are encoded
  like any other. They are no-instances on both sides.
