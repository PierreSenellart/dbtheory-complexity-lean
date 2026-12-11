# Notes on `Spec.lean` (Theorem 6.1, `CQEval[Σ, V, Q]` on finite structures)

`Spec.lean` states Theorem 6.1 of the paper with the `DescriptiveComplexity` library. The
concrete problems are those of `Problem.lean`. This file describes the vocabulary, the problem
on structures, the well-formedness sentence, the encoding and the decoding, with every choice
made in them.

Below, `q` is the fixed part (schema `Σ`, volume assignment `V`, query `Q`). `m` is the length
of the head of `Q`, and `r = m + 1` (`Spec.arity q`).

## Vocabulary `L q`

`L q = lang r w`, where `w = IsWeighted q` is `true` exactly for `V^w_elem` and `V^w_pos`.
The vocabulary depends on `q` only through `r` and `w`. Its relation symbols (`Spec.Rel`) are:

| symbol | arity | meaning |
|---|---|---|
| `le` | 2 | linear order of the universe |
| `pos` | 1 | bit positions |
| `tup` | 1 | tuple objects (one per tuple of `D`) |
| `ent` | 1 | entry objects (one per entry of a tuple of `D`) |
| `entOf` | 2 | `entOf e t`: entry `e` belongs to tuple `t` |
| `bit` | 2 | `bit x p`: the number carried by `x` has a `1` at position `p` |
| `kSet` | `r` | marked `r`-tuples; `k` is their number |
| `thSet` (only if `w = false`) | `r` | marked `r`-tuples; the threshold is their number |
| `thPos`, `thNeg`, `thDen` (only if `w = true`) | 1 | bits of `P`, `M`, `D`, where the threshold is `(P - M) / D` |

The symbols that exist only in one kind of case are constructors that carry a proof of
`w = false` or `w = true`. So the vocabulary of a counting case has no binary-threshold
symbols, and the vocabulary of a weighted case has no `thSet`.

## Numbers

* **Relation names and data values are written in binary.** The number carried by a tuple
  object is its relation name. The number carried by an entry object is its data value. The
  bits are the `bit` edges into the bit positions. The place value of a position is `2 ^ i`,
  where `i` is the number of positions below it in `le`. These numbers are read with the
  library's `binNum`/`bitRank`.

  A unary encoding is impossible here. The size of a value `a` is its bit length, so a single
  tuple holding the value `2 ^ n` has size about `n`, and the no-compression bound `le_card`
  rules out writing it in unary. Capping would also change the answer: relation names must
  stay exact (membership in `Σ`, arities, and the atoms of `Q` refer to them), data values
  must stay distinct, and in the weighted cases the weight function reads the exact value.
* **`k` is in unary, after a cap.** `k` is the number of marked `r`-tuples (`kSet`). The
  encoder caps it at `N ^ r`, where `N` is the size of the universe (`nUniv`): it marks the
  `r`-tuples whose number in base `N` (`tupleCode`) is below `k`, so it marks
  `min (N ^ r) k` of them. The cap does not change the answer, for two reasons:
  - every answer is a list of length `m` of data values of `D`, so every `S ⊆ ⟦Q⟧(D)` has
    `|S| ≤ |values D| ^ m`;
  - `|values D|` is at most the number of entry objects, which is less than `N`.

  So `|S| < N ^ r`, and `k` and `min (N ^ r) k` give the same answer. The marked set holds
  `r`-tuples, not elements, because `|⟦Q⟧(D)|` can exceed `N` (for instance
  `Q(x, y) ← R(x), S(y)`). The arity is `m + 1` rather than `m` so that the bound is strict
  also when `m = 0`. The bound `N ^ r` is polynomial in the size of the instance: `r` is
  fixed, and `N ≤ 2 · (size + 1)`.
* **The threshold, counting cases (`V_elem`, `V_pos`, `V_{Q,D}`), is in unary, after a
  cap.** Here `δ_V(S)` is a natural number. The encoder writes `thCount th = ⌈th⌉.toNat`,
  that is, `th` rounded up with negative values sent to `0`, capped at `N ^ r`: it marks
  the `r`-tuples whose number is below `thCount th`. The rounding preserves the answer
  because, for a natural number `δ`, `th ≤ δ ↔ ⌈th⌉.toNat ≤ δ`. The cap preserves it
  because `δ_V(S) < N ^ r`. That bound comes from three estimates:
  - `δ_elem ≤ |values D|`;
  - `δ_pos ≤ |values D| · m` (the pairs lie in `values D × {1, …, m}`);
  - `δ_{Q,D} ≤ |D|`;

  and `(|values D| + |D|) · (m + 1) < N ^ (m + 1)`, because `|values D| + |D| < N` and
  `N ≥ 2`.
  Rounding and clamping at `0` go beyond a plain cap. They are what makes a rational
  threshold expressible as the size of a marked set, and they do not change the answer.
* **The threshold, weighted cases (`V^w_elem`, `V^w_pos`), is in binary.** It is
  `(P - M) / D` with `P = th.num.toNat`, `M = (-th.num).toNat`, and `D = th.den`, each
  written by `thPos`, `thNeg`, `thDen` on the bit positions. Here `δ_V(S)` is a sum of
  arbitrary nonnegative reals. No rounding or cap of `th` preserves the answer, and a
  rational number is not the size of a set, so unary is not possible. The sign is carried
  by two natural numbers, `P` and `M`, so no sign symbol is needed.
* **Number of bit positions.** There are `size + 1` positions (`nPos`). The size bounds
  ensure that every number of the instance fits: each relation name, data value,
  `|th.num|` and `th.den` has bit length at most `size`. The positions also account for the
  bits of `k`, which is not written in binary. This gives `size ≤ N` (no compression)
  directly.

## The encoding (`Spec.encoding`)

* Universe: `Fin (size + 1) ⊕ Fin T ⊕ Σ j : Fin T, Fin (length of tuple j)`, that is, bit
  positions, tuple objects and entry objects. The `T` tuples of `D` are listed by
  `Finset.sort` in the order of `Encodable.encode` (`tuples`). A computable encoder needs
  some fixed listing of a `Finset`, and the choice of listing does not matter: a different
  one gives an isomorphic structure.
* Order: `le` is the order of the numbering `code`. Positions come first (position `p` has
  number `p`), then tuple objects, then entry objects, grouped by tuple and, within a tuple,
  in index order. The index of an entry in its tuple is therefore the number of entries of
  the same tuple below it, so the list order needs no symbol of its own.
* `size` is `Problem.size` (proved by `rfl`, `Spec.encoding_size`). The universe has
  `N = (size + 1) + |D| + Σ lengths ≤ 2 · (size + 1)` elements, because each tuple costs at
  least `1 + its length` in `Problem.tupleSize`. So both polynomial bounds are linear.
* The encoder `encRel` is a plain computable `def` (checked by `scripts/CheckSpec.lean`). It
  was also run on small instances, and decoding the presented encoding gives back the
  capped instance.

## The problem on structures (`Spec.problem`)

`problem q A` holds when `A` *reads as* an instance `x` (`Represents q A x`) and
`Problem.IsYes q x` holds. The yes-instances are therefore those of `Problem.lean`
literally: answers, balls and diversity are not redefined on structures. The reading is:

* `num x = binNum le pos (bit x ·)`, the number carried by `x`;
* a tuple object `t` reads as `τ` (`TupleReads`) when:
  - `τ.1 = num t`;
  - `τ.2` has as many entries as `t` has entry objects (objects `e` with `ent e` and
    `entOf e t`);
  - the entry object of index `j` carries `τ.2[j]`, where the index of an entry is the
    number of entries of `t` below it in `le`;
* the database of `x` is the set of tuples read by the tuple objects;
* `x.k` is the number of marked `r`-tuples of `kSet`;
* `x.th` is the number of marked `r`-tuples of `thSet` (counting cases), or `(P - M) / D`
  (weighted cases).

`Represents q A` determines `x` uniquely, because each field is given by an equation or by a
membership condition. Invariance under isomorphisms is proved by transporting the numbers,
ranks and counts along the isomorphism. The reading is defined on every structure.

Conventions on junk, which affect only structures that the encoding never produces:

* Two tuple objects that read as the same tuple give one tuple (set semantics).
* `bit` edges into elements that are not positions are ignored, and so are numbers with
  leading zeros.
* A tuple object whose entries have colliding ranks (possible only if `le` is not linear)
  reads as no tuple.
* A threshold with `D = 0` reads as `0` (Lean's division). The well-formedness sentence
  excludes this case.

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

The first-order sentence is a conjunction of the following conditions. `Spec.WF` states the
same conditions in Lean, and `Spec.realize_wfSentence` proves them equivalent.

1. `le` is a linear order: reflexive, transitive, antisymmetric, total.
2. Every element is exactly one of a bit position, a tuple object, an entry object.
3. `entOf` relates entry objects to tuple objects, and every entry object belongs to exactly
   one tuple object.
4. `bit` relates tuple and entry objects to bit positions only.
5. Weighted cases only: `thPos`, `thNeg`, `thDen` mark bit positions only, and some
   position is marked by `thDen`, so the denominator is not zero.

Every encoded structure satisfies these conditions (`wf_enc`). What the decoder needs is
condition 1: under a linear order, the ranks of the entries of a tuple are exactly
`0, …, (number of entries) - 1`, so every tuple object reads as exactly one tuple. The other
conditions bring the well-formed structures closer to the image of the encoding. Some
features of encoded structures are not required, because they are not first-order or not
needed:

* the tuple objects read as pairwise distinct tuples;
* the positions come first in the order;
* `kSet` and `thSet` are initial segments of the base-`N` numbering;
* `P` and `M` are not both nonzero, and `P/D` is in lowest terms.

## Faithfulness (`Spec.faithful`)

For every instance `i`, `IsYes q i ↔ wellFormed q (enc i) ∧ problem q (enc i)`. This holds
because:

* the encoded structure reads as `cap q i`, the instance with the same database and with
  `k` (and, in the counting cases, the threshold) capped as above (`represents_enc`);
* `IsYes q (cap q i) ↔ IsYes q i` (`isYes_cap`);
* the encoded structure is well-formed (`wf_enc`).

Instances that are not over `Σ`, or that have `k = 0`, are encoded like any other. They
read as instances that are not over `Σ` or that have `k = 0`, so they are no-instances on
both sides.

## Decoding (`Spec.decoding`)

The decoder `decode` is computable. On a presentation whose `le` is a linear order (checked
by `isLinB`), it returns the instance read from it (`readInstance`), computed with `Finset`
sums and counts. Otherwise it returns `none`.

* **Soundness.** The decoded instance is the one that the presented structure reads as, and
  the reading is unique, so the two sides of the problem agree.
* **Totality.** A well-formed structure has a linear order.

## Main statement

`MainStatement` is exactly the definition required:

```lean
def MainStatement : Prop :=
  ∀ c, ∃ q, Problem.caseOf q = c ∧
    DescriptiveComplexity.NP.Hard (Spec.wellFormed q ⊓ Spec.problem q)
```

It is neither proved nor assumed. The library's `NP.Hard` is cofinal hardness under
(relativized, ordered) first-order reductions. Everything else in `Spec.lean` is proved,
without `sorry`, using only the axioms `propext`, `Classical.choice` and `Quot.sound`.
