# Notes on `Spec.lean` (Lemma 7.2)

`Spec.lean` restates the decision problem of `Problem.lean` on finite relational structures
with the DescriptiveComplexity library. It also states Lemma 7.2 as `MainStatement`:

    def MainStatement : Prop :=
      ∀ q, DescriptiveComplexity.NL.Hard (Spec.wellFormed q ⊓ Spec.problem q)

`MainStatement` is neither proved nor assumed. Everything else is proved, using only the
axioms `propext`, `Classical.choice` and `Quot.sound` (`scripts/check.sh` prints
`CHECK PASSED`).

## The fixed part

`q : Problem.Param` is the aggregate operator `F` together with its descending chain. Only
`problem q` depends on `q`, through `q.F`. The vocabulary `L q`, the encoding `encoding q`, the
sentence `wfSentence q` and the decoder in `decoding q` are the same for every `q`.

## Vocabulary (`Language.glbCqa`, `Spec.L q`)

| Symbol | Arity | Meaning in an encoded instance |
|---|---|---|
| `rfact t a b` | 3 | `t` is an `R`-tuple of the instance, with first constant `a` and second constant `b` |
| `s1 b a` | 2 | the fact `S₁(b, a)` |
| `s2 b a` | 2 | the fact `S₂(b, a)` |
| `rtup t` | 1 | `t` is an `R`-tuple element |
| `tgt t` | 1 | `t` is an entry of the target list |
| `posn p` | 1 | `p` is a bit position |
| `le p p'` | 2 | order of the bit positions |
| `num t p` | 2 | bit `p` of the numerator of the number carried by `t` (an `R`-tuple or a target entry) is 1 |
| `den t p` | 2 | the same for the denominator |

## The encoding (`Spec.enc` = `Spec.encoding q`, encoder `Spec.Enc.relBool`)

For an instance `I`, the universe `Enc.Univ I` is the disjoint sum of four parts:

1. **Constants.** `Enc.consts I` is the finite set of natural numbers that occur in a
   non-numerical position: the first two components of an `R`-tuple, or either component of
   an `S₁`- or `S₂`-pair. There is one element per such number. Constants are compared only
   for equality (Problem.NOTES.md, item 6), so a constant is an element and not a number. Its
   numerical code is not written in the structure.
2. **`R`-tuples.** There is one element per tuple `(a, b, n, d) ∈ I.R`. The tuple is linked to
   its constants by `rfact`, and `n`, `d` are written in binary by `num`, `den`. The
   numerical column is the reason `R` is not a ternary relation on constants: its third
   argument is a number, not a constant. Two tuples that encode the same rational number
   (`(a, b, 1, 2)` and `(a, b, 2, 4)`) are two elements but give the same fact. This matches
   `Problem.Instance.db`, which takes the image of `I.R` as a set of facts.
3. **Target entries.** There is one element per entry of the list `I.target`, numerator and
   denominator in binary. Equal entries are distinct elements, so the target **multiset**
   keeps its multiplicities, as `Problem.Instance.targetMultiset` does.
4. **Bit positions.** There are `Problem.size I + 1` positions, `Fin (Problem.size I + 1)`,
   ordered by `le` by index. The position of index `p` carries the place value `2 ^ p`, and
   `num t p` holds iff `Nat.testBit n p`. Every number `n` of the instance has
   `bits n ≤ Problem.size I`, so `n < 2 ^ (Problem.size I + 1)` and the block holds all its
   digits (`Enc.lt_of_bits_le`, `Enc.bits_R`, `Enc.bits_target`).

The encoder `Enc.relBool` is a plain computable `def`. It reads the kind of each element off
the summand it comes from, and decides membership in the finite sets of `I` and the bits
with `Nat.testBit`.

### Size bounds

`(encoding q).size = Problem.size` holds by `rfl` (`encoding_size`). The cardinality of the
universe is `|consts| + |I.R| + |I.target| + size I + 1`.

* `card_le`. We have `|consts| ≤ 2|R| + 2|S₁| + 2|S₂|`. Every fact and every target entry
  contributes at least 1 to the size. So `|consts| + |R| + |target| ≤ 3·size`
  (`Enc.card_univ_le`), and the cardinality is at most `4·(size + 1)`.
* `le_card`. The position block alone has `size + 1` elements.

### Numbers: binary, neither unary nor capped

The task prefers a unary encoding (a number as the size of a marked set) wherever the size
bounds allow it, and allows capping a number at a polynomial bound when this does not change
the answer. Neither is possible for the numerators and denominators here:

* **Unary is excluded by `card_le`.** A numerator `n` costs `bits n ≈ log₂ n` in
  `Problem.size`. A one-fact instance with numerator `2^k` has size `O(k)`, but a unary
  encoding needs `2^k` elements. No polynomial bound covers that.
* **Capping changes the answer.** The answer is `F_AGG` evaluated on multisets of exact
  rational values, for an arbitrary operator `F` with a descending chain. For example,
  `F(X) = 1 / (1 + ΣX)` has the descending chain `s = 0, t = 1`. Take a database with one
  embedding of value `v` and the target `X = {{v'}}`, where `v ≠ v'` are both above some
  bound `B`. This is a no-instance. Once `v` and `v'` are capped at `B` it becomes a
  yes-instance. The numbers of an instance can be as large as `2^size`, so any polynomial
  cap merges distinct values in this way.

So numerators and denominators are written in binary. Constants are elements. Multiplicities
(of target entries) are unary in effect, one element per entry, which the size allows since
every entry costs at least 3 in `Problem.size`.

## The problem on structures (`Spec.problem q`, `Spec.Holds`)

The problem is defined on **every** structure, not only on encodings:

* `numV t` and `denV t` are the numbers that `num` and `den` write at `t`. They are read with
  the library's `binNum le posn`, i.e. `∑ 2 ^ rank(p)` over the positions `p` with
  `num t p`, where `rank(p)` is the number of positions strictly below `p`. The value is
  `valQ t = numV t / denV t` in `ℚ≥0`, with `x / 0 = 0` as in `Problem.Instance.db`.
* `sdb A` is the database instance of a finite structure `A`. **Every element** is a
  potential constant. The `R`-facts are the `(a, b, valQ t)` for `rfact t a b`, and the
  `S₁`/`S₂`-facts are the `s1`/`s2` pairs.
* `stgt A` is the multiset of the `valQ t` over the elements `t` marked `tgt`, one
  occurrence per element.
* `DenOK A`: every `t` occurring as the first argument of `rfact`, and every target element,
  has a non-zero denominator. This is the counterpart of `Problem.Instance.WellFormed`.
* `Holds A q`: `A` is finite (`∃ _ : Fintype A`), `DenOK A`, and `GLB-CQA(g())` returns
  `q.F (stgt A)` on `sdb A`.

The `GLB-CQA` semantics is restated generically, for a database instance `GDB α` whose
constants have an arbitrary type `α` (`GDB.Sub`, `GDB.Consistent`, `GDB.IsRepair`,
`GDB.embeddings`, `GDB.values`, `GDB.GlbCqaEq`). These are copies of the definitions of
`Problem.lean`. For `α = ℕ` they agree with them (`GDB.glbCqaEq_ofDB`). They are invariant
under renaming the constants along any injection (`GDB.glbCqaEq_map`).

Isomorphism invariance of `problem q` follows from that invariance. An isomorphism renames
the constants, and it preserves the decoded numbers (`binNum_equiv`) and the target
multiset.

### Zero denominators

A zero denominator makes an instance a no-instance in `Problem.IsYes`, through
`Instance.WellFormed`. This condition is in the **problem** (`DenOK`), not in the
well-formedness sentence. An instance with a zero denominator is still an instance, and its
encoding is well formed. Since `wellFormed q ⊓ problem q` is a conjunction, putting the
condition on either side gives the same problem.

## Well-formedness (`Spec.wfSentence q`, `Spec.wellFormed q`)

`wfSentence q` is a conjunction of thirteen first-order sentences (`wfSorts`,
`wfRfactTyped`, …, `wfLeTotal`). `realize_wfSentence` proves it equivalent to the `Prop`
structure `Spec.WF`. A *constant* is an element marked neither `rtup`, nor `tgt`, nor
`posn`. The sentence says:

* the kinds `rtup`, `tgt`, `posn` are pairwise disjoint;
* `rfact t a b` implies that `t` is an `R`-tuple and `a`, `b` are constants;
* every `R`-tuple has some `rfact` pair, and at most one;
* `s1` and `s2` relate constants only;
* `num` and `den` relate an `R`-tuple or a target entry to a position;
* `le` relates positions only, and is a linear order on them (reflexive on positions,
  transitive, antisymmetric, total on positions).

Every encoded instance satisfies it (`Enc.wf_enc`). Some properties of encodings are
deliberately **not** required, because they do not affect the meaning: that every constant
occurs in a fact, the number of positions, and how high the one bits of a number sit.
Structures that differ from an encoding only in these respects still decode to an instance
with the same answer (see the decoder).

## Faithfulness (`Spec.faithful`)

`Enc.holds_enc` shows that `Holds (enc.Univ I) q ↔ Problem.IsYes q I`. The proof sends the
encoded universe into `ℕ` by an injection `Enc.jemb` that maps each constant element to its
number. Through this injection the structure's database instance becomes exactly
`Problem.Instance.db I` (`Enc.sdb_map`). The decoded numbers are the instance's numbers
(`Enc.numV_tupPt` etc., via the library's `BinEnum`). The target multiset is
`targetMultiset I` (`Enc.stgt_enc`). Together with `Enc.wf_enc`, this gives
`IsYes q I ↔ (wellFormed q ⊓ problem q) (encoding q).Univ I`.

## Decoding (`Spec.decoding q`, decoder `Spec.Dec.decode`)

`Dec.decode` is a plain computable `def` from `FinPresentation`s to `Problem.Instance`:

* each element is a constant, named by its index in `Fin card`;
* each `rfact t a b` gives the tuple `(a, b, n, d)`, where `n` and `d` are computed from the
  `num`/`den` bits of `t` by `Dec.numB`, a `Finset` sum of `2 ^ rank` with ranks counted from
  `le` (`Dec.rankB`);
* `s1` and `s2` give the `S₁`- and `S₂`-pairs;
* the target list has one entry `(n, d)` per element marked `tgt`, in index order.

The decoder returns `some` on **every** presentation. Soundness (`Dec.decode_sound`)
holds for all of them, well-formed or not, because the decoder computes exactly what
`Holds` reads (`Dec.sdb_map`, `Dec.stgt_dec`, `Dec.denOK_dec`). `total` is therefore
trivial, and the well-formedness sentence is not needed for decoding. It only restricts the
hardness claim to structures shaped like encodings.

## Checks beyond `scripts/check.sh`

The encoder and the decoder were also run (`#eval`, in a scratch file outside the project) on
small instances. For example, `R = {(1,2,3,4), (1,5,1,2)}`, `S₁ = {(2,1)}`,
`S₂ = {(2,1), (5,1)}`, target `[(3,4), (0,1), (3,4)]` was encoded, presented on `Fin n` and
decoded back. The result was the same instance up to a renaming of the constants, with the
numbers in binary intact (including an 11-digit numerator in another example) and the target
multiplicities preserved.
