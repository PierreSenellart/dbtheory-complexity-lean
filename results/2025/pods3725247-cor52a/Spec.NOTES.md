# Notes on `Spec.lean`

Result stated: Corollary 5.2, first item, of Kolaitis, Pardal, Virtema, Wijsen, *Rewriting
Consistent Answers on Annotated Data* (PODS 2025). For every value `q : Problem.Param` of the
fixed part (a self-join-free query with its key constraints and a cyclic attack graph, a
constant `ε ≥ 1`, and a solver of APPROX(q, Σ, ε); see `Problem.NOTES.md`), the problem is
L-hard under first-order reductions:

```lean
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.LOGSPACE.Hard (Spec.wellFormed q ⊓ Spec.problem q)
```

`LOGSPACE.Hard` is the library's notion: every FO(DTC)-definable problem reduces to the given
problem by a first-order reduction of the library (`hard_LOGSPACE_iff` in
`DescriptiveComplexity/DetLogSpace.lean`). `MainStatement` is stated, not proved. Everything
else in `Spec.lean` is proved, with no `sorry` and no axiom beyond `propext`,
`Classical.choice`, and `Quot.sound`. `scripts/check.sh` prints `CHECK PASSED`.

## Declarations

| Declaration | What it is |
| --- | --- |
| `Spec.Rel q`, `Spec.L q` | the relation symbols and the relational vocabulary (no function symbols); instance `(L q).IsRelational` |
| `Spec.encoding q` | the encoding of `Problem.Instance` (a list of annotated facts) |
| `Spec.encoding_size q` | `(encoding q).size = Problem.size` (by `rfl`) |
| `Spec.wfConjuncts q`, `Spec.wfSentence q` | the well-formedness sentence, a conjunction of 14 first-order sentences |
| `Spec.WF q A`, `Spec.realize_wfSentence` | the same condition written as a Lean predicate on a structure, and the proof that the sentence means exactly that |
| `Spec.wellFormed q` | `DecisionProblem.ofSentence (wfSentence q)` |
| `Spec.problem q` | the problem on finite structures |
| `Spec.faithful q` | `(encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q)` |
| `Spec.dec q`, `Spec.decoding q` | the computable decoder and the bundled `Decoding` |

## The vocabulary `L q`

The vocabulary depends only on the query `q.q` (its number of atoms and their arities). It
does not depend on `ε` or on the solver.

* `le` (binary): a linear order of the universe.
* `fact` (unary): the element is a fact. Every other element is a bit position.
* `atom j` (unary), one symbol for each position `j` of an atom in `q.q`: the fact uses the
  relation symbol of that atom.
* `arg j t` (binary), one symbol for each atom `j` and each attribute `t < arity` of that
  atom: `arg j t x y` says that the fact `x` uses the relation symbol of atom `j`, and that
  the data value of its attribute `t` has bit `1` at bit position `y`.
* `ann` (binary): `ann x y` says that the annotation of the fact `x` has bit `1` at bit
  position `y`.

Atoms are named by their position in the list `q.q`. The query is self-join-free, so
positions and relation symbols of `q` correspond one to one (`Spec.rel_inj`). A fact therefore
carries exactly one `atom` symbol, and the arity of the atom tells which `arg j t` symbols
can apply to it.

## The encoding

### Shaped instances

Call an instance *shaped by `q`* (`Spec.Shaped`) when every fact uses a relation symbol of
`q` with the arity that symbol has in `q`. This is the first condition of
`Problem.Instance.WellFormed`. A shaped instance with `k` facts is encoded on
`Fin (k + W)`:

* the elements `0, …, k − 1` are the facts, in the order of the list;
* the elements `k, …, k + W − 1` are the bit positions `0, …, W − 1`, where position `b` has
  place value `2^b`;
* `le` is the order of `Fin (k + W)`: the facts in list order, then the bit positions in
  increasing place value;
* `fact x` iff `x < k`;
* `atom j x` iff the fact `x` has the relation symbol of atom `j`;
* `arg j t x (k + b)` iff the fact `x` has the relation symbol of atom `j` and bit `b` of its
  `t`-th data value is `1` (`Nat.testBit`);
* `ann x (k + b)` iff bit `b` of the annotation of fact `x` is `1`.

The number of bit positions is `W = Spec.width D`. It is the largest binary length
(`Nat.size`) of any annotation or data value of the instance, and at least `1`. So `W` is
determined by the instance, and when `W > 1` some number has bit `1` at the top position.
`Spec.shapedRel` computes the relations on tuples of natural numbers, and the encoder's
`relBool` applies it to the values of the elements.

### Instances that are not shaped

If some fact uses a relation symbol outside `q`, or has the wrong number of data values, the
vocabulary cannot represent it. Such an instance is a no-instance, because `Problem.IsYes`
requires `Problem.Instance.WellFormed`. It is encoded on `Fin (Problem.size D + 1)` with every
relation empty. This structure never satisfies the well-formedness sentence: its universe is
nonempty and `le` is not reflexive.

### Why every number is written in binary, and why nothing is capped

`Problem.size` counts every number by the length of its binary representation (see
`Problem.NOTES.md`). The size bounds of `Encoding` (`card_le`) therefore rule out a unary
encoding of annotations and data values, because both are unbounded. Capping, which the task
allows when it does not change the answer, does not apply here. The solver is an arbitrary
function of the exact list of facts. Replacing a data value or an annotation by a smaller
number gives a different instance, on which the solver may return a different value.

So the encoding writes every annotation and data value in binary. The relation symbol is the
only part of a well-formed fact that ranges over a set of bounded size (the relation symbols of
`q`), and it is encoded by the unary predicate `atom j`. The arity is not written: it is
determined by the atom. The order of the facts in the list is kept, because the solver may
depend on it. Facts listed with annotation `0` are kept as facts with no `ann` bit.

### Size bounds

* `card_le`: the universe has at most `2 · (size + 1)` elements. There are at most `size`
  facts, and `W ≤ size + 1`.
* `le_card`: for a shaped instance, `size ≤ C_q · (|universe| + 1)^2` with
  `C_q = Spec.sizeConst q = 2 + Σ binLen(rel) + Σ arity`, the sums ranging over the atoms of
  `q`. Each fact contributes at most `1 + binLen(rel) + (arity + 1) · W`. For an instance that
  is not shaped, `size < |universe|`.

## The problem `problem q`

The concrete yes-instances are the well-formed lists on which the fixed solver returns `0`.
The solver is an arbitrary function of the list, and no property of a structure computes it.
So the problem on structures is defined as the isomorphism closure of the encodings of the
yes-instances:

```lean
Holds A := ∃ D, Problem.IsYes q D ∧ Nonempty (A ≃[L q] (encoding q).Univ D)
```

It is isomorphism-invariant by construction. Faithfulness holds because the encoding is
injective up to isomorphism (`Spec.enc_inj`): if the encoding of `D` is isomorphic to the
encoding of a shaped instance `D'`, then `D = D'`. Isomorphisms preserve `le`, which is the
order of `Fin` on both sides, so the isomorphism is the identity. The tables of relations are
then equal, and reading the table of an encoding gives back the instance
(`Spec.readRaw_shapedRel`).

## The well-formedness sentence

`wfSentence q` is the conjunction of the following sentences. `Spec.WF` lists the same
conditions as Lean predicates on a structure.

1. `le` is reflexive, transitive, antisymmetric, and total: a linear order.
2. The facts form an initial segment of `le`.
3. `atom j x` implies `fact x`. Every fact has some `atom j`, and no element has two different
   ones.
4. `arg j t x y` implies `atom j x` and that `y` is not a fact. `ann x y` implies that `x` is a
   fact and `y` is not.
5. There is at least one bit position. If there is more than one, the last bit position in the
   order is used by some `ann` or `arg` bit. This makes the number of bit positions equal to
   `width`.
6. Some `ann` bit is set: some annotation is non-zero (third condition of
   `Instance.WellFormed`).
7. No two distinct facts have the same `atom` symbols and the same `arg` bits: no pair
   (relation symbol, tuple) is listed twice (second condition of `Instance.WellFormed`).

Conditions 1–5 describe the shape of an encoding (they are the only ones the decoder needs).
Conditions 6–7 add the other two conditions of `Problem.Instance.WellFormed`. What is
proved:

* `Spec.enc_wf`: the encoding of every well-formed instance satisfies the sentence;
* `Spec.dec_total` and `Spec.dec_equiv`: every nonempty finite structure that satisfies the
  sentence decodes, and is isomorphic to the encoding of the decoded instance.

The `noDup` and `someAnn` conjuncts are not needed for the decoder to be total. They are
included so that `wellFormed q` expresses the well-formedness of the concrete instances,
not just the shape of the structure.

## The decoder

`Spec.dec q S` works on a presented structure `S` (`FinPresentation`):

1. It checks that `le` is a linear order (`IsLinB`, decided by enumeration).
2. It renumbers the elements by their rank for `le` (`rankB`, `unrankB`, `sortPres`). The
   renumbered presentation is isomorphic to `S` (`sortPres_equiv`), and its order is the
   order of `Fin` (`sortPres_le`).
3. It reads an instance off the renumbered table (`readRaw`). The table is `rawOf`, which
   gives the relations of the presentation on tuples of natural numbers: a number `x` stands
   for the element `x % card` (the elements of `Fin card` stand for themselves, and the
   decoder only queries those), and the table is empty when there is no element. From it:
   * the number `k` of facts (the length of the list of elements `x < card` with `fact x`);
   * for each fact, the first atom `j` with `atom j`;
   * its data values and its annotation, from the bits on the remaining `card − k`
     positions (`ofBits`, least significant bit first).
4. It checks that the renumbered presentation is literally the encoding of that instance
   (`MatchesSym`: same number of elements and the same truth value of every relation on every
   tuple). If so, it returns the instance. Otherwise it returns `none`.

Soundness (`dec_sound`): a returned instance has an encoding isomorphic to `S`
(`dec_equiv`). Combined with injectivity, this gives `IsYes q D ↔ problem q S`. Totality
(`dec_total`): on a well-formed nonempty presentation, the order is linear, and the
renumbered presentation is exactly the encoding of what is read from it
(`matches_of_sorted`), so the check succeeds. The decoder and the encoder are plain
computable `def`s.

I also ran the encoder and decoder of the current version on a small instance with two atoms
and three facts, in a separate scratch file outside the project. Decoding the encoded
presentation gave back the instance, and so did its copy with the elements in reverse order.
An instance that is not shaped decoded to `none`.

## Changes from the previous statement

The previous statement was rejected by the lint of the decoder (`previous/REPORT.md`), with
two flags. The vocabulary, the problem on structures, the well-formedness sentence, the
encoder, and all the statements proved are unchanged. Only two auxiliary definitions of the
decoder changed:

* `Spec.rawOf` used to check, before looking up a tuple `xs : Fin m → ℕ`, that every
  component is below `card` (a quantifier over `Fin m`, with `m` the arity of the symbol, a
  variable that the linter does not recognize as a count when `rawOf` is passed as a table).
  It now reduces each component modulo `card` instead, with no quantifier, and returns `false`
  when `card = 0`. On the elements of `Fin card`, the only tuples the decoder reads, the two
  definitions agree (`Spec.rawOf_one`, `Spec.rawOf_two`).
* `Spec.numFacts` used `List.countP`, which is not among the functions that the linter knows.
  It is now the length of `List.filter` of the same test, and `Spec.numFacts_eq_countP`
  states that the two are equal; the proofs go through that lemma.

On the new statement, `scripts/CodingLint.lean` reports no flag, on the decoder or on the
encoder; the only recursion it reports, `Spec.ofBits`, is accepted. No `Coding.Budget`
recursion and no `Spec.Bound` certificate is needed.

## Other choices

* **Universe type.** The encoded universe is `Fin (card q D)` for every instance, so that
  `le` is the order of `Fin` and isomorphisms between encodings are rigid.
* **The empty instance and instances with all annotations `0`.** They are shaped, so they are
  encoded structurally (the empty list on `Fin 1`: one bit position, no fact). They fail
  conjunct 6, as `Instance.WellFormed` requires.
* **Bit order.** The lowest bit position carries the least significant bit. Data values and
  annotations share the same block of positions, so `W` is the largest length over all of
  them.
* **Imports.** `Spec.lean` imports `Problem`, `DescriptiveComplexity.Decoding` (encodings,
  decodings, `DecisionProblem.ofSentence`) and `DescriptiveComplexity.DetLogSpace` (the class
  `LOGSPACE`).
