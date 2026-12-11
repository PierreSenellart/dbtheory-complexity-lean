# Notes on `Spec.lean`

`Spec.lean` states Theorem 5.15(1) of the paper (Theorem 5.16 in the full version):
edit-dist-bounded-fitting-existence, with the distance bound written in unary, is
Σᵖ₂-complete. The concrete problem is `Problem.IsYes` on `Problem.Instance`
(`Problem.lean`, `Problem.NOTES.md`). The statement is

```lean
def MainStatement : Prop := DescriptiveComplexity.ComplexityClass.Complete (DescriptiveComplexity.SigmaP 2) (Spec.wellFormed ⊓ Spec.problem)
```

It is stated and not proved. Everything else (`encoding_size`, `faithful`, `decoding`)
is proved without `sorry` and uses only the standard axioms.

## Vocabulary

`Spec.L` is `Language.editDistFitting`, declared with the library's `fo_language`. Its
relations are:

| symbol | arity | meaning |
|---|---|---|
| `num n` | 1 | `n` is an *index element* |
| `lt n m` | 2 | strict linear order on the index elements |
| `bnd n` | 1 | `n` is one of the `d` elements counting the distance bound |
| `ex e` | 1 | `e` is an example |
| `query e` | 1 | `e` is the query example (the canonical example `(I_q, x̄)` of `q`) |
| `pos e` | 1 | `e` is a positive example |
| `factOf a e` | 2 | `a` is a fact of the example `e` |
| `sym a n` | 2 | the relation symbol of the fact `a` is the rank of `n` |
| `arg a n w` | 3 | the argument of the fact `a` at position `rank n` is `w` |
| `tup e n w` | 3 | the tuple of the example `e` has `w` at position `rank n` |
| `bad a` | 1 | the structure encodes an ill-formed input |

The *rank* of an element `n` (`Spec.rk`) is the number of elements below it in `lt`. It
is defined as a `Nat.card`, so it is invariant under isomorphism.

## The encoding (`Spec.encoding`)

The universe of the encoding of an instance `x` is a finite set of names (`Spec.Item`),
`Spec.items x`:

* **Index elements** `num i`, for every `i < Problem.size x`. They are ordered by `lt`
  (`num i < num j` iff `i < j`), so the rank of `num i` is `i`.
* **Examples** `ex k`, for every index `k` of the list `Spec.exs x`. This list holds the
  canonical example of the query first (facts = atoms of `q`, tuple = answer variables of
  `q`), then the positive examples, then the negative examples. `ex 0` is marked `query`.
  `ex k` is marked `pos` for `1 ≤ k ≤ x.pos.length`. The remaining examples are negative.
* **Values** `val k v`, one for every value `v` of the `k`-th example: its active domain
  and the entries of its tuple. For the query example these are the variables of `q`.
* **Facts** `fact k f`, one for every distinct fact `f` of the `k`-th example (for the query
  example, the atoms of `q`). `factOf (fact k f) (ex k)`. `sym (fact k f) (num f.1)`.
  `arg (fact k f) (num i) (val k v)` iff `f.2[i]? = some v`.
* **Tuples**: `tup (ex k) (num i) (val k v)` iff the tuple of the `k`-th example has `v`
  at position `i`. For `k = 0` this is the answer tuple `x̄` of `q`.
* **Distance bound**: `bnd (num i)` iff `i < d`.
* **Ill-formed inputs**: `bad` holds of every element iff `x` is not
  `Problem.Instance.WellFormed`, and of none otherwise.

The relations are the `Bool`-valued function `Spec.relB x` on names. The encoder is a plain
computable `def`; well-formedness of `x` is decided with a `Decidable` instance obtained by
unfolding `Problem.Instance.WellFormed`.

### Numbers

Every number of the instance that the encoding represents is written in unary:

* the **distance bound** `d` is the size of the marked set `bnd`. `d + 1` is part of
  `Problem.size`, so no cap is needed;
* a **relation symbol** `R` is the index element of rank `R`. In a well-formed instance
  `R < schema.length ≤ Problem.size x`, so the index element exists;
* **argument positions** and **tuple positions** are ranks of index elements. They are
  bounded by the size of the atom or tuple;
* the **arity** of a relation symbol that occurs in `q` or `E` is the number of argument
  positions of its facts. In a well-formed instance this equals the arity in the schema.

No number had to be capped.

### What the encoding does not represent

* **Names of variables and values.** Variables, values and relation symbols are natural
  numbers in `Problem.lean`. For variables and values, only equality matters:
  `Problem.IsYes` is invariant under renaming the variables of `q` and, separately, the
  values of each example. `Spec.isYes_iff_of_rep` proves that all instances represented by
  a structure have the same answer. So each distinct variable or value is an element, and
  its binary name is not stored. The values of different examples (and the variables of
  `q`) are different elements, as in the paper, where examples are independent.
* **The schema beyond the symbols in use.** The candidate CQs `q'` only use relation
  symbols that occur in `(q, E)` (Remark 3.1, as modeled in `Problem.lean`). So only those
  symbols and their arities affect the answer. The length of the schema and the arities of
  unused symbols are not represented.
* **Order and repetitions in lists of atoms and facts.** These are sets in the semantics.
  Duplicate atoms of an example give a single fact element. The lists `pos` and `neg` keep
  one example element per list entry, so a repeated example appears twice. That is harmless.

### Sizes

`Spec.encoding_size : encoding.size = Problem.size` holds by `rfl`. The universe has
between `Problem.size x` and `2 · Problem.size x` elements (`size_le_card_items`,
`card_items_le`). The upper bound holds because each example contributes at most its own
size in examples, values and facts (`example_card_le`). The lower bound comes from the
`Problem.size x` index elements. They make the universe large enough when the binary
names of variables, values and symbols, which are not stored, make up most of the size.

### Ill-formed inputs

Ill-formed inputs are no-instances (`Problem.NOTES.md`). Their encoding is the same
universe and relations, with every element marked `bad`. The structure-level problem
rejects any structure with a `bad` element. The well-formedness sentence accepts it (see
below). So every encoded structure, of a well-formed input or not, satisfies
`wfSentence`.

The encoder decides `Problem.Instance.WellFormed`, which is a syntactic condition. The
alternative is to encode ill-formed inputs faithfully, for instance an atom with a symbol
outside the schema, given in binary. That would need extra structure (the schema with
capped arities, out-of-schema symbols) that the problem never uses on well-formed inputs.

## The problem on structures (`Spec.problem`)

`Spec.Rep A x` says that the structure `A` represents the concrete instance `x`:

* `x` is well formed;
* `A` has no `bad` element;
* the number of `bnd` elements is `x.bound`;
* there are maps `exE : ℕ → A` and `valE : ℕ → ℕ → A` such that:
  * the examples of `A` are exactly the elements `exE k`, for `k` an index of `exs x`;
  * `exE k` is the query example iff `k = 0`;
  * for `k ≠ 0`, `exE k` is positive iff `k ≤ x.pos.length`;
  * `exE k` represents the `k`-th example (`Spec.RepEx`), its values being read through
    `valE k`, injectively.

`RepEx` says three things. Every fact of the data example is represented by a fact element
of `exE k`, and every fact element of `exE k` represents one of its facts (`Spec.RepFact`:
symbol and arguments, positions read as ranks). The element carries the tuple
(`Spec.RepTup`).

`Spec.problem` holds of `A` when `A` represents some yes-instance:
`∃ x, Rep A x ∧ IsYes x`. It is isomorphism-invariant because `Rep` is
(`Spec.rep_iso`). Two instances represented by the same structure agree on `IsYes`
(`Spec.isYes_iff_of_rep`). They differ only by:

* a permutation of the variables of `q`. The edit distance is invariant under it
  (`Spec.editDist_perm`, through cores renamed by permutations);
* permutations of the values of each example (`Spec.homTo_perm_target`);
* order and repetitions in lists;
* the schema outside the symbols in use.

So `problem` is the concrete problem read on structures. The problem is defined through
`Problem.IsYes` instead of being restated in terms of relations. Cores and edit distance
then have a single definition, the one of `Problem.lean`.

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

`wfSentence` is written with the library's `fo%` syntax. It is `(∃ a, bad a) ∨ core`,
where `core` (`Spec.WFCore`) is the conjunction of:

1. `lt` relates index elements only, and is irreflexive, transitive and total on them;
2. there is exactly one query example;
3. `sym` points to index elements, is functional, and every fact of an example has a
   symbol;
4. at every fact, `arg` describes a list: positions are index elements, there is at most
   one argument per position, and the positions form an initial segment of `lt`;
5. the same for `tup` at every example;
6. two facts with the same symbol element have arguments at the same positions (all atoms
   of a relation symbol have the same arity);
7. all examples have tuple entries at the same positions (all tuples have the arity of
   `q`);
8. the answer tuple of the query example has no repeated variable;
9. every answer variable occurs in an atom of the query example (safety).

`Spec.realize_wfSentence` proves that the sentence expresses `Spec.WFProp`, the same
condition written as a Lean proposition. `Spec.wellFormed` is
`DecisionProblem.ofSentence wfSentence`.

Junk the sentence does not exclude is ignored by `Rep`, and by the decoder. Examples:
facts attached to no example, relations on elements of the wrong kind, elements of no
kind, `bnd` marks outside the index elements, or values shared between examples.

## The decoding (`Spec.decoding`)

`Spec.dec : FinPresentation L → Option Instance` is computable. On a presented structure:

* if some element is `bad`, it returns `Spec.junk`. This is a fixed ill-formed instance (its
  answer variable occurs in no atom), hence a no-instance, like the structure;
* else, if `WFCore` holds (decided by a `Decidable` instance), it returns the instance
  read off the structure (`Spec.build`):
  * the query is the tuple and the facts of the unique query example;
  * the positive and negative examples are listed in the order of the element indices;
  * a value or variable is named by its element index;
  * a relation symbol is the rank of its index element;
  * the arguments and tuples are read position by position, in rank order;
  * the schema has one relation symbol per index element, whose arity is the number of
    argument positions of its facts (`0` if it has none);
  * the bound is the number of `bnd` elements;
* otherwise it returns `none`.

On a well-formed structure without `bad` elements, the decoded instance is well formed
and represented by the structure (`Spec.rep_build`). So it is decided as the structure is
(`Spec.dec_sound`). Every nonempty well-formed structure decodes (`Spec.dec_total`).

Running the decoder takes polynomial time. Checking `WFCore` alone takes up to `n⁵` steps
on `n` elements.

## Summary of choices

* Relation symbols, positions, arities and the bound are unary (ranks and a marked set).
  Variable and value names are dropped, since only equality matters. No cap was needed.
* There are `Problem.size x` index elements, so the universe is never smaller than the
  declared size.
* The query is encoded as its canonical example, next to the examples of `E`.
* Atoms and facts are sets, examples are list entries, and values are local to their
  example.
* Ill-formed inputs are encoded with a `bad` mark on every element. Marked structures are
  well formed and are no-instances.
* The schema is represented only through the symbols in use and their arities.
* `problem` is defined through `Rep` and `Problem.IsYes`.
