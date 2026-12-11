# Notes on `Spec.lean`

Statement, on finite structures, of Theorem 4.3 (restrictor-free case) of *Complexity of
Evaluating GQL Queries*:

> For every M ∈ {M_{ℕ,+,<}, M_{ℝ,+,≤}, M_{ℝ,+,×,≤}}, the data complexity of the evaluation
> problem of a Boolean GQL query Q with an M-data type is NL-complete if Q is
> restrictor-free.

The fixed part `q : Problem.Param` is the pair `(M, Q)`. The measured part is a property
graph `G : Problem.Instance`, given by four lists of natural numbers and value codes
(`Problem.lean`). `MainStatement` is exactly the required definition:

- membership in NL of `wellFormed q ⊓ problem q` for every `q`;
- NL-hardness of `wellFormed q ⊓ problem q` for some `q`.

It is neither proved nor assumed. Everything else is proved, and the only axioms used are
`propext`, `Classical.choice`, and `Quot.sound`.

## Declarations

| Lean | Role |
|---|---|
| `Kind`, `Field`, `Flag`, `Rel`, `lang`, `L q` | The vocabulary (the same for every `q`) |
| `Reader`, `readNum`, `readGraph` | Reading a list of elements, with Boolean relations, as a property graph |
| `Cell`, `cells`, `fieldVal`, `flagVal`, `posBit`, `cellReader`, `encRel` | The encoder |
| `encoding q`, `encoding_size q` | The bundled `Encoding`, with `size = Problem.size` (by `rfl`) |
| `IsEnum`, `LeRel`, `readerOf`, `graphOf` | Reading an arbitrary structure along its order |
| `problem q` | The decision problem on structures |
| `wfSentence q`, `wellFormed q` | Well-formedness, as one first-order sentence |
| `faithful q` | `IsYes q G ↔ (wellFormed q ⊓ problem q) (encoding of G)`, for every `G` |
| `presLe`, `presReader`, `presEnum`, `junkGraph`, `decode`, `decoding q` | The computable decoder and the bundled `Decoding` |
| `MainStatement` | The theorem |

## The encoding

### Universe

The universe of the encoding of `G` is `Fin (cells G).length`. The list `cells G` has one
element per list entry and then a block of bit positions, in this order:

1. one element per entry of `G.nodes` (`Cell.node j` for the `j`-th entry);
2. one element per entry of `G.edges` (`Cell.edge j`);
3. one element per entry of `G.labels` (`Cell.label j`);
4. one element per entry of `G.props` (`Cell.prop j`);
5. `Problem.size G` bit positions (`Cell.pos p`, with place value `2 ^ p`).

Entries are kept with their multiplicity and in their list order. The order matters for
`Problem.PropertyGraph.Valid`: a repeated edge entry, or a repeated `(object, key)`
pair, makes a graph invalid. So the encoding records exactly the lists, and the decoder
returns them unchanged.

### Relations

The vocabulary `lang` has these relation symbols:

- `le` (binary): the order of `Fin`. The order serves two purposes:
  - It gives the place values of the bit positions: the position of rank `p` among the
    positions has place value `2 ^ p`.
  - It fixes the order of the entries in each list.
- `kind k` (unary), for `k ∈ {node, edge, label, prop, pos}`: the kind of an element.
- `bit f` (binary), for each numeric field `f` of an entry. `bit f (x, p)` holds when bit
  `p` of field `f` of entry `x` is `1`. The fields are:
  - `id`: the identifier of a node entry, or of an edge entry;
  - `src`, `tgt`: the endpoints of an edge entry;
  - `obj`: the identifier of the object of a label or property entry;
  - `name`: the label of a label entry, or the key of a property entry;
  - `num`: the number `n` of a code `nat n`, or `|num|` for a code `rat num den`;
  - `den`: the denominator `den` of a code `rat num den`.
- `flag g` (unary), for three flags:
  - `onEdge`: the object of a label or property entry is an edge rather than a node;
  - `rat`: the value code is `rat` rather than `nat`;
  - `neg`: the numerator of a `rat` code is negative.

The encoder `encRel` is a plain computable `def`. CheckSpec compiles it, and it was also
run on small graphs.

### Numbers are written in binary

Every number of an instance is written in binary over the bit positions. This includes
node and edge identifiers, endpoints, object identifiers, labels, keys, numerators, and
denominators. No number is written in unary, for these reasons:

- **Size bounds.** `Problem.size` counts every number by its bit length (`natBits`). A
  graph with one node whose identifier is `2 ^ k` has size `O(k)`. A unary
  representation of that identifier needs `2 ^ k` elements, so `card_le` fails. The
  same holds for every other number of the instance.
- **No capping.** Capping cannot be used for most numbers, because it would change the
  answer:
  - Node and edge identifiers, and keys, are compared for equality, including in
    `Valid`. Capping would merge distinct values.
  - Property values are compared through `+`, `·` and `≤` in `M`-conditions, so their
    exact magnitude matters.
- **Labels.** Labels outside the finitely many labels of `Q` could be capped without
  changing the answer. I did not cap them: they are written in binary like everything
  else. The task allows capping but does not require it. Writing labels exactly keeps
  the encoding injective and the decoder an exact inverse.

The block of positions has length `Problem.size G`. Every number `n` of `G` satisfies
`natBits n ≤ Problem.size G`, so `n < 2 ^ Problem.size G` and `n` fits in the block. This
follows the library's `binarySubsetSumEncoding`, which also uses `size + 1` positions.

Integers (numerators of `rat` codes) are written as a sign flag (`neg`) and an absolute
value (`num`). On a `nat` code the encoder never sets `neg`, `rat`, or any `den` bit.

### Size bounds (fields of `Encoding`)

The universe has `|nodes| + |edges| + |labels| + |props| + size G` elements.

- Every list entry contributes at least `1` to `Problem.size`, so the number of entries
  is at most `size G` (`entries_le_size`).
- `card_le` holds with the linear bound `card ≤ 2 · (size + 1)`.
- `le_card` holds with `size ≤ card + 1`.

## The problem on structures (`problem q`)

`problem q` holds on a structure `A` when some list `es` enumerates `A` in increasing
order for `le` (`IsEnum`), and `Problem.IsYes q (graphOf A es)` holds.

- **`IsEnum le es`** means: `es` lists each element exactly once, and `le es[i] es[j] ↔
  i ≤ j`. Such a list exists only when `le` is a linear order, and it is unique
  (`IsEnum.unique`).
- **`graphOf A es`** is `readGraph` applied to the relations of `A` along `es`:
  - the positions are the elements of kind `pos`, in `es` order, with increasing place
    values;
  - each list of the graph is the sequence of elements of the corresponding kind, in
    `es` order;
  - each number is read from its bits (`readNum`);
  - objects and value codes are rebuilt from the flags. A code is `rat` when `rat` is
    set. Its numerator is `-num` when `neg` is set and `num` otherwise.

Isomorphism invariance holds because an isomorphism maps an enumeration to an
enumeration, and `readGraph` commutes with this map (`holds_of_equiv`, `readGraph_map`).

The semantics of GQL is used only through `Problem.IsYes`. `Spec.lean` does not restate it
on structures: a structure is read as a property graph, and the problem is the
evaluation problem of `Problem.lean` on that graph. So the answer on structures is,
by definition, the concrete answer on the graph the structure represents.

**Junk.** `readGraph` is total, so `problem q` is defined on every structure. On structures
where `le` is not a linear order, `problem q` is false. A structure may also violate the
conventions of the encoding, for example:

- an element may have two kinds;
- a bit may point to an element that is not a position;
- a flag may be set on a node entry.

Such a structure is still read as some property graph: bits to non-positions are ignored,
and an element is read once for each of its kinds. `wellFormed q` excludes these
structures from `MainStatement`.

**Faithfulness on encodings** (`problem_encoding`). On the encoding of `G`:

- the only enumeration is `List.finRange`;
- reading the encoding along it returns exactly `G` (`readGraph_cells`).

So `problem q` holds on the encoding of `G` iff `Problem.IsYes q G`. This covers invalid
lists too: they are encoded and decoded unchanged and are no-instances on both sides.

## Well-formedness (`wfSentence q`)

`wfSentence q` is one first-order sentence, written with the library's `fo%` syntax. It is
a conjunction of:

1. `le` is reflexive, antisymmetric, transitive, and total, i.e. a linear order;
2. every element has a kind, and no element has two kinds;
3. the kinds come in blocks, in the order node, edge, label, prop, pos;
4. `bit f (x, p)` implies that `p` is a position and that the kind of `x` carries the
   field `f` (`Field.allowed`);
5. `flag g x` implies that the kind of `x` carries the flag `g` (`Flag.allowed`);
6. `neg` and the `den` bits occur only on entries with the `rat` flag.

Every encoding satisfies `wfSentence q` (`wellFormed_encoding`). The sentence describes the
structures that are laid out like encodings. It does not fix the number of bit
positions, since a well-formed structure may have more positions than the size of the
graph it represents. Every well-formed structure with at least one element still
represents a property graph: the one `graphOf` reads from it.

Conditions such as "edge endpoints are nodes", "identifiers are distinct", or "value
codes have nonzero denominators" are **not** part of well-formedness. They belong to
`Problem.PropertyGraph.Valid`, which is a conjunct of `Problem.IsYes`, following choice 9
of `Problem.NOTES.md`: invalid lists are instances, and they are no-instances.

`wellFormed q` is `noncomputable`, because Mathlib's finite conjunctions and quantifier
blocks of formulas are. It is only used as a `Prop`. `problem q` is computable.

## The decoder (`decode q`, `decoding q`)

`decode q S` works in three steps:

1. It sorts the elements `Fin S.card` of a presented structure by its order `le`
   (`List.insertionSort`).
2. It checks, by a decidable test, whether the sorted list enumerates the structure in
   increasing order (`IsEnum`).
3. If so, it returns the property graph read along that list. Otherwise it returns
   `junkGraph`, the list graph with no node and one edge `(0, 0, 0)`. That graph is not
   valid, so it is a no-instance.

The decoder is a plain computable `def`. Run on the presented encoding of a small graph,
including a presentation with the order reversed, it returned the original graph.

Soundness (`decode_sound`):

- When the check succeeds, the sorted list is the unique enumeration. So `problem q`
  holds on `S` iff `Problem.IsYes q` holds for the returned graph.
- When the check fails, no enumeration exists, so `problem q` is false on `S`. If an
  enumeration existed, the sorted list would equal it (`insertionSort_eq_of_isEnum`).

The decoder always returns `some`, so `total` holds on every presentation, well-formed
or not.

## Other choices

- **One vocabulary for all `q`.** `L q` is `lang`, independent of the data type and the
  query: the representation of a property graph does not depend on them. The kind of a
  value code (`nat` / `rat`) is in the structure, through the `rat` flag. A code of the
  wrong kind for `M` is a no-instance through `Problem.Decodes`.
- **No constants for the labels and keys of `Q`.** These labels and keys are read as
  numbers, like all others. `L q` needs no symbol for them.
- **Order in the vocabulary.** The vocabulary contains a linear order `le`. The binary
  representation needs it to give place values to the bit positions, and the list order
  of `G` is part of the input.
