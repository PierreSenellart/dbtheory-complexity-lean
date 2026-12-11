# Notes on `Spec.lean`

`Spec.lean` states Theorem 3.3 of *Complexity of Evaluating GQL Queries* ("the data
complexity of the evaluation problem for restrictor-free GQL queries is NL-complete") with
the DescriptiveComplexity library. It does this for the problems `Problem.IsYes q` of
`Problem.lean`. The query `q : Problem.Param` is the fixed part. The measured part is a
`Problem.Instance`: a property graph given by four lists, plus a candidate tuple.

## Vocabulary

`Spec.L q` is `FirstOrder.Language.propGraph`, declared with the library's `fo_language`.
It is the same for every query `q`: the query is fixed and is not part of the structure.

| symbol | arity | meaning on an encoded instance |
|---|---|---|
| `node` | 1 | the element is an entry of the list `nodes` |
| `edge` | 1 | the element is an entry of the list `edges` (a triple `(e, src(e), tgt(e))`) |
| `prop` | 1 | the element is an entry of the list `props` (a triple `(o, k, v)`) |
| `label` | 1 | the element is an entry of the list `labels` (a pair `(o, ℓ)`) |
| `comp` | 1 | the element is a component of the candidate tuple |
| `posn` | 1 | the element is a bit position |
| `le` | 2 | a linear order of the universe |
| `bitA`, `bitB`, `bitC` | 2 | `bitA x p`: the first number of the entry `x` has bit 1 at the position `p` (and likewise for the second and third numbers) |
| `isEdge` | 1 | the object of a `prop` or `label` entry, or the value of a `comp` entry, is an edge |
| `isData` | 1 | the value of a `comp` entry is a property value |

Which number of an entry is its first, second or third number:

| entry | first number (`bitA`) | second (`bitB`) | third (`bitC`) | tags |
|---|---|---|---|---|
| node `n` | `n` | – | – | – |
| edge `(e, s, t)` | `e` | `s` | `t` | – |
| property `(o, k, v)` | identifier of `o` | key `k` | value `v` | `isEdge` iff `o` is an edge |
| label `(o, ℓ)` | identifier of `o` | label `ℓ` | – | `isEdge` iff `o` is an edge |
| tuple component `v` | identifier of the node or edge, or the property value | – | – | `isEdge` iff `v` is an edge, `isData` iff `v` is a property value |

A missing number has no bit set (`Spec.Entry.numB` and `Spec.Entry.numC` are `0` there).
An object or value with no tag is a node.

## The encoding (`Spec.encoding`)

* **Universe.** `Fin (entries I).length ⊕ Fin (Problem.size I)`. The left part has one
  element per entry of the lists of `I`. `Spec.entries` lists them in this order: the
  nodes, the edges, the properties, the labels, and the tuple components, each list in its
  own order. The right part has `Problem.size I` bit positions. Repeated entries of a list
  get separate elements, so the encoding records each list exactly: its order, and its
  repetitions.
* **Order.** `le` puts the entries in the order of `Spec.entries` and then the positions,
  with position `p` of place value `2 ^ p`. Since the order follows each list, the tuple
  components keep their order, which is the order of `sch(Q)` (Problem.NOTES.md, item 4).
* **Numbers in binary.** Every number of the instance is written in binary along the
  positions: node and edge identifiers, keys, labels and property values. Unary was
  ruled out by the size bounds. `Problem.size` counts the bit length of each number
  (`Problem.bits`), so writing a single number `n` in unary would need `n` elements for a
  size of about `log n`, which breaks `card_le`. Capping was ruled out because it changes
  answers. These numbers are only ever compared for equality, with each other and with
  the constants of the query. Replacing them by `min n b` would merge distinct large
  identifiers, keys or values. That can change the answer: for example, two distinct
  edges get the same identifier, and the graph is then no longer well formed. So no
  number is capped, and none is written in unary.
* **Number of positions.** There are `Problem.size I` positions. Every number `n` of `I`
  has `bits n ≤ Problem.size I`, so `n < 2 ^ Problem.size I`, and `Problem.size I`
  positions are enough for all of them. This bound is simpler than the largest bit length,
  and it is still linear.
* **Size bounds.** Every list entry contributes at least 1 to `Problem.size I`, so the
  universe has between `Problem.size I` and `2 · Problem.size I` elements. Both bounds of
  `Encoding` are linear (`Encoding.linear_bound`). The declared size is exactly
  `Problem.size` (`encoding_size` is `rfl`).
* **Computability.** The encoder `Spec.relBool` is a plain `def`, and it runs. A `#guard`
  at the end of `Spec.lean` presents the encoding of a small instance on `Fin n`
  (`Spec.presentation`), decodes it, and gets the instance back.

## The problem on structures (`Spec.problem`)

A *listing* of a structure (`Spec.IsListing`) is a list of all its elements, without
repetition, that is sorted by `le`. A finite structure whose `le` is a linear order has
exactly one listing (`Spec.listing_unique`). An infinite structure has none.

`Spec.read rel els` reads an instance from a list of elements `els`, where `rel` gives the
relations:

* each list of the instance is the list of the elements of the matching kind, in the
  order of `els`;
* each number is read in binary: the `i`-th position of `els` has place value `2 ^ i`
  (`Spec.readNum`, `Spec.ofBits`);
* the sort of an object or value is read from the tags (`Spec.readObj`,
  `Spec.readValue`).

`problem q` holds on `A` when the instance read from some listing of `A` satisfies
`Problem.IsYes q` (`Spec.Holds`). So the problem on structures is exactly the concrete
problem, read through the structure, and it does not restate the GQL semantics a second
time. It is isomorphism-invariant because an isomorphism maps listings to listings and
preserves what is read (`Spec.read_map`).

The conditions that `Problem.IsYes` puts on the data stay inside the problem, as in
`Problem.lean`. These are `Graph.WellFormed` (`src` and `tgt` are functions into the
nodes, `prop` is a partial function, the labelled and propertied objects exist) and the
length of the tuple. Lists that break them are concrete no-instances, so they are
yes-instances of neither `problem q` nor `IsYes q`. They are not part of the
well-formedness sentence below, which is only about how instances are represented.

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

`wfSentence q` is a first-order sentence, written with the library's `fo%` syntax.
`Spec.realize_wfSentence` proves that it is equivalent to the Prop-level `Spec.WF`, which
says:

1. `le` is a linear order (reflexive, transitive, antisymmetric, total; the library's
   `IsLinOrd`);
2. every element is of exactly one of the six kinds `node`, `edge`, `prop`, `label`,
   `comp`, `posn`;
3. `bitA x p` only holds when `p` is a position and `x` is not one. `bitB x p` needs `x` to
   be an edge, property or label entry. `bitC x p` needs `x` to be an edge or property
   entry. In all three, `p` must be a position;
4. `isEdge` only marks property, label and tuple entries, and `isData` only marks tuple
   entries that are not also marked `isEdge`.

Every encoded instance satisfies these conditions (`Spec.wf_encoding`).

A structure that satisfies them represents exactly one instance, read from its unique
listing. It need not be isomorphic to an encoding: `le` may interleave the kinds, and the
number of positions is arbitrary, so there may be extra leading zeros. None of this
changes the instance that is read. `wfSentence` does not try to rule these structures
out. Fixing the number of positions as a function of the instance would not be
first-order, and the reading does not depend on these details anyway.

## Faithfulness (`Spec.faithful`)

The listing of an encoded instance is its entries, then its positions
(`Spec.listing`), and reading it gives back the instance exactly
(`Spec.read_listing_eq`). Each number is read modulo `2 ^ Problem.size I`, which leaves it
unchanged. Because the listing is unique, `problem q` holds on the encoding of `I` exactly
when `IsYes q I` holds (`Spec.holds_encoding_iff`). Encodings are also well formed, so
`IsYes q I ↔ (wellFormed q ⊓ problem q) (encoding of I)`.

## Decoding (`Spec.decoding`)

The decoder `Spec.decode` is a plain `def`, and it works directly on a `FinPresentation`:

* it checks, by finite enumeration, that `le` is a linear order on `Fin card`
  (`Spec.IsLinP`, decidable), and returns `none` if it is not;
* otherwise it sorts the elements with `List.mergeSort` along `le` (`Spec.sortFin`), which
  gives the unique listing, and returns the instance read from it.

*Soundness* holds because the sorted list is the only listing, so the decoded instance is
exactly the one `problem q` evaluates. *Totality* holds because a well-formed structure
has a linear order.

## The statement

`MainStatement` is the required definition, written verbatim: for every query `q`,
`wellFormed q ⊓ problem q` is in NL, and for some query `q` it is NL-hard. `Spec.lean`
only states it. It does not prove it, and it does not assume it.
