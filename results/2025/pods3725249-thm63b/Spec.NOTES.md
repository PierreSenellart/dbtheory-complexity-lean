# Notes on `Spec.lean`

`Spec.lean` states Theorem 6.3, second sentence, of the paper (`eval-#^fms_ACQ` is #P-hard
under polynomial-time Turing reductions, the query being part of the input) with the
`DescriptiveComplexity` library:

```lean
def MainStatement : Prop :=
  DescriptiveComplexity.SharpP.OneCallHard (Spec.problem.restrict Spec.wfSentence)
```

`MainStatement` is neither proved nor assumed. Everything else is proved, and
`scripts/check.sh` reports only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Declarations

| Lean | Role |
|---|---|
| `Language.fmsInstance`, `Spec.L` | the vocabulary (declared with the library's `fo_language`) |
| `Spec.WFProp`, `Spec.wfSentence`, `Spec.realize_wfSentence` | well-formedness: as a Lean proposition, as a first-order sentence, and the proof that they agree |
| `Spec.wellFormed` | `DecisionProblem.ofSentence wfSentence` |
| `Spec.Table`, `Spec.decode` | reading an instance off a relation table |
| `Spec.problem` | the counting problem on structures |
| `Spec.Univ`, `Spec.encRel`, `Spec.encoding`, `Spec.encoding_size` | the encoder and its size bounds |
| `Spec.encoding_wfProp`, `Spec.faithful` | encoded instances are well formed, and the encoding is count-faithful |
| `Spec.decodePres`, `Spec.decoding` | the computable decoder |

## The vocabulary

Nine relation symbols:

| symbol | arity | meaning |
|---|---|---|
| `idx` | 1 | an *index* element (bit position and argument position) |
| `atom` | 1 | an atom of the query |
| `fact` | 1 | a fact of the database |
| `unit` | 1 | one unit of the number `k`, which is written in unary |
| `lt` | 2 | strict order of the indices |
| `relBit e j` | 2 | bit of rank `j` of the relation name of the atom or fact `e` is 1 |
| `arg e p` | 2 | `e` has an argument at position `p` |
| `var e p` | 2 | the argument of the atom `e` at position `p` is a variable (otherwise it is a constant) |
| `argBit e p j` | 3 | bit of rank `j` of the name of the argument of `e` at position `p` is 1 |

The *rank* of an index is the number of indices strictly below it in `lt`.

## The encoding (`Spec.encoding`)

The universe of the encoding of an instance `i = (q, k, D)` is

```
Univ i = Fin (width i) ⊕ Fin q.length ⊕ {f // f ∈ D} ⊕ Fin (kCap i)
```

and the relations are computed by `encRel`, a plain computable `def`.

1. **Indices.** `width i` index elements, ordered by their position in `Fin (width i)`.
   `width i` is the largest *width* of an atom of `q` or a fact of `D`. The width of an
   atom or a fact is the maximum of three quantities: the binary length (`numSize`) of
   its relation name, its number of arguments, and the binary length of each argument
   name. The indices are used for two things. They are the bit positions of every name:
   relation names, constants and variables are written in binary. They are also the
   argument positions: the `p`-th argument of an atom or a fact sits at the index of
   rank `p`. The indices are shared by all the atoms and facts, so the arguments of an
   atom and of a fact are aligned position by position.
2. **Names in binary.** A relation name, a constant or a variable is a natural number
   whose length counts in `Problem.size` as its binary length. A name cannot be written
   in unary: an instance with a single constant `2^m` has size about `m`, and a unary
   encoding of it would violate the library's `card_le` bound. Nor can a name be
   represented only by the identity of an element: then the binary length of names
   would not be reflected in the universe, and `le_card` would fail. So names are
   written in binary on the indices: `relBit e j` holds iff `Nat.testBit r j`, where `r`
   is the relation name of `e`, and `argBit e p j` holds iff `Nat.testBit c j`, where
   `c` is the name at position `p`. Variables and constants are told apart by `var`, so
   the disjointness of `Var` and `Const` is preserved even when they share a number.
3. **Atoms.** There is one atom element per *entry of the query list* (`Fin q.length`),
   not one per distinct atom. `Problem.size` counts the atoms of the query as listed,
   with repetitions. If repeated atoms shared an element, a query that repeats one atom
   many times would have a large size on a small universe, violating `le_card`. Repeated
   atoms therefore give elements with identical relations. This is harmless, since the
   count depends only on the set of atoms of the query.
4. **Facts.** There is one fact element per fact of the database (`{f // f ∈ D}`).
5. **The number `k`, capped, in unary.** `k` is part of the input and `Problem.size`
   measures it in binary, so it cannot be written in unary as such. The encoder first
   caps it: `kCap i = min k (Problem.size i)`, a bound linear in the size of the
   instance. Capping does not change the answer (`count_kCap`): a minimal support is a
   subset of `D`, so the count is `0` as soon as `k > |D|`, and `|D| < Problem.size i`
   (`card_db_lt_size`). The capped number is the number of `unit` elements. The cap is
   the size of the instance rather than `|D| + 1` for a reason of size bounds: if
   `k ≥ size`, the universe then has `size` unit elements, so the binary length of `k`
   (part of `Problem.size`) is reflected in the universe and `le_card` holds without
   padding.
6. **Size.** `encoding.size` is `Problem.size` itself (`encoding_size` is `rfl`). The two
   bounds of the library are:
   - `card_le`: `|Univ i| ≤ 4 · (size + 1)`. Each of the four parts is at most the size.
   - `le_card`: `size ≤ 3 · (|Univ i| + 1)^3`. With `N = width i`, an atom has size at most
     `N + N(1 + N)`, a fact at most `N + N²`, and `numSize k ≤ kCap i + 1`.

## Well-formedness (`Spec.WFProp`, `Spec.wfSentence`)

`wfSentence` is a first-order sentence. `realize_wfSentence` proves that it says exactly
`WFProp`, the conjunction of the following conditions:

- every element has exactly one of the four sorts `idx`, `atom`, `fact`, `unit`;
- `lt` relates indices only, and is irreflexive, transitive and total on the indices (a
  strict linear order);
- `relBit` and `arg` go from an atom or a fact to an index; `var` goes from an atom to a
  position where it has an argument; `argBit` goes from a position where the element has
  an argument to an index;
- the argument positions of an atom or a fact are downward closed in `lt`, so they are
  the indices of rank `0, …, n-1`;
- two fact elements with the same relation-name bits, the same argument positions and
  the same argument bits are equal, because a database is a set of facts.

Only the facts are required to be pairwise distinct: the query is a list, and its entries
may repeat (item 3 above). There is no condition on the number of indices beyond those
needed, so extra indices are allowed and act as leading zero bits. Nor is there any
condition on the number of units, since every number of units denotes a value of `k`.

The schema condition of `Problem.count` (every relation name used with a single, positive
arity) is **not** part of well-formedness. It is a condition on instances, and
`Problem.count` returns `0` on instances that violate it (`Problem.NOTES.md`, item 2).
Likewise, acyclicity is not part of well-formedness. A structure that violates either of
them is well formed, and it presents an instance whose count is `0`, exactly as in
`Problem.lean`. Every instance, including those with count `0`, has a well-formed
encoding (`encoding_wfProp`).

## The problem on structures (`Spec.problem`)

`decode t l` reads an instance off any relation table `t` (a `Bool`-valued test for each
symbol):

- the rank of an index is the number of indices strictly below it;
- a name is `∑ 2^rank` over the indices carrying a 1 bit;
- the arity of an atom or a fact is its number of argument positions, and its `j`-th
  argument is read at the positions of rank `j`;
- the query lists the atoms of the atom elements, in the order of the list `l`;
- `k` is the number of unit elements;
- the database is the set of facts of the fact elements.

`problem` gives a finite structure the count `Problem.count` of the instance it presents,
and gives an infinite structure the count `0`. It is invariant under isomorphism: the
decoded relation names, facts, atom set and `k` are all defined from the table without
reference to the identity of elements, and `Problem.count` depends on the query only
through its set of atoms (`count_congr`). The statement uses
`problem.restrict wfSentence`, which is `0` on structures that are not well formed. On
well-formed structures, `decode` is the inverse of the encoding: decoding an encoded
instance gives back the same set of atoms, the same database and the capped `k`
(`atomOf_enc`, `factOf_enc`). The order of the query list and the number of spare indices
are not recovered, and do not affect the count.

## Faithfulness (`Spec.faithful`)

For every instance `i`, `Problem.count i = (problem.restrict wfSentence) (encoding.Univ i)`.
Three supporting facts are proved alongside: the encoding is well formed
(`encoding_wfProp`), decoding the encoding gives back the instance with `k` capped, and
capping `k` does not change the count (`count_kCap`).

## The decoder (`Spec.decoding`)

`decodePres S` checks `WFProp` on the presented structure with a computable decision
procedure, and returns `none` if the check fails. Otherwise it returns
`decode S.relBool (List.finRange S.card)`, which lists the atoms in the order of the
elements. Every well-formed presentation decodes (`total`), and the decoded instance has
the count `problem` gives to the presented structure (`sound`).

Both the encoder (`encRel`, hence `encoding.relBool`) and the decoder (`decodePres`) are
computable. On a small instance (three query atoms, one of them repeated, four facts,
`k = 2`), the decoder applied to the encoder's tables returns the original query list, the
original database and `k = 2`, with the same count (`1`). It returns `none` on a
presentation in which an element is both an index and an atom.
