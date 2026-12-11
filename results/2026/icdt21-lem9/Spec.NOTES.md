# Notes on `Spec.lean`

`Spec.lean` states Lemma 9 of Gottlob, Manna, Pieris and Ricioppo (ICDT 2026),
"Deciding whether a query from CCQ= is satisfiable is coNP-complete", for the
concrete problem of `Problem.lean` (`Problem.Instance`, `Problem.size`,
`Problem.IsYes`), using the DescriptiveComplexity library:

```lean
def MainStatement : Prop := DescriptiveComplexity.coNP.Complete (Spec.wellFormed ⊓ Spec.problem)
```

The statement is not proved and not assumed. Everything else is proved: the
size bounds of the encoding, `encoding_size`, `faithful` and `decoding`. No
`sorry` and no axioms beyond `propext`, `Classical.choice` and `Quot.sound`
are used. The encoder (`Spec.relBool`) and the decoder (`Spec.decode`) are
plain computable `def`s, and `#guard`s at the end of the file run both on small
examples.

## Declarations

| Declaration | Role |
|---|---|
| `FirstOrder.Language.ccqSat`, `Spec.L` | The vocabulary (15 relation symbols, see below). |
| `Spec.AbsInstance`, `AbsInstance.IsYes` | A query with every list replaced by the set of its elements, and `Problem.IsYes` read on these sets. |
| `AbsInstance.ofInstance`, `AbsInstance.isYes_ofInstance` | The sets of a concrete instance, and `Problem.IsYes q ↔ (ofInstance q).IsYes`. |
| `Spec.read` | The query (an `AbsInstance`) read off any `L`-structure. |
| `Spec.problem` | The problem on structures: `(read A).IsYes`. |
| `Spec.wfSentence`, `Spec.wellFormed` | The well-formedness sentence, and the corresponding decision problem. |
| `Spec.WF`, `Spec.realize_wfSentence` | What the sentence says, written as a Lean proposition, and the proof that the two agree. |
| `Spec.Elem`, `Spec.relBool`, `Spec.encoding` | The universe of an encoded instance, the encoder, and the bundled `Encoding`. |
| `Spec.encoding_size` | `encoding.size = Problem.size`, by definition. |
| `Spec.faithful` | `encoding.Faithful Problem.IsYes (wellFormed ⊓ problem)`. |
| `Spec.decode`, `Spec.decoding` | The decoder, and the bundled `Decoding L wellFormed Problem.IsYes problem`. |

## The vocabulary and the universe

The universe of the encoding of an instance `q` is the inductive type
`Elem q`:

| Element | Meaning | Marked by |
|---|---|---|
| `pos k`, `k < Problem.size q` | bit position `k`, which is also argument slot `k` | `posn` |
| `sch j` | the `j`-th entry `(R, ar(R))` of the schema | `sch` |
| `ans j` | the `j`-th entry of the answer tuple `ū` | `ans` |
| `patom j` | the `j`-th atom of `rel(Φ₁)` | `patom` |
| `eqp j` | the `j`-th equality of `eq(Φ₁)` | `eqp` |
| `neqp j` | the `j`-th inequality of `Φ₂` | `neqp` |
| `blk j` | the `j`-th negated conjunction `Φ₃ʲ` | `blk` |
| `natom j k` | the `k`-th atom of `Φ₃ʲ` | `inBlk (natom j k) (blk j)` |

The other relations are:

* `le p p'`: the order of the positions (`pos k ≤ pos k'` iff `k ≤ k'`);
* `bit x p`: bit `p` of the number carried by `x`. This number is the relation
  name of a schema entry or of an atom, or the variable of an answer entry;
* `abit x p`: bit `p` of the arity of the schema entry `x`;
* `hasArg x s`: `x` has an argument in slot `s`. An atom with `n` arguments has
  slots `pos 0, …, pos (n-1)`. An equality or inequality `t ⋈ t'` has two slots:
  `t` in `pos 0` and `t'` in `pos 1`;
* `argVar x s`: the argument in slot `s` of `x` is a variable. Otherwise it is
  a constant;
* `argBit x s p`: bit `p` of the name of the argument in slot `s` of `x`.

Every list entry gets its own element, so repeated entries give distinct
elements. `Problem.size` counts repetitions, and so does the universe. The
order of the lists is not recorded, apart from the order of the arguments of an
atom and of the two sides of an (in)equality. `Problem.IsYes` depends on the
lists only through membership (`AbsInstance.isYes_ofInstance`), so the order
does not matter.

## Numbers

The instance holds two kinds of numbers. All of them are written in binary,
bit `k` at position `pos k`:

* **names**: relation names, constants and variables. Only their equality
  matters to `Problem.IsYes`;
* **arities** in the schema. Their values matter, because they are compared
  with the number of arguments of an atom.

As the task asks, I first tried to write each of them in unary or after
capping. Neither works:

* **Unary is ruled out by the size bounds.** `Problem.size` counts a number by
  its binary length (`numSize n = log₂ n + 1`). A query that mentions the
  constant `2^m`, or a schema entry `(R, 2^m)`, has size `O(m)`. Writing that
  number in unary needs `2^m` elements, which breaks `card_le`.
* **Capping changes the answer.**
  * *Names.* Capping identifies all names above the bound. For example, the
    constant-only inequality `c ≠ c'` with `c, c'` above the bound is true
    before capping and false after.
  * *Arities.* Take the schema `[(R, 2^m), (R, 2^m + 1), (P, 1)]` and the query
    `{x | P(x)}`. It is not well-formed, because `R` gets two arities. Capping
    both arities of `R` to the same bound makes it well-formed and satisfiable.
    Arities of relations that do occur in an atom are at most the size, but a
    schema may list relations that occur in no atom.

So no number is capped, and all are written in binary over the shared
positions. The **argument index** of a term inside an atom is the one number
that is written in unary: the argument in slot `pos k` is the `k`-th one. An
atom has at most `Problem.size q` arguments, so this fits.

There are `Problem.size q` positions. That is enough for every binary length
(`numSize n ≤ Problem.size q` for every number of `q`, so `n < 2 ^ size q`) and
for every argument index (`Elem.num_lt`, `Elem.arity_lt`, `Elem.slot_lt`,
`Elem.slots_length_le`).

## Size bounds

`Fintype.card (Elem q) = size q + |schema| + |answer| + |posAtoms| + |eqs| + |neqs| + Σ_B (1 + |B|)`.
Every list entry adds at least 1 to `Problem.size`, so:

* `card_le`: `card ≤ 2 · size q`, a linear bound with `c = 2`;
* `le_card`: `size q ≤ card`, because of the positions; a linear bound with
  `c = 1`.

## The problem on structures (`problem`, `read`)

`read A` reads a query off an arbitrary `L`-structure `A`. It works on every
structure, well-formed or not, and isomorphic structures give the same query
(`read_equiv`):

* `rank p` is the number of positions strictly below `p` (the library's
  `bitRank`). A number is `∑ 2^rank p` over its set of bits at positions (the
  library's `binNum`). This gives `name x` (from `bit`) and `arity x` (from
  `abit`);
* the argument of `x` in the slot of rank `k` (`termAt x k`) takes its name
  from the bits `argBit x s p` over the positions `s` of rank `k`. It is a
  variable if `argVar x s` holds for such an `s`, and a constant otherwise;
* `nargs x` is the number of positions `s` with `hasArg x s`. `atomAt x` is the
  atom with relation name `name x` and arguments `termAt x 0, …, termAt x (nargs x - 1)`;
* the schema is the set of `(name x, arity x)` over the elements `x` marked
  `sch`. Similarly, the answer variables are the names of the `ans` elements and
  the atoms of `Φ₁` are the `atomAt` of the `patom` elements. An (in)equality is
  `(termAt x 0, termAt x 1)` for an `eqp` (`neqp`) element `x`. Each `blk`
  element `b` gives a negated conjunction, the set of the `atomAt x` with
  `inBlk x b`.

`problem A` is `(read A).IsYes`. `AbsInstance.IsYes` is `Problem.IsYes`
transcribed onto sets: `Problem.Instance.WellFormed`, a nonempty finite
database over the schema, and an assignment `h` satisfying conditions
(i)–(iv) of `Problem.IsAnswer`. `∃ c, h(ū) = c` is dropped there because it
always holds. The equivalence with `Problem.IsYes` is
`AbsInstance.isYes_ofInstance`. The well-formedness conditions of the
*instance*, such as a consistent schema, atoms over the schema and safe
variables, belong to `Problem.IsYes`. They are therefore part of `problem`, not
of `wfSentence`.

## Well-formedness (`wfSentence`)

`wfSentence` is a first-order sentence. `WF` states the same conditions in
Lean, and `realize_wfSentence` proves the two equivalent. The conditions are:

1. every element has exactly one of eight kinds: position, schema entry, answer
   entry, atom of `Φ₁`, atom of a negated conjunction (`∃ b, inBlk(x, b)`),
   negated conjunction, equality, inequality;
2. `le` relates only positions and is a linear order on them;
3. the bits of a number are positions, and only schema entries, answer entries
   and atoms carry a number. Arity bits are positions and only schema entries
   carry them;
4. `inBlk x b` implies that `b` is a negated conjunction, and each atom of a
   negated conjunction lies in only one negated conjunction;
5. only atoms, equalities and inequalities have argument slots, and slots are
   positions. A variable flag or a name bit of an argument sits in an existing
   slot, and name bits are positions;
6. the slots of an element form an initial segment of the positions, so they
   are the slots of ranks `0, …, n-1`;
7. an equality or inequality has exactly two slots.

Every encoded structure satisfies the sentence (`wf_encoding`).

The sentence does not require the number of positions to equal `Problem.size`
of the decoded instance, which is not first-order. Extra positions only add
leading zero bits.

I chose the sentence to describe the shape of encoded structures. Neither the
decoder nor `problem` needs it: `read` and `decode` handle any structure the
same way.

## The decoder (`decode`, `decoding`)

`decode S` computes the instance from a presented structure `S` (universe
`Fin S.card`). It goes through the elements of each kind in the order of
`Fin S.card` and computes names and arities as `∑ 2^rank`, with ranks counted
in `S`. It returns the lists `schema`, `answer`, `posAtoms`, `eqs`, `neqs`, and
`negConj` (one list of atoms per `blk` element). It is the computable
counterpart of `read`, and `ofInstance_decode` proves
`ofInstance (decode S) = read (Fin S.card)`. Hence
`Problem.IsYes (decode S) ↔ problem (Fin S.card)` for every `S`.

`decoding.dec S` is always `some (decode S)`, so totality on well-formed
structures holds trivially.

## Other choices

* **Names.** Each element of the universe is a constructor of `Elem q` indexed
  by positions in the lists of `q`. The `Fintype` instance goes through the
  equivalence `Elem.equivSum` with a sum of `Fin` types and one `Σ` type.
* **Vocabulary.** It is declared with the library's `fo_language` command in
  `FirstOrder.Language` (as `ccqSat`, symbols prefixed `cs`), following the
  library's convention. `Spec.L` is an `abbrev` for it.
* **Number of positions.** Using `Problem.size q` positions, rather than the
  largest binary length or arity of `q`, keeps the bound `n < 2 ^ size q`
  uniform. The universe stays linear in the size.
