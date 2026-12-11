# Notes on `Spec.lean`

`Spec.lean` states Corollary 26 of Oriol, *Conjunctive Query Containment with Safe Negation
and TGD One-Boundedness* (ICDT 2026), "Deciding CQ¬_HT membership is EXPTIME-hard", as

    def MainStatement : Prop := DescriptiveComplexity.EXPTIME.Hard (Spec.wellFormed ⊓ Spec.problem)

over the concrete problem of `Problem.lean` (instances: queries with negated atoms; yes-instances:
queries in `CQ¬_HT`; size: textbook size with binary names). `MainStatement` is neither proved
nor assumed. Everything else (size bounds, `encoding_size`, `faithful`, `decoding`) is proved
with no `sorry` and only the standard axioms.

## Vocabulary `Spec.L`

Eight relation symbols:

| Symbol | Arity | Meaning |
|---|---|---|
| `pos` | 1 | positive atom of the query |
| `neg` | 1 | negated atom of the query |
| `slot` | 1 | argument slot of an atom |
| `arg s a` | 2 | `s` is an argument slot of the atom `a` |
| `var s` | 1 | the argument in slot `s` is a variable (otherwise it is a constant) |
| `posn` | 1 | bit position |
| `bit x p` | 2 | the binary digit at position `p` of the name carried by `x` (an atom or a slot) is `1` |
| `le` | 2 | an order on the universe |

## The encoding (`Spec.encoding`)

For a query `q`, let `atoms q = pos ++ neg`. The universe is

    Univ q = Fin (atoms q).length ⊕ (Σ i, Fin (atoms q)[i].args.length) ⊕ Fin (size q)

* **One atom element per list entry** of `pos ++ neg`. The entry `i` is marked `pos` if
  `i < pos.length` and `neg` otherwise. An atom that occurs in both lists, or twice in one
  list, gets one element per occurrence.
* **One slot element `⟨i, j⟩` per argument** `j` of atom `i`. It is related by `arg` to the
  atom `i`, marked `slot`, and marked `var` exactly when the argument is a variable.
* **`size q` bit positions**, marked `posn`.
* **Names in binary.** The predicate name of atom `i` is written on the positions:
  `bit (atom i) (position p)` holds iff bit `p` of the name is `1`. The same holds for the
  variable or constant name of each slot. The kind of term (variable or constant) is given by
  `var`, so a variable and a constant with the same number stay distinct, as in `Problem`.
* **The order `le`** is the lexicographic order on the key `(0, i, 0)` for atoms,
  `(1, i, j)` for slots and `(2, p, 0)` for positions: atoms by index, then slots by atom and
  argument index, then positions by index. It does two jobs. First, it gives place values to
  the positions: the rank of a position is the number of positions strictly below it, and
  the digit at a position of rank `r` is worth `2 ^ r`. Second, it orders the arguments of an
  atom: the argument of index `j` is the slot with exactly `j` slots of the same atom below it.
* The encoder `Spec.relBool` is a plain computable `def` (it is also compiled by
  `scripts/CheckSpec.lean`).

### Size bounds

`encoding.size = Problem.size` holds by `rfl` (`encoding_size`). The universe has
`#atoms + Σ arities + size q` elements:

* `card_le`: every atom costs at least `1 + arity` in `Problem.size`, so
  `#atoms + Σ arities + 1 ≤ size q` and the card is at most `2 · size q`;
* `le_card`: there are `size q` positions, so `size q ≤ card`.

### Why binary names, and why `size q` positions

The only numbers in an instance are the names: predicate names, variable names and constant
names. `Problem.size` counts each name by its bit length. Writing a name `n` in unary (as a
marked set of `n` elements) would put `2^(bitLength n)` elements in the universe and break
`card_le`. Capping a name (replacing it by its minimum with a polynomial bound) would merge
distinct names and change the answer. So, as the instructions allow, the names are written
in binary, which is the representation the size measures. Without names in the universe, the
bit length would not be represented at all: a query with a single atom whose predicate name
has `k` bits has size about `k` but only a few atoms and slots, and `le_card` would fail.

`size q` positions are enough to write every name: each name's bit length is at most the size
of its atom, which is less than `size q`. This choice also makes `le_card` immediate. The
library's `BinarySubsetSum` encoding makes the same kind of choice.

The other numbers, which are structural, are carried as sizes of sets, in unary:

* the **arity** of an atom is its number of slots;
* an **argument index** is the number of sibling slots below the slot in `le`.

## The problem on structures (`Spec.problem`)

A structure is read as a query, for every structure (not only well-formed ones):

* `nameVal x = binNum le posn (bit x ·)`, with the library's `DescriptiveComplexity.binNum`:
  `∑ 2 ^ rank p` over the positions `p` with `bit x p`, where `rank p` counts the positions
  strictly below `p` for `le`;
* `termOf s` is `.var (nameVal s)` if `var s`, else `.const (nameVal s)`;
* `arity a` is the number of `s` with `arg s a`; `slotIndex a s` is the number of slots of `a`
  strictly below `s` for `le`;
* `argAt a j` is the term of the unique slot of `a` with index `j`;
* `readAtom a = ⟨nameVal a, [argAt a 0, …, argAt a (arity a - 1)]⟩`.

`Represents A q` says that the positive atoms of `q` (as a set) are the `readAtom a` for
`pos`-marked elements `a`, and likewise for the negated atoms with `neg`. Then

    problem A  :=  ∃ q, Represents A q ∧ Problem.IsYes q.

`Problem.IsYes` reads the lists only through membership (`Problem.NOTES.md`, choice 7). So the
order and repetitions of atoms do not matter, and `problem A ↔ IsYes q` whenever
`Represents A q` (`problem_iff_of_represents`). Isomorphism invariance follows from that of
each reading step (`binNum` and counting transport along isomorphisms).

**Junk conventions.** These only matter for structures that are not well-formed; none of
them applies to a well-formed structure.

* If an atom has no unique slot of index `j` (possible only when `le` is not a linear order),
  its argument `j` is the constant named `0`.
* An element marked both `pos` and `neg` contributes its atom to both lists.
* `bit` facts whose second element is not a position are ignored, as are `var` marks and `bit`
  facts on elements that are not slots. Slots are taken to be the elements `arg`-related to
  the atom, whether or not they are marked `slot`.
* On an infinite structure, the counts and sums are Mathlib's `Set.ncard` and `finsum`, which
  are `0` on infinite sets. Only finite structures matter to the library.

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

A first-order sentence, the conjunction of:

1. `le` is a linear order (reflexive, transitive, antisymmetric, total);
2. every element has exactly one of the sorts `pos`, `neg`, `slot`, `posn`;
3. `arg s a` implies that `s` is a slot and `a` is an atom (`pos` or `neg`);
4. a slot belongs to at most one atom (`arg s a ∧ arg s b → a = b`);
5. `var` marks slots only;
6. `bit x p` implies that `x` is an atom or a slot and `p` is a position;
7. every slot belongs to an atom.

`wellFormed = DecisionProblem.ofSentence wfSentence`, as required. Every encoded query is
well-formed (`wellFormed_enc`). On a well-formed structure, the slots of each atom are linearly
ordered by `le`, so each index below the arity has exactly one slot. The structure is then
read without any junk convention, as the query its sorts, slots and bits describe.
Well-formedness does not fix the number of positions or require the order to put atoms before
slots and slots before positions. Neither matters for the reading. The number of positions
only bounds the names that can be written.

## Faithfulness (`Spec.faithful`)

`encoding.Faithful Problem.IsYes (wellFormed ⊓ problem)`: for every query `q`,
`IsYes q ↔ wellFormed (Univ q) ∧ problem (Univ q)`. This holds because every encoding is
well-formed and `Represents (Univ q) q`: the atom element `i` reads back as `(atoms q)[i]`.
Indeed, the positions have ranks `0, 1, …` in `le`, every name is below `2 ^ size q`, the
slots of atom `i` are `⟨i, 0⟩, …` in that order, and `var` gives the kind of each term.

## The decoding (`Spec.decoding`)

`decode S` computes, on a presentation `S` (universe `Fin S.card`), the same reading as above
with `Finset` counts and sums (`cRank`, `cName`, `cArity`, `cSlotIndex`, `cArgAt`, `cAtom`).
It returns the query whose `pos` list holds the atoms read from the `pos`-marked elements, in
the order of `Fin S.card`, and whose `neg` list does the same for `neg`. The query represents
`S` (`represents_decode`), so `IsYes q ↔ problem S` for the decoded `q` (`sound`).

* The decoder is **total**: it returns `some` on every presentation, well-formed or not. So
  `total` holds trivially, and the junk conventions above say what it returns on structures
  that are not well-formed.
* The decoded query is polynomial in `S.card`. It has at most `S.card` atoms, each of arity at
  most `S.card`. Every name is a sum of at most `S.card` powers `2^rank` with `rank < S.card`,
  so it is below `S.card · 2^S.card` and has bit length `O(S.card)`. (On a well-formed
  structure, the ranks are distinct and the name is below `2^#positions`.) Lean does not check this bound (the library's interface does not measure the
  decoder); it is recorded here.
* The decoder is a plain computable `def`, compiled by `scripts/CheckSpec.lean`.

## Worked example

At the end of `Spec.lean`, two `#guard`s encode the query
`q() :- P₃(x₀, c₅) ∧ P₃(x₁, x₀) ∧ ¬R₇(x₀)` and present the encoding as a `FinPresentation`,
with its elements listed once in order and once in reverse order. They check that `decode`
returns the original atoms. In the reversed listing the positive atoms come back reversed:
argument order and names come from `le`, and atom order from the presentation.
