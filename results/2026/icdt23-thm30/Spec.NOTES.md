# Notes on `Spec.lean`

`Spec.lean` states Theorem 30 of X. Oriol, "CQ Containment with Safe Negation, and TGD
One-Boundedness" (ICDT 2026) with the DescriptiveComplexity library. The concrete problem
family is the one of `Problem.lean`: `Problem.IsYes k` on `Problem.Instance = Problem.Query`,
for each bound `k : Problem.Param = ℕ`.

## Declarations

| Declaration | Content |
|---|---|
| `Language.negQuery` (`fo_language`, symbol prefix `nq`) | the vocabulary |
| `Spec.L k` | `Language.negQuery`, the same for every `k` (with its `IsRelational` instance) |
| `Spec.width`, `Spec.Univ`, `Spec.encRel` | the universe of an encoded query and the encoder |
| `Spec.encoding k`, `Spec.encoding_size` | the bundled `Encoding`, with `size = Problem.size` (by `rfl`) |
| `Spec.readQuery` and its parts (`positions`, `rank`, `readNum`, `readArity`, `readTerm`, `readAtom`) | reading a query off a finite structure, given as a table of `Bool`-valued relations |
| `Spec.problem k` | the problem on structures: the structure is finite and the query read off it satisfies `Problem.IsYes k` |
| `Spec.WellFormedStr`, `Spec.wfSent`, `Spec.wfSentence k`, `Spec.wellFormed k` | well-formedness, in plain Lean and as a first-order sentence (`realize_wfSentence` proves they agree) |
| `Spec.faithful k` | `IsYes k i ↔ (wellFormed k ⊓ problem k) (encoding of i)` |
| `Spec.decode`, `Spec.decoding k` | the computable decoder and the bundled `Decoding` |
| `MainStatement` | exactly the required definition: membership in NP for every `k`, NP-hardness for some `k` |

`L k`, `encoding k`, `wfSentence k` and `decode` do not depend on `k`: the bound is the fixed
part of the input. It appears only in `problem k`, through `Problem.IsYes k`. It is not
encoded in the structures.

## The encoding

A query `i = ⟨pos, neg⟩` is encoded on the universe

    Univ i = {a // a ∈ i.pos} ⊕ {a // a ∈ i.neg} ⊕ Fin (width i)

* one element per positive atom, marked by `isPos`;
* one element per negated atom, marked by `isNeg`. An atom that is both positive and
  negated (as in a contradiction query `P(x) ∧ ¬P(x)`) gets two elements, one of each kind;
* `width i` *positions*, the elements carrying neither mark. They are strictly linearly
  ordered by `lt`. The position `j` (of rank `j` in the order) stands for the number `j`.

Positions index two things: the bits of names and the argument indices of atoms.

| Relation | Meaning in the encoding of `i` |
|---|---|
| `isPos(x)` | `x` is a positive atom |
| `isNeg(x)` | `x` is a negated atom |
| `lt(p, p')` | `p`, `p'` positions, `p < p'` |
| `predBit(a, p)` | bit `p` of the predicate name of atom `a` is 1 (`Nat.testBit`) |
| `argAt(a, p)` | `p < arity(a)` (the length of the argument list) |
| `argVar(a, p)` | the argument of `a` at index `p` is a variable (`Term.var`) |
| `argBit(a, p, b)` | bit `b` of the name of the argument of `a` at index `p` is 1 |

The number of positions is
`width i = max 1 (max over the atoms a of i of atomWidth a)`, where
`atomWidth a = max (numSize a.pred) (max (arity a) (max over the arguments t of numSize (name t)))`.
So `width i` is the largest index any atom needs, whether as a bit index of a name or as an
argument index. It is at least 1, so the universe is never empty, not even for the empty
query.

### Numbers: what is unary and what is binary

* **Names (predicates, variables, constants) are in binary**, one bit per position.
  `Problem.size` charges a name `n` its binary length `numSize n = max 1 (Nat.size n)`. A
  unary encoding of names (a marked set of `n` elements) would make the universe exponential
  in the size, e.g. for a one-atom query whose predicate name is `2^m`, and would violate
  `card_le`. Capping a name would merge distinct names and change the answer. Renaming the
  names into small ones before writing them in unary would make the universe smaller than
  the declared size allows (a one-atom query with a long name), and would violate
  `le_card`.
* **Arities, argument indices and bit indices are in unary.** The arity of atom `a` is the
  size of the marked set `{p | argAt(a, p)}` of positions. Argument and bit indices are
  ranks of positions. All of these are at most `width i ≤ size i`, so unary fits the bounds.
* No number is capped.
* The bound `k` is not part of the instance and is not encoded.

### Size bounds

`Nat.card (Univ i) = |pos| + |neg| + width i`.

* `card_le`: `|pos| + |neg| ≤ Σ atom sizes` (each atom has size ≥ 1), and
  `width i ≤ Problem.size i`, because `atomWidth a ≤ Atom.size a`. Hence
  `card ≤ 3 · (size + 1)`.
* `le_card`: each atom of `i` has `Atom.size a ≤ (width i + 1)^2`, since
  `Atom.size a = 1 + numSize pred + Σ (1 + numSize name) ≤ 1 + W + W(1 + W)` with
  `W = width i`. Hence `size ≤ 1 + (|pos| + |neg|)(W + 1)^2 ≤ (card + 1)^3`.

The encoder `encRel` is a plain computable `def`. The `#guard`s at the end of `Spec.lean`
run it, together with the decoder.

## The problem on structures

`Spec.problem k` holds on a structure `A` when `A` is finite (`∃ _ : Fintype A`) and
`Problem.IsYes k (readQuery (structTable A))` holds. Here `structTable A` is the table of
the relations of `A`, decided classically. `readQuery` reads a query off any finite table:

* positions: the elements marked neither `isPos` nor `isNeg`;
* `rank p`: the number of positions `p'` with `lt(p', p)`;
* a number with bit set `B` (a set of positions): `Σ_{p ∈ B} 2^(rank p)`;
* atom `a`: the predicate name has the bits `{p | predBit(a, p)}`, and the arity is the number
  of positions `p` with `argAt(a, p)`. The argument at index `j < arity` is a variable if
  `argVar(a, p)` holds for a position `p` of rank `j`, and a constant otherwise. Its name has
  the bits `{b | ∃ p of rank j, argBit(a, p, b)}`;
* the query: the set of atoms of the `isPos` elements as positive atoms, and the set of atoms
  of the `isNeg` elements as negated atoms.

The reading uses no choice (only sums, cardinalities and bounded existentials over finite
sets). So the same function, applied to the `Bool` table of a `FinPresentation`, is the
decoder. Isomorphism invariance of `problem k` is proved (`readQuery_map`): the reading is
invariant under any bijection that preserves the table, and it does not depend on the
`Fintype` instance.

On well-formed structures this reading is the intended one. The problem is also defined on
the other structures, and there `readQuery` still returns some query. Those structures are
excluded by `wellFormed k` in `MainStatement` (`wellFormed k ⊓ problem k`).

This choice of `problem` is the semantics "the structure represents a query that is a
yes-instance". `Problem.IsYes` quantifies over all queries `q₁` and all databases (the
definition of `CQ¹¬_HT`), so there is no simpler direct semantics on structures. Restating
containment, homomorphisms, unification and safety on structures would add a second
definition of the same notions, and that definition would need its own faithfulness proof.

## Well-formedness

`wfSentence k` is the conjunction of thirteen first-order clauses. `WellFormedStr` states
them in plain Lean, and `realize_wfSentence` proves `A ⊨ wfSent ↔ WellFormedStr A`:

1. no element is both `isPos` and `isNeg`;
2. `lt` relates positions only;
3. `lt` is irreflexive;
4. `lt` is transitive;
5. `lt` is total on positions;
6. `predBit(a, p)` implies `a` is an atom and `p` a position;
7. `argAt(a, p)` implies `a` is an atom and `p` a position;
8. `argVar(a, p)` implies `argAt(a, p)`;
9. `argBit(a, p, b)` implies `argAt(a, p)` and `b` is a position;
10. `argAt(a, ·)` is downward closed: the argument indices of an atom are an initial segment;
11. two distinct atoms of the same polarity differ in some `predBit`, `argAt`, `argVar` or
    `argBit` fact (positive and negated atoms are finite *sets*);
12. there is at least one position;
13. the last position is the only position, or it is used: some atom has a predicate bit
    there, an argument index there, or an argument-name bit there. In other words the number
    of positions is exactly the `width` of the query read off the structure.

Clauses 11–13 make the condition tight. Up to isomorphism, the structures satisfying
`wfSentence` are intended to be exactly the encodings `Univ i` of queries: no duplicate atom
elements, no superfluous positions. Only one direction is proved in Lean
(`wellFormedStr_enc`: every encoding satisfies `WellFormedStr`, which `faithful` uses). The
converse is not proved. The argument is as follows. In a well-formed structure the positions
are linearly ordered and ranked `0..N-1`. Every relation fact sits where the encoding of the
query read off the structure would put it. Atom elements of one polarity are in bijection
with the atoms read, by clause 11. `N` equals the width of that query, by clauses 12–13 and
the bounds `bits < N`, `arity ≤ N`.

## Decoding

`decode S = some (readQuery S.relBool)`. It never returns `none`: every presented structure
is read as some query. `sound` holds because `problem k (Fin S.card)` is, by definition,
`IsYes k` of that same reading (up to the `Fintype` instance and the classical vs. `Bool`
decision of the relations, both handled by `readQuery_structTable`). `total` is immediate.
Well-formedness is therefore not needed for decoding; it serves only to restrict the problem
in `MainStatement` to the structures of the intended shape.

## What is proved and what is not

Proved in full, with only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`):
the size bounds of the encoding, `encoding_size`, isomorphism invariance of `problem`,
`realize_wfSentence`, the round trip `readQuery_enc` (reading the encoding of `i` gives `i`),
`wellFormedStr_enc`, `faithful`, and `decoding`. `MainStatement` is stated, neither proved
nor assumed.
