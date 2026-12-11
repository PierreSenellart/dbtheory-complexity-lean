# Notes on `Spec.lean`

`Spec.lean` states Theorem 25 of Oriol, *Conjunctive Query Containment with Safe Negation
and TGD One-Boundedness* (ICDT 2026): "Deciding whether a full-ded `t` is uniformly
one-bounded is EXPTIME-hard". The statement is

```lean
def MainStatement : Prop := DescriptiveComplexity.EXPTIME.Hard (Spec.wellFormed ⊓ Spec.problem)
```

i.e. EXPTIME-hardness, under the library's first-order reductions, of the problem on the
finite structures that are well-formed encodings of dependencies. `MainStatement` is
stated, not proved; everything else is proved without `sorry` and without new axioms.

| Declaration | Content |
|---|---|
| `Language.fullDed`, `Spec.L` | the vocabulary (declared with the library's `fo_language`; `Spec.L` is an abbreviation for it) |
| `Spec.encoding` | the encoding of `Problem.Instance` (computable encoder `Spec.relBool`) |
| `Spec.encoding_size` | `encoding.size = Problem.size` (by `rfl`) |
| `Spec.problem` | the decision problem on structures |
| `Spec.wfSentence`, `Spec.wellFormed` | the first-order well-formedness sentence, and `DecisionProblem.ofSentence wfSentence` |
| `Spec.faithful` | `encoding.Faithful Problem.IsYes (wellFormed ⊓ problem)` |
| `Spec.decoding` | `Decoding L wellFormed Problem.IsYes problem`, with computable decoder `Spec.decode` |

## The vocabulary

Seven relation symbols:

| Symbol | Arity | Meaning |
|---|---|---|
| `lhsAtom x` | 1 | `x` is an atom (occurrence) of the left-hand side |
| `rhsAtom x` | 1 | `x` is an atom (occurrence) of the right-hand side |
| `arg x p` | 2 | `p` is an argument position of the atom `x` |
| `isVar p` | 1 | the argument position `p` holds a variable; otherwise it holds a constant |
| `bitPos b` | 1 | `b` is a bit position |
| `bit x b` | 2 | the name carried by `x` has a `1` at the bit position `b` |
| `lt x y` | 2 | `x` before `y`: among the argument positions of one atom (list order) and among the bit positions (significance) |

## The encoding

For an instance `t`, let `atomList t = t.lhs ++ t.rhs` and let `w` (`Spec.width t`) be the
largest binary length `Nat.size` of a name occurring in `t` (predicate names, indices of
variables, indices of constants; `0` if there is none). The universe (`Spec.Univ t`) is

```
Fin (atomList t).length  ⊕  (Σ k, Fin (arity of the k-th atom))  ⊕  Fin w
   atom occurrences            argument positions                  bit positions
```

and the relations (`Spec.relBool`) are:

* `lhsAtom k` iff `k < t.lhs.length`, `rhsAtom k` iff `k ≥ t.lhs.length`;
* `arg k ⟨k, j⟩` for every argument position `j` of the `k`-th atom;
* `isVar ⟨k, j⟩` iff the `j`-th argument of the `k`-th atom is a variable;
* `bitPos m` for every `m < w`;
* `bit k m` iff bit `m` of the predicate name of the `k`-th atom is `1`;
  `bit ⟨k, j⟩ m` iff bit `m` of the index of the `j`-th argument of the `k`-th atom is `1`;
* `lt ⟨k, j⟩ ⟨k, j'⟩` iff `j < j'`, and `lt m m'` iff `m < m'`.

### Representation of numbers

* **Names are written in binary.** Predicate names and indices of variables and constants
  are natural numbers whose binary length is counted by `Problem.size`. A unary encoding
  (a name `n` as a marked set of `n` elements) violates the no-padding bound `card_le`:
  the instance with one atom `P_{2^k}()` has size `k + 3`. Capping a name by a polynomial
  bound would change the answer, since distinct names above the bound would be merged
  (e.g. two distinct constants, or two predicate names, become equal). So names are written
  in binary over shared bit positions: equality of names is first-order (same bits at
  every bit position), and the decoder recovers the exact names.
* **The bit width** `w` is written in unary, as the number of bit positions. It is the
  largest binary length of a name, so that the most significant bit position is used.
* **Argument indices and arities** are in unary: an atom with `r` arguments has `r`
  argument-position elements, and the index of an argument position is its rank among the
  argument positions of its atom (the number of positions of the same atom before it in
  `lt`). Likewise the significance of a bit position is its rank among the bit positions.

### Atoms: order and multiplicity

Every atom *occurrence* of `t.lhs` and `t.rhs` gets its own element, so that repeated
atoms are represented (each counts in `Problem.size`, and the no-compression bound
`le_card` needs them). An atom occurring in both sides gets one element per side. The
order of the atoms within a side is not represented: there is no `lt` among atoms. This
loses nothing, since `Problem.IsYes` only depends on which atoms belong to each side (the
LHS is a conjunction, the RHS a disjunction, and every definition of `Problem.lean` uses
them through membership only); this is the lemma `Spec.isYes_congr`.

### Size bounds

`Nat.card (Univ t) = #atoms + #argument positions + w`. Each atom of size `s` contributes
at least `1 + (number of arguments)` to `Problem.size`, and `w ≤ Problem.size t`, so
`Nat.card (Univ t) ≤ 2 · (Problem.size t + 1)` (`card_le`, linear). Conversely every name
has binary length at most `w`, so each atom has size at most `(1 + w)(1 + arity)` and
`Problem.size t ≤ (Nat.card (Univ t) + 1)²` (`le_card`). The declared size is exactly
`Problem.size` (`encoding_size` is `rfl`).

## The problem on structures

`Spec.problem` holds on a structure `A` when `∃ t, Represents A t ∧ Problem.IsYes t`.

`Represents A t` reads the dependency off the structure, using only the relations:

* `NumVal x n`: the name carried by `x` is `n`, i.e. for every `k`, bit `k` of `n` is `1`
  iff some bit position `b` of rank `k` (`BitRank b`, the number of bit positions before
  `b` in `lt`) has `bit x b`;
* `TermDen p u`: the argument position `p` denotes the term `u` (`var v` when `isVar p`
  and `p` carries `v`; `const c` when `¬isVar p` and `p` carries `c`);
* `ArgsDen x l`: `x` has exactly `l.length` argument positions, every index `k < l.length`
  is the rank (`ArgRank`) of one of them, and every argument position of rank `k` denotes
  `l[k]`;
* `Denotes x a`: `x` carries the predicate name of `a` and its argument positions denote
  the arguments of `a`;
* `Represents A t`: the atoms of `t.lhs` are exactly the atoms denoted by `lhsAtom`
  elements, and the atoms of `t.rhs` are exactly those denoted by `rhsAtom` elements.

Isomorphism invariance holds because all these notions are defined from the relations and
from cardinalities of definable sets (`Spec.represents_iso`). Denotation is functional
(`Spec.denotes_unique`), so two instances represented by one structure have the same atoms
on each side and the same answer (`Spec.represents_isYes`). The encoding of `t` represents
`t` (`Spec.represents_enc`).

The input restrictions of the problem (the dependency is full, and is a ded) are part of
`Problem.IsYes`, as in `Problem.lean`: a well-formed structure whose dependency is not a
full-ded is a no-instance; they are not part of well-formedness.

## Well-formedness

`wfSentence` is the conjunction of fourteen first-order clauses (its meaning, as a Lean
proposition, is `Spec.WF`, and `Spec.realize_wfSentence` proves the equivalence):

1. every element is an LHS atom, an RHS atom, an argument position (`∃ a, arg a x`) or a
   bit position;
2. – 4. these four kinds are pairwise disjoint;
5. the first component of `arg` is an atom;
6. every argument position belongs to exactly one atom;
7. only argument positions are marked `isVar`;
8. `bit x b` relates an atom or an argument position `x` to a bit position `b`;
9. `lt` relates only bit positions to bit positions and argument positions of one atom to
   each other;
10. – 11. `lt` is irreflexive and transitive;
12. `lt` is total on the bit positions;
13. `lt` is total on the argument positions of each atom;
14. the most significant bit position (if any) holds a `1` of some name.

The encoding of every instance satisfies it (`Spec.wf_enc`). Conversely, a structure
satisfying it has exactly the shape of an encoding: by 12 and 13 the ranks number the bit
positions `0, …, w - 1` and the argument positions of each atom `0, …, r - 1`, and by 14
`w` is the largest binary length of a name. Hence every finite well-formed structure is
isomorphic to the encoding of the instance it decodes to (with its atoms listed in some
order); this converse is a design property that is not stated as a Lean theorem — what is
proved is the `Decoding` below.

## The decoder

`Spec.decode : FinPresentation L → Option Problem.Instance` is computable. It checks the
three conditions it relies on (`decOk`: `lt` is irreflexive, transitive, and total on the
argument positions of each atom, which are clauses 10, 11 and 13 of well-formedness) and
returns `none` if one fails. Otherwise it returns the dependency whose LHS (resp. RHS)
lists, in the order of the elements, the atoms read off the elements marked `lhsAtom`
(resp. `rhsAtom`): the predicate name is `∑ 2^k` over the ranks `k` of the bit positions
set for the element (`Spec.decNum`: the sum runs over the numbers `k ≤ S.card` such that some
bit position of rank `k` is set for the element; every rank is at most `S.card`, so this is
the sum over the set of ranks of the set bit positions, lemma `Spec.decBits_eq`), and the `k`-th argument is the term at the argument position of rank
`k` (a variable when it is marked `isVar`, a constant otherwise, with the index read like
a predicate name).

* `sound`: when the checks pass, the decoded instance is represented by the structure
  (`Spec.represents_dec`), hence `IsYes` of it is equivalent to `problem` on the structure.
* `total`: a well-formed structure passes the checks.

The encoder and the decoder run: the `#guard`s at the end of `Spec.lean` encode an
example dependency (with names up to `123456789`, i.e. 27 bit positions), present it on
`Fin n` (`Spec.present`), and check that decoding gives back exactly the original
instance.

## Changes from the previous statement

The previous statement (in `previous/`) was rejected by the linter of the encoder and the
decoder (`scripts/CodingLint.lean`) for a single flag: `power` in `Spec.decNum`, on `2 ^ k`.
The decoder computed the name carried by an element as `∑ k ∈ ranks.image …, 2 ^ k`, where
`k` ranges over the image of the rank function. The linter does not count such a `k` as a
count, so it could not tell that the exponent is small. (It is in fact at most the number
of elements of the structure, so `2 ^ k` has polynomially many digits.)

The only change is in `Spec.decNum`. The sum now runs over
`(Finset.range (S.card + 1)).filter (fun k => ∃ b, bitPos b ∧ bit x b ∧ rank b = k)`. Here
`k` ranges over a filtered range whose bound is a count, so `2 ^ k` is a fixed base raised to a
count. The new lemma `Spec.decBits_eq` shows that this set equals the earlier image of the
ranks, because every rank is a cardinality of a set of elements and so at most `S.card`. The
proof of `Spec.numVal_dec` is otherwise unchanged. The value the decoder computes is the
same on every structure, not only on well-formed ones. The vocabulary, the encoding, the
problem on structures, the well-formedness sentence and the checks of the decoder (`decOk`)
are all unchanged. No size certificate (`Spec.Bound`) and no recursion on a budget
(`Coding.Budget`) is needed. The decoder has no recursion: it only uses filters,
cardinalities, `List.ofFn`, `List.find?` and sums over finite sets. With this change the
linter reports no flag on the decoder, which is the side that a hardness statement needs
(`scripts/lint-sides` is `dec`).

## Summary of choices

1. Binary names over shared, ordered bit positions; bit width = largest binary length of a
   name (unary, as a set of bit positions); the top bit position must be used.
2. One element per atom occurrence and per argument position; argument order by `lt`;
   no order among atoms (the answer does not depend on it).
3. The variable/constant distinction is a unary mark on argument positions; variables and
   constants share the bit encoding of their indices.
4. `problem` is defined through the representation relation `Represents`, quantifying over
   the represented instance; well-formedness is a separate first-order sentence, and the
   problem on non-well-formed structures plays no role in `MainStatement`, which is about
   `wellFormed ⊓ problem`.
5. Fullness and ded-ness stay in `Problem.IsYes` (no-instances), not in well-formedness.
6. The decoder computes the value of a binary name as a sum of `2 ^ k` over a filtered
   `Finset.range (S.card + 1)`, so every exponent is visibly bounded by the size of the
   structure.
