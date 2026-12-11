# Notes on `Spec.lean`

`Spec.lean` states Theorem 2 of Marcinkowski and Ostropolski-Nalewaja (the problem
`Φ_s ≤∀^nt φ_b`, for a Boolean UCQ `Φ_s` and a Boolean CQ `φ_b`, is undecidable). It is stated
as co-RE-hardness of the problem on well-formed finite structures:

    def MainStatement : Prop := DescriptiveComplexity.coRE.Hard (Spec.wellFormed ⊓ Spec.problem)

The concrete problem (`Problem.Instance`, `Problem.size`, `Problem.IsYes`) is the one of
`Problem.lean`, used unchanged. `MainStatement` is neither proved nor assumed. Everything else
is proved, with no `sorry` and no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

## Declarations

| Declaration | Content |
|---|---|
| `Spec.L` | The vocabulary `Language.bagUcq`, declared with the library's `fo_language` (relational). |
| `Spec.Holds`, `Spec.problem` | The semantics on structures, and the bundled `DecisionProblem L`. |
| `Spec.wfSentence`, `Spec.wellFormed` | The well-formedness sentence, and `DecisionProblem.ofSentence wfSentence`. |
| `Spec.encRel`, `Spec.encoding` | The encoder (a plain computable `def`) and the bundled `Encoding L Problem.Instance`. |
| `Spec.encoding_size` | `encoding.size = Problem.size` (by `rfl`). |
| `Spec.faithful` | `encoding.Faithful Problem.IsYes (wellFormed ⊓ problem)`. |
| `Spec.decode`, `Spec.decoding` | The decoder (a plain computable `def`) and the bundled `Decoding L wellFormed Problem.IsYes problem`. |

## The vocabulary

| Symbol | Arity | Meaning on an encoded instance |
|---|---|---|
| `small(q)` | 1 | `q` is a disjunct of `Φ_s` |
| `big(q)` | 1 | `q` is the CQ `φ_b` |
| `atom(a, q)` | 2 | `a` is an atom (occurrence) of the CQ `q` |
| `pos(p)` | 1 | `p` is a position |
| `lt(p, p')` | 2 | position `p` comes before position `p'` (a strict linear order on positions) |
| `relBit(a, p)` | 2 | the bit of rank `p` of the relation name of `a` is 1 |
| `var(a, p)` | 2 | the argument of index `p` of `a` is a variable |
| `cnst(a, p)` | 2 | the argument of index `p` of `a` is a constant of `Σ` |
| `mars(a, p)` | 2 | the argument of index `p` of `a` is `♂` |
| `venus(a, p)` | 2 | the argument of index `p` of `a` is `♀` |
| `argBit(a, p, b)` | 3 | the bit of rank `b` of the name (index) of the argument of index `p` of `a` is 1 |

The *rank* of a position is the number of positions below it in `lt`. A position is used both
as an argument index (the argument of index `j` of an atom is the one at the position of rank
`j`) and as a bit index (bit `j` of a name is the one at the position of rank `j`).

## The encoding

For an instance `I = (Φ_s, φ_b)` with `k` disjuncts, the universe `Spec.Univ I` is

    Option (Fin k) ⊕ (Σ c : Option (Fin k), Fin (cqOf I c).length) ⊕ Fin (size I)

* **CQ elements**, `Option (Fin k)`: `some i` is the `i`-th disjunct of `Φ_s` (marked `small`),
  `none` is `φ_b` (marked `big`).
* **Atom elements**, one per atom *occurrence*: the pair `⟨c, j⟩` is the `j`-th atom of the
  CQ `c`, attached to it by `atom`. An atom that occurs twice in a CQ gives two elements. A CQ
  that occurs twice in `Φ_s` gives two CQ elements, so that the sum defining `Φ_s ➋ D` counts it
  twice, as in `Problem.UCQ.eval`.
* **Positions**, `Fin (size I)`, ordered by `lt` as the natural numbers.

The atom `P_r(t_0, …, t_{m-1})` at the atom element `a` is written as follows:

* `relBit(a, p_j)` holds iff bit `j` of `r` is 1, where `p_j` is the position of rank `j`;
* for each `j < m`, exactly one of `var(a, p_j)`, `cnst(a, p_j)`, `mars(a, p_j)`,
  `venus(a, p_j)` holds, according to `t_j`; none of them holds for `j ≥ m`;
* if `t_j` is `var x` or `cnst c`, `argBit(a, p_j, p_b)` holds iff bit `b` of `x` (or `c`)
  is 1. Variables and constants of `Σ` share the relation `argBit`, and the kind relations tell
  them apart.

### Choices about numbers

* **Names are written in binary.** Names of relations, variables and constants of `Σ` are
  natural numbers, and `Problem.size` charges `bitLength n` for a name `n`. Writing names in
  unary (one element per unit) would break `card_le`: one atom with a relation name `2 ^ m` has
  size about `m`, but would need `2 ^ m` elements. Capping names would merge distinct names and
  change the answer, so the cap allowed by the task does not apply. Any representation of
  names that is not size-proportional to their bit length breaks `le_card` instead: a
  representation that only records which names are equal has a constant number of elements for
  one atom with name `2 ^ m`, while its size grows with `m`. So names are written in binary,
  over the positions.
* **Argument indices are unary**: the argument of index `j` sits at the `j`-th position. The
  arity of an atom is the number of positions that carry an argument.
* **Number of positions.** The encoder uses exactly `size I` positions. This bound is enough
  for every name and every arity of the instance: `Nat.size n ≤ bitLength n ≤ size I` for
  each name `n`, and an atom has at most `size I` arguments. This number of positions also
  makes the size bounds immediate.

### Size bounds

`|Univ I| = (k + 1) + (number of atom occurrences) + size I`. Since each CQ has size at least
`1 + its number of atoms`, `(k + 1) + (number of atom occurrences) ≤ size I`. Hence

    size I ≤ |Univ I| ≤ 2 · size I,

which gives `le_card` (constant 1, degree 1) and `card_le` (constant 2, degree 1) through
`Encoding.linear_bound`.

## The problem on structures (`Spec.Holds`)

`Holds A` reads an instance off an arbitrary structure `A`. All quantities are defined
canonically, with `Nat.card` and `finsum`, so that `Holds` is isomorphism-invariant by
transport and makes sense on every structure, not just on encodings:

* `rank p` = the number of positions `p'` with `lt(p', p)`;
* the value of a set `B` of positions is `Σ_{p ∈ B, pos(p)} 2 ^ rank p`;
* the relation name of an atom element `a` is the value of `{p | relBit(a, p)}`;
* the arity of `a` is the number of positions `p` with an argument kind at `(a, p)`;
* the argument of index `j` of `a` is read at the positions of rank `j`. It is `var x` if one of
  them has `var(a, ·)`, otherwise `cnst x` if one has `cnst(a, ·)`, otherwise `♂` if one has
  `mars(a, ·)`, and `♀` otherwise. Here `x` is the value of the set of `b` such that
  `argBit(a, p, b)` for a position `p` of rank `j`. On well-formed structures the kinds are
  exclusive, and these defaults never matter;
* the atoms of a CQ element `q` form the set of atoms read at the elements `a` with
  `atom(a, q)`. A CQ is a conjunction, so it is determined by this set, and the number of
  homomorphisms (`Spec.setEval`, which equals `Problem.CQ.eval` on the atoms of a list,
  `Spec.setEval_list`) depends only on it.

`Holds A` states:

1. there is exactly one `big` element `b`;
2. there is at least one `small` element (`Φ_s` has at least one disjunct, as `IsYes`
   requires);
3. every relation name is used with a single arity among the atoms of the CQ elements (the
   `Instance.WellFormed` condition of `IsYes`);
4. for every finite non-trivial structure `D : Problem.Str`, the sum over the `small` elements
   `q` of `setEval D (atoms of q)` is at most `setEval D (atoms of b)`.

The databases `D` are the ones of `Problem.lean` (`Problem.Str`, `Problem.Str.NonTrivial`), so
the quantification over structures in `≤∀^nt` is literally the concrete one.

`Spec.holds_iff_of_list` relates `Holds A` to `IsYes I`. It applies when the `small` elements of
`A` are listed without repetition, the CQ elements carry the atom sets of the CQs of `I`, and
`b` is the unique `big` element. Both `faithful` and the decoder go through it.

## Well-formedness (`Spec.wfSentence`)

The sentence is the conjunction of:

* `wfKinds`: every element is exactly one of `small`, `big`, `pos`, or an atom (an element `a`
  with some `atom(a, q)`);
* `wfBig`: there is exactly one `big` element;
* `wfAtom`: every atom is attached to exactly one element, which is `small` or `big`;
* `wfOrder`: `lt` relates positions only, and is a strict linear order on them;
* `wfLinks`: `relBit` and the four kind relations go from an atom to a position;
* `wfOneKind`: an argument has at most one kind;
* `wfPrefix`: the argument indices of an atom form an initial segment of the positions;
* `wfArgBit`: `argBit(a, p, b)` requires the argument at `p` to be a variable or a constant of
  `Σ`, and `b` to be a position.

`Spec.realize_wfSentence` states the same conditions as a Lean proposition (`Spec.WF`). Every
encoding satisfies them (`Spec.wf_enc`). The conditions describe the layout of an encoding,
except for the number of positions: being exactly `size I` is not first-order, so it is not
required, and a well-formed structure may have any number of positions (every name and arity
it writes fits in them by construction). That every finite well-formed structure is isomorphic
to such a layout is the intent of the conditions; it is not proved in Lean, and nothing relies
on it: the decoder is sound on every structure it accepts. Empty CQs (CQ elements with no
atom) and an empty `Φ_s` (no `small` element) are well-formed. The latter is a no-instance, as
in `Problem.IsYes`.

The order `lt` is part of the vocabulary. `coRE.Hard` is the library's cofinal hardness, under
relativized ordered first-order reductions (`≤ʳᶠᵒ[≤]`), which have a linear order of the source
available.

## Faithfulness

`Spec.faithful`: for every instance `I`, `IsYes I ↔ wellFormed (enc I) ∧ problem (enc I)`. It
holds for all instances, including those with an empty `Φ_s` or with a relation name used with
two arities. Those are no-instances on both sides, and their encodings are still well-formed.

## The decoder

`Spec.decode S`, for a presentation `S` (universe `Fin n`, `Bool`-valued relations), computes
the reading of `Holds` with `Finset` counts and sums in place of `Nat.card` and `finsum`:

* it returns `none` unless exactly one element is `big`;
* otherwise it returns the instance whose `Φ_s` lists, in increasing order of the elements, the
  CQs of the `small` elements, and whose `φ_b` is the CQ of the `big` element. Each CQ lists the
  atoms read at its atom elements, in increasing order.

The decoded names are the binary values read from the structure, so on a presentation of an
encoding the decoder returns the encoded instance itself. On other presentations of the same
structure it returns it up to the order of the disjuncts and of the atoms. Both are checked by
evaluation on a sample instance (the `#guard`s at the end of `Spec.lean`, which present the
encoding along the natural listing of its elements and along the reversed one). Soundness (`decode_sound`) holds for *every* presentation on
which the decoder returns an instance, well-formed or not. Totality (`decode_total`) uses only
the `wfBig` part of well-formedness.

## Computability

The encoder `Spec.encRel` (the `relBool` of `Spec.encoding`) and the decoder `Spec.decode` are
plain `def`s. `scripts/CheckSpec.lean` compiles them as such.
