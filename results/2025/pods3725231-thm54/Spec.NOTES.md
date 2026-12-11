# Notes on `Spec.lean`

`Spec.lean` states Theorem 5.4 of García & Riveros (PODS 2025), "deciding whether
a timed CEA has synchronous resets is PSPACE-complete", with the library
`DescriptiveComplexity`:

```lean
def MainStatement : Prop := DescriptiveComplexity.PSPACE.Complete (Spec.wellFormed ⊓ Spec.problem)
```

The concrete problem (`Problem.Instance`, `Problem.size`, `Problem.IsYes`) is the
one in `Problem.lean` (see `Problem.NOTES.md`). Everything in `Spec.lean` is
proved except `MainStatement`, which is only stated. The only axioms used are
`propext`, `Classical.choice`, `Quot.sound`. The encoder (`encoding.relBool`) and
the decoder (`decoding.dec`) are plain computable definitions.

## The vocabulary `Spec.L`

One relational vocabulary, all symbols of arity 1 or 2:

| symbol | arity | meaning on an encoded timed CEA |
|---|---|---|
| `lt` | 2 | strict linear order laying out the universe |
| `kind k` (`k : Kind`) | 1 | sort of an element: `idx` (index element), `trans` (transition), `pTop`, `pType`, `pAttr`, `pInter`, `pCompl` (predicate nodes `true`, `P_R`, `A ∼ a`, `∩`, complement), `cTop`, `cAtom`, `cAnd`, `cOr` (clock-condition nodes `true`, `z ∼ c`, `∧`, `∨`) |
| `state`, `var`, `clock` | 1 | the index element is a state / variable / clock |
| `init`, `final` | 1 | initial state, final states |
| `src`, `dst` | 2 | `src t q`: transition `t` leaves state `q`; `dst t q`: it enters `q` |
| `label`, `reset` | 2 | `label t x`: `x ∈ L` of `t`; `reset t z`: `z ∈ Z` of `t` |
| `pRoot`, `gRoot` | 2 | root node of the predicate / clock condition of a transition |
| `left`, `right` | 2 | first and second child of a node (complement has only `left`) |
| `aclock` | 2 | clock tested by an atom `z ∼ c` |
| `op c` (`c : Problem.Cmp`) | 1 | comparison `=, <, ≤, ≥, >` of an `A ∼ a` or `z ∼ c` node |
| `neg` | 1 | the data value `a` of an `A ∼ a` node is negative |
| `idBit`, `numBit`, `denBit` | 2 | `idBit n b`: bit `b` of `R` (in `P_R`) or of `A` (in `A ∼ a`) is 1; `numBit n b`: bit `b` of the numerator (its absolute value for data values) is 1; `denBit n b`: bit `b` of the denominator is 1 |

`kind` and `op` are families of symbols indexed by finite types, so that "exactly
one sort" and "exactly one comparison" are finite conjunctions over these types.

## The encoding `Spec.encoding`

`encoding.size` is `Problem.size` (`encoding_size` is `rfl`).

For a well-formed instance `T` (decided by `Problem.Instance.WellFormed`, which
is decidable through `wfB`, see "How the encoder computes" below), the universe
is `Fin (N T)`, ordered by `lt` = the order of `Fin`, and laid out in four
consecutive blocks:

1. **The index block**, positions `0 … |T|` (`K T = |T| + 1` elements, where `|T|`
   is `Problem.size T`). Position `i` is at the same time state `i` (if
   `i < numStates`), variable `i` (if `i < numVars`), clock `i` (if
   `i < numClocks`) and bit position `i`. So `state`, `var`, `clock` are initial
   segments of the block.
2. **The transitions**, one element per entry of the list `T.trans`, in list
   order (duplicates are distinct elements).
3. **The predicate nodes**: for each transition in order, the nodes of its
   predicate in preorder (root first, then the first subterm, then the second).
4. **The clock-condition nodes**, likewise.

The relations then say what the instance says: `src t q` iff `q` is the source
of `t`, `label t x` iff `x ∈ L`, `left n c` iff `c` is the position of the first
child of `n`, `aclock n z` iff `n` tests clock `z`, `idBit n b` iff `b < K T` and
bit `b` of `R` (or `A`) is 1, etc. (`encRel`).

For data that do not describe a timed CEA (`¬ T.WellFormed`: a state, variable or
clock out of range, or a zero denominator), the universe is the same `Fin (N T)`
and every relation is empty; such a structure has no initial state (not even an
order), so it violates `wfSentence`.

### Numbers: unary or binary

* **Unary** (as the size of a marked set): the numbers of states, variables and
  clocks, which `Problem.size` counts in unary. They are the sizes of the marked
  sets `state`, `var`, `clock`. The states, variables and clocks named in
  transitions, in clock conditions, by `init` and by `final` are elements of
  these sets.
* **Binary** (as the set of index elements carrying the 1 bits): event types
  `R`, attribute names `A`, the numerator and denominator of data values `a`
  (with the sign in `neg`), and the numerator and denominator of clock constants
  `c`. `Problem.size` counts these numbers by their bit length, so a unary
  representation would break the polynomial bound `card_le`. Capping them is not
  possible without changing the answer: two distinct event types or attribute
  names above a cap would be merged; data values are compared with event
  attributes, and clock constants are compared with sums of time differences,
  so their exact values matter. The encoder writes them as they are, with no
  capping and no renaming. Every such number has bit length at most `|T|`, so the
  `|T| + 1` index elements are enough bit positions.

### How the encoder computes

The layout above is the same as in the previous statement; only the way the
encoder computes it changed (see "Changes from the previous statement").

* `sz : Instance → ℕ` is `Problem.size`, under a name of `Spec.lean`
  (`sz_eq : sz T = size T` is `rfl`). The index block has `K T = sz T + 1`
  elements.
* Predicates and clock conditions are never traversed by a recursion with two
  recursive calls. Every traversal keeps a list of pending subterms (a stack)
  and handles one node per step, for at most `f` steps (the fuel), which is
  always `sz T`:
  - `pcntL f l`, `gcntL f l`: the number of nodes of the trees of the list `l`;
  - `flatPL B f o l`, `flatGL B f o l`: the nodes of the trees of `l`, in
    preorder, one tree after the other, from position `o`; the position of the
    second child of a binary node at position `p` is `p + 1 + pcntL B [P₁]`
    (resp. `gcntL`), with `B = sz T`;
  - `pwfL f l`: all denominators of the predicates of `l` are nonzero;
    `gwfL nc f l`: all atoms of the clock conditions of `l` test a clock below
    `nc` and have a nonzero denominator.
* The predicate nodes are `pRecs T = flatPL (sz T) (sz T) (pBase T) (T.trans.map pred)`,
  the clock-condition nodes `gRecs T` likewise, and the roots of the predicate
  and of the clock condition of the `j`-th transition are at `pRootPos T j`,
  `gRootPos T j` (the base position plus the number of nodes of the first `j`
  trees).
* Well-formedness is decided by `wfB T` (`wfB_iff : wfB T = true ↔ T.WellFormed`),
  which checks the ranges of states, variables and clocks with bounded
  quantifiers over the finite sets of the instance (`∀ x ∈ τ.labels, x < numVars`
  rather than `τ.labels ⊆ Finset.range numVars`) and the trees with `pwfL`, `gwfL`.

Since every tree has at most `Pred.size` (resp. `ClockCond.size`) nodes, and all
of them together at most `Problem.size T`, the fuel `sz T` always suffices. The
lemmas `pRecs_eq`, `gRecs_eq`, `pRootPos_eq`, `gRootPos_eq` state that the
results are exactly the recursive preorder flattenings `flatPs`, `flatGs` and
offsets `pOff`, `gOff` (which are kept as definitions for the proofs only), on
every instance, well-formed or not.

### Size bounds

`|T| + 1 ≤ N T ≤ 2(|T| + 1)`: the index block has `|T| + 1` elements, and the
transitions and the nodes of all predicates and clock conditions number at most
`Σ_τ |τ| ≤ |T|` (each transition counts at least one per node and one for
itself in `Transition.size`). Both `card_le` and `le_card` are linear.

## The decoder `Spec.decoding` and `decode`

`decode : FinPresentation L → Option Instance`:

1. If `lt` is not a strict linear order, return `none`.
2. Otherwise **relabel** the presentation along `lt` (`canon`): position `k`
   becomes the element of rank `k`. Isomorphic presentations have the same
   relabeled presentation, hence the same decoded instance (`decode_iso`).
3. **Read** the timed CEA off positions (`decodeOrd`): `numStates` = number of
   `state` elements (same for variables and clocks); a state, variable or clock is
   the position of its element; `init` is the position of the first `init`
   element; `final` the positions of the `final` elements; the transitions are the
   `trans` elements in order, each read by `decT` (source and target = position of
   the first `src` / `dst` element, labels and resets = positions of the `label`
   and `reset` elements, predicate and clock condition = the trees below the first
   `pRoot` / `gRoot` element). A tree is read from its root (`decP`, `decG`),
   following the first `left` and `right` child, by a recursion on a budget
   (`decPB`, `decGB`, written with `Coding.Budget.fix`): every node read spends
   one unit, and each tree is read with the budget `S.card`, the number of
   elements of the structure (`Coding.Budget.run … S.card`). If the budget does
   not suffice, the tree is read as `true` (`Pred.top`, `ClockCond.top`). A
   binary number is `Σ 2^b` over the positions `b` of its bits; a data value is
   negated when `neg` holds; the comparison is the first `c` with `op c`.

   On a structure satisfying `wfSentence`, the budget always suffices: the
   elements reached from a root are pairwise distinct (every element is the
   child or root of at most one element, `wfParent`, never both the first and
   the second child, `wfSide`, and children come after their parent, so the
   recursion never comes back to an element), so a tree has at most `S.card`
   nodes. This is an argument on the design, not a Lean theorem; the decoding
   does not depend on it: `decoding.total` holds because `decode` returns
   `some` whenever `lt` is a strict linear order, and on the encoding of a
   well-formed instance the budget is shown to suffice (`decPF_pres`,
   `decGF_pres`: reading a tree of `n` nodes spends exactly `n` units).

On every well-formed instance, `decode` returns the instance itself
(`decode_pres`: `decode (pres T) = some T`).

`decoding.total`: a presentation satisfying `wfSentence` has a strict linear
order `lt`, so `decode` returns `some`.

## The decision problem `Spec.problem`

```
problem A  :⇔  ∃ S : FinPresentation L, A ≅ Fin S.card ∧ ∃ T ∈ decode S, Problem.IsYes T
```

A finite structure is a yes-instance when the timed CEA it represents (read by the
decoder from any presentation of it) is well-formed and has synchronous resets.
Isomorphism invariance holds by construction; since `decode` gives the same
result on all presentations of a structure (`decode_iso`), `problem A` holds iff
`IsYes` holds of the decoded instance of any (equivalently, every) presentation
of `A`. On structures whose `lt` is not a strict linear order, `problem` is false.
`decoding.sound` is exactly this statement on presentations.

## The well-formedness sentence `Spec.wfSentence`

`wellFormed = DecisionProblem.ofSentence wfSentence`, where `wfSentence` is the
conjunction of 16 first-order clauses:

| clause | content |
|---|---|
| `wfIrrefl`, `wfTrans`, `wfTotal` | `lt` is a strict linear order |
| `wfSort`, `wfSortUnique` | every element has exactly one sort `kind k` |
| `wfIndex` | `state`, `var`, `clock` elements are index elements; `init` and `final` elements are states |
| `wfPrefix` | index elements come first in `lt`; `state`, `var`, `clock` are initial segments |
| `wfInit` | exactly one initial state |
| `wfTransFields` | every transition has exactly one `src`, `dst`, `pRoot`, `gRoot` |
| `wfBinary` | sorts of the binary relations: `src`/`dst` go from transitions to states, `label` to variables, `reset` to clocks, `pRoot` to predicate nodes, `gRoot` to clock-condition nodes; `left`/`right` go from a node to a *later* node of the same kind of tree; `aclock` from `z ∼ c` nodes to clocks; bits from the right kinds of nodes to index elements |
| `wfUnary` | `neg` only on `A ∼ a` nodes; `op c` only on `A ∼ a` and `z ∼ c` nodes |
| `wfChildren` | `∩`, `∧`, `∨` nodes have exactly one first and one second child; complements exactly one first child and no second one; leaves no child |
| `wfAtoms` | `A ∼ a` and `z ∼ c` nodes have exactly one comparison and a nonzero denominator (some `denBit`); `z ∼ c` nodes exactly one clock |
| `wfParent` | every element is the child or root of at most one element |
| `wfSide` | no element is both the first and the second child of a node |
| `wfRooted` | every node is a child of a node or a root of a transition |

Together, these clauses say that the structure is the encoding of a well-formed
timed CEA, except for three freedoms that do not affect what it represents: the
index block may be longer than needed, transitions and nodes may be interleaved in
any order compatible with "children after their parent", and a zero data value may
carry `neg`. In particular, the nodes form one tree per predicate and per clock
condition (no sharing, no unreachable node), and a structure satisfying
`wfSentence` decodes to a well-formed timed CEA. That last sentence describes the
design and is not a Lean theorem. What Lean proves about `wfSentence` is that
every encoded well-formed instance satisfies it (`enc_wf`), that no encoded
non-well-formed instance does (`enc_not_wf`), and that it forces `lt` to be a
strict linear order (`isLinB_of_wf`).

All these conditions are first order thanks to the linear order: acyclicity of the
trees follows from "children after their parent", and reachability from a root
follows from "every node has a parent" together with the same condition.

## Faithfulness

`faithful : encoding.Faithful IsYes (wellFormed ⊓ problem)`: for a well-formed
instance, its encoding satisfies `wfSentence` and is isomorphic (by the identity)
to the presentation `pres T` with `decode (pres T) = some T`. For a non-well-formed
instance, `IsYes` is false and the encoding violates `wfSentence`.

## Other choices

* The vocabulary has a global linear order. The order is needed for
  well-formedness to be first order (trees, prefixes, binary place values) and
  for the decoder to be invariant under isomorphism.
* States, variables, clocks and bit positions share the index block instead of
  having blocks of their own. This way the number of a state, variable or clock
  is literally the position of its element.
* The transition list is encoded in order and with duplicates, so the decoder
  recovers it exactly.
* The decoder resolves choices by "first element in the order" (first `src`,
  first `left`, first `op c` in the order `=, <, ≤, ≥, >`, …). On structures
  satisfying `wfSentence` there is exactly one candidate, so these conventions
  only matter on other structures.
* The encoder and decoder were run on a small instance (two transitions with
  nested predicates and clock conditions, with a negative data value) with
  `#eval` during development: `decode (pres T)` returned `T`. This was done
  again for the present version.

## Changes from the previous statement

The previous statement was rejected by the linter of the encoder and of the
decoder (`previous/REPORT.md`). The vocabulary `L`, the problem `problem`, the
clauses of `wfSentence` and `wellFormed` are unchanged (textually identical), as
are the layout of the encoding and the way the decoder reads numbers, sets and
positions. What changed:

* **Decoder** (flags on `decP`, `decG`: two recursive calls on a path). The
  readers of predicates and clock conditions were recursions on a depth bound
  `S.card` with two recursive calls for binary nodes. They are now recursions on
  a budget (`Coding.Budget.fix`), started with the budget `S.card`, which the
  linter accepts (`BUDGET` lines). The previous reader, bounded in depth, could
  take exponential time on structures where nodes are shared; the new one reads
  at most `S.card` nodes per tree. On structures satisfying `wfSentence`, both
  read the same trees (see above), so `wellFormed ⊓ problem` is the same
  problem as before; `problem` itself can differ only on structures that are
  not well-formed. When the budget runs out the reader returns `true`, so that
  `decode` still returns `some` on every presentation whose `lt` is a strict
  linear order.
* **Encoder: recursions over trees** (flags on `pcnt`, `gcnt`, `flatP`, `flatG`,
  `flatPs`, `flatGs`, `pwfB`, `gwfB`, `Problem.ClockCond.clocks`). These are
  replaced in the encoder by the stack-based `pcntL`, `gcntL`, `flatPL`,
  `flatGL`, `pwfL`, `gwfL` described above, each a structural recursion on the
  fuel with one recursive call per path, whose fuel is the count `sz T`. The
  recursive definitions are kept for the proofs, and the encoder's results are
  proved equal to them.
* **Encoder: `Finset.range T.numVars`, `Finset.range T.numClocks`** (iteration
  bounds that are not counts, in the derived decidability instance of
  `Instance.WellFormed`). The instance is now `decidable_of_iff` with `wfB`, which
  quantifies over the elements of `τ.labels`, `τ.resets` and `T.final` instead.
* **Encoder: `Problem.Pred.size`, `Problem.ClockCond.size`** (two recursive
  calls). The encoder uses the size of the instance for the length of the
  index block. When the linter meets a definition of the task applied to
  arguments, it first summarizes the body of that definition, and does so for
  `Problem.size` as well, although it then treats `Problem.size T` as a count
  and its rules say that its definition is not traversed. The body of
  `Problem.size` calls `Pred.size` and `ClockCond.size`, which were flagged.
  The encoder therefore refers to the size through `sz`, defined as
  `Problem.size` itself (not applied), whose value the linter reads as
  `Problem.size T`, a count, without traversing it. This is a renaming:
  `sz T = Problem.size T` holds by `rfl`, and the size is what the encoder
  computed before.
* No size certificate (`Spec.Bound`) is needed: every fuel and budget is
  `sz T` or `S.card`.
* `Spec.lean` imports `Coding`.
