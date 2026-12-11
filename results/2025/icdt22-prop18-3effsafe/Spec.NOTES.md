# Notes on `Spec.lean`

`Spec.lean` restates the problem of `Problem.lean` on finite structures, using the
DescriptiveComplexity library. The problem asks whether an RA expression with
external predicates is effectively safe. The file then states Proposition 18,
item 3 (for effective safety) of Guagliardo et al., ICDT 2025, as
`MainStatement`. Only `MainStatement` is left unproved. Everything else is
proved, without `sorry` and without axioms beyond `propext`, `Classical.choice`
and `Quot.sound`.

## Declarations

| Lean | Role |
|---|---|
| `Spec.L` | the vocabulary (relational) |
| `Spec.encoding` | `Encoding L Problem.Instance`, with `encoding.size = Problem.size` (`encoding_size`, by `rfl`) |
| `Spec.problem` | the problem on finite structures |
| `Spec.wfSentence`, `Spec.wellFormed` | the first-order well-formedness sentence and `DecisionProblem.ofSentence wfSentence` |
| `Spec.faithful` | `encoding.Faithful Problem.IsYes (wellFormed ⊓ problem)` |
| `Spec.decoding` | `Decoding L wellFormed Problem.IsYes problem` |
| `MainStatement` | `coRE.Hard (Spec.wellFormed ⊓ Spec.problem)`, exactly as prescribed |

## The encoding

### Step 1: the tree of an instance (`instT`)

An instance first becomes a finite ordered tree. Each node has a label (`Lbl`)
and a natural-number value. The value is `0` except at `num` leaves, which hold
the numbers of the instance.

| Node | Children, in order |
|---|---|
| `root` | `dbl` (database schema), `accl` (access schema), the expression |
| `dbl` | one `num` leaf per arity of `R₀, R₁, …` |
| `accl` | one `xp` node per declaration of `L₀, L₁, …` |
| `xp` | `num` (the arity `ar(L)`), `ptl` |
| `ptl` | one `pt` node per entry of the list `E(L)`, in list order |
| `pt` | `setl` (the set `I`), `setl` (the set `O`) |
| `setl` | one `num` leaf per element of the finite set, in strictly increasing order |
| `rel` / `ext` | `num` (the predicate index) |
| `cnst` | `numl` (the constant tuple) |
| `union` / `diff` / `prod` | the two operand expressions |
| `sel` | `num` (`i`), `num` (`j`), the argument expression |
| `proj` | `numl` (the list `s`), the argument expression |
| `numl` | one `num` leaf per entry, in list order (repetitions kept) |
| `num` | none |

Some choices made here:

* **Lists keep their order and their repetitions.** This applies to the
  database schema, the access schema, the list `E(L)`, constant tuples and
  projection lists. The encoding is therefore injective, and no normalization
  is applied.
* **Finite sets of positions are listed in increasing order.** This is
  `Finset.sort`. It is the only canonical listing, and the well-formedness
  sentence requires it.
* **The trivial pattern is not encoded.** `allPatterns` adds `[ar(L)]⇝∅` to
  every declaration, so only the declared list `E(L)` is encoded.
* **Ill-formed instances are encoded like all others.** This covers predicate
  indices out of range, operands of different arities, selection or
  projection indices out of range, and patterns that are not `ar(L)`-ary.
  They are no-instances because `Problem.IsYes` says so. The encoding does not
  filter them out.

### Step 2: the structure (`encoding`)

Let `T` be the number of nodes of `instT x`. Let `B` be the largest binary
length (`Nat.size`) of a value of the tree, which is `0` when all values are
`0`. The universe is `Fin (T + B)`.

* **Elements `0, …, T − 1` are the nodes, in preorder.**
  * `Rel.lab l` (unary, one symbol per label) marks the nodes labelled `l`.
  * `Rel.par x y` says that node `x` is the parent of node `y`.
* **Elements `T, …, T + B − 1` are bit positions.**
  * They are marked by `Rel.pos`.
  * Position `T + b` stands for the place value `2 ^ b`.
  * `Rel.bit y p` says that bit `p − T` of the value of node `y` is `1`.
* **`Rel.lt` is the order of `Fin (T + B)`.**

**All numbers are written in binary.** This covers database arities,
external-predicate arities, positions in access patterns, predicate indices,
constants, selection indices and projection indices. `Problem.size` counts the
binary length `bitLen` of each of them.

A unary encoding (a marked set) violates `card_le` for every one of these
numbers. Capping does not help either. Take the only numbers whose cap would
keep the answer: predicate indices `r ≥ |S|`, which could all be replaced by
`|S|`. Capping still violates `le_card`. The instance `rel (2 ^ k)` over an
empty schema has size about `k`. A capped encoding of it would have a universe
of constant size. The other numbers cannot be capped polynomially at all:

* constants are values;
* arities are arbitrary numbers;
* selection, projection and pattern positions range up to such arities.

So the binary representation is forced by the declared size.

The relations are computed by `encRel`, a plain computable `def`. It reads
the preorder layout with `look`. The `#guard`s at the end of the file run the
encoder and the decoder. The encoder is unchanged from the previous statement.
The decoder does not call `encRel`, `look`, `RTree.size`, `RTree.mb` or
`exprT`. It computes the same relations another way (see "The decoder").

### Size bounds

`encoding.size` is `Problem.size` itself. The bounds go through a weight
`wt`, the sum of `bitLen` of all values of the tree, with `bitLen 0 = 1` for
non-`num` nodes.

* `Problem.size x ≤ wt (instT x) ≤ 3 · Problem.size x + 3`. Each node of the
  tree is paid for by an operator symbol or a binary length counted in
  `Problem.size`. For example:
  * a `pt` node is paid by the `1` of `AccessPattern.size`;
  * an `xp` node and its `ptl` node are paid by `bitLen ar(L) ≥ 1`;
  * `rel` and `cnst` nodes are paid by the `1` of `Expr.size`.
* `card_le`: `T + B ≤ 2 · wt ≤ 6 · (Problem.size x + 1)`. This is linear.
* `le_card`: `Problem.size x ≤ wt ≤ T · (B + 1) ≤ (T + B + 1) ^ 2`.

## The problem on structures

`problem` holds on a structure `A` when, for some instance `j`, `A` is
isomorphic to `encoding.Univ j` and `Problem.IsYes j` holds.

* **Why the problem is read through the encoding.** Effective safety
  quantifies over oracle machines, computable interpretations of the external
  predicates and databases. It is therefore defined on concrete instances
  (`Problem.lean`), and the structure is read back to an instance through the
  encoding.
* **Isomorphism invariance.** It holds by construction: compose the
  isomorphisms.
* **Structures that encode no instance are no-instances.** `problem` needs no
  separate junk convention.
* **Encodings are rigid.** Isomorphic encoded structures come from the same
  instance (`enc_iso_eq`). An isomorphism preserves `lt`, so it is the
  identity of `Fin (T + B)`, and the instance can be read back from the
  relations (`rawDecode_enc`, which gives `some x` on the encoding of `x`). On encoded structures, `problem` is therefore
  exactly `IsYes` (`problem_enc`).
* **The restriction by `wellFormed` does not change the problem.** `problem`
  already holds only on structures isomorphic to encodings. Since every
  encoding is well formed, `wellFormed ⊓ problem` and `problem` agree on all
  structures. The meaning of `MainStatement` therefore does not depend on how
  tight `wfSentence` is.

## The well-formedness sentence

`wfSentence` is the conjunction of ten first-order sentences, written with
the library's `fo%` syntax. `WFProp` gives their meaning
(`realize_wfSentence`):

1. `ordS`: `lt` is a strict linear order.
2. `partS`: every element is either a bit position or carries a label.
   Positions carry no label, and no element carries two labels.
3. `tokS`: nodes come before positions.
4. `bitS`: bits go from `num` nodes to positions. Other nodes therefore have
   value `0`.
5. `canonS`: the last position is set in some value. The number of positions
   is then the largest binary length of a value, as in the encoding.
6. `parS`: parent pointers go from a node to a later node. This makes the
   parent relation acyclic.
7. `rootS`: a node is labelled `root` exactly when it has no parent, and a
   `root` node is the first element.
8. `uniqS`: every node has at most one parent.
9. `nestS`: if `x` is the parent of `y` and `x < z < y`, then the parent of
   `z` is not before `x`. Parent arcs do not cross. Together with 6 and 7,
   this says that the nodes are laid out in preorder, with children in the
   order of the universe.
10. `kidsS`: the children of every node have the shape that its label
    prescribes (`spec`, the table above):
    * exactly one, two or three children with given labels or the class of
      expression labels, in this order;
    * any number of children of one label;
    * for `setl`, any number of `num` children with strictly increasing
      values. Values are compared bit by bit: at the highest position where
      the bits differ, the larger value has a `1`.

**Soundness is proved.** Every encoded structure satisfies the sentence
(`wf_enc`). This is the half that `faithful` needs.

**Exactness is by design but not proved.** The sentence is meant to cut out
exactly the structures isomorphic to encodings, and the conditions above are
chosen for that:

* 1–3 give the two blocks;
* 6–9 give a preorder tree rooted at the first element;
* 10 gives the grammar of instances and the canonical order of sets;
* 4–5 give binary values with the canonical number of positions.

The converse direction, that every finite structure satisfying the sentence
is isomorphic to an encoding, is not proved in Lean. As explained above,
neither `problem` nor `MainStatement` depends on it.

## The decoder

`decoding.dec` is `decode`, a computable function on presented structures
(`FinPresentation L`). It runs in four steps.

1. **Rank.** Rank every element by the number of elements `lt`-below it. If
   the ranks are not a permutation, the structure encodes no instance.
2. **Relabel.** Relabel the presentation by the inverse permutation. The
   inverse is tabulated once in an array.
3. **Read an instance off it** (`rawDecode`, an `Option Instance`). Let `n` be
   the cardinality of the presentation.
   * The number of nodes `tokCount` is the number of non-positions.
   * The label of a node is its unique label.
   * The value of a node is read in binary from its bits (`binVal`, structural
     recursion on the number of positions).
   * The parent of a node `a` is the first `b < a` with `par b a`. The search
     runs over `List.range n` with the test `b < a`, so its bound is the
     cardinality.
   * The tree is rebuilt from the parent pointers (`rebuildB`). This is a
     `Coding.Budget.fix` recursion. Each call reads the cell of a node and maps
     the recursion over the positions whose parent is that node
     (`List.mapM rec`). It is started with `Budget.run … tokCount`, one unit
     per node.
   * The instance is read off the tree (`ofInstB`). The expression is read by
     `ofExprB`, a `Budget.fix` recursion with two calls for `∪`, `−` and `×`.
     It is started with the budget `tokCount`. The lists of numbers, the
     access schema and the access patterns are read by plain maps (`ofNums`,
     `ofXp`, `ofPat`).

   Either budget may run out on a structure that is not an encoding. Then
   `rawDecode` returns `none`.
4. **Verify** (`checkInstB`). Check that the encoding of the instance is the
   relabelled presentation, in size and in every relation. The encoding is
   recomputed without the encoder's recursions.
   * `instTB x n` builds the tree of the instance. Its expression part comes
     from `exprTB`, a `Budget.fix` recursion with the budget `n`.
   * `cellsOf x n` lays the tree out in preorder (`layB`, a `Budget.fix`
     recursion with the budget `3 · n`). The recursion mirrors `look`/`lookL`
     on the argument type `(RTree × ℕ) ⊕ (List RTree × ℕ)`, so it is a single
     recursion, not a mutual one. Each node becomes an `RCell` holding its
     label, its value, and its distance back to its parent (`0` at the root),
     in place of the parent's position. A distance does not depend on where
     the subtree is placed. The distance passed to the next sibling is
     `min (d + r.length) n`, where `r` is the layout of the previous sibling.
     It is capped by the cardinality. The cap never applies when the tree has
     at most `n` nodes.
   * `T` is the length of the layout, `B` is `maxBits` (the largest
     `Nat.size` of a value, a `foldr max`), and the relations are `encRelL`.
     The cell at position `y` is `cellAt`: the parent `y − dist`, or none at
     distance `0`.
   * The instance is accepted when `T + B = n` and `relAgree` holds between
     `encRelL` and the relabelled presentation.

**Correctness of the budgeted computations.** It is proved in full:

* `checkInstB S g i = checkInst S g i` for every instance (`checkInstB_eq`).
  Here `checkInst` is the reference check with the encoder's `N` and `encRel`.
  `exprTB` succeeds exactly when its budget covers the operators of the
  expression (`exprTB_spec`). `layB` succeeds exactly when its budget covers
  three units per node (`lay_spec`). It then returns the true length and the
  true `maxBits`, and the true cells whenever the tree has at most `n` nodes.
  When a budget runs out, the tree has more than `n` nodes, so `N i ≠ n` and
  `checkInst` rejects too.
* `rawDecode` returns `some x` on the encoding of `x` (`rawDecode_enc`).
  `rebuild_at` shows that `rebuildB` spends one unit per node and rebuilds
  every subtree. `ofExpr_exprT` does the same for `ofExprB`, whose number of
  calls is the number of operators (`opCount`). That number is at most the
  number of tree nodes.

If all checks pass, `decode` returns the instance, whose encoding is then
isomorphic to the presented structure (`canonDecode_iso`). Otherwise it returns
`junk`, the expression `R₀` over an empty database schema. This is a
no-instance (`junk_not_yes`), because the expression is not well formed. Any
presentation of an encoded structure passes the checks and decodes to its own
instance (`canonDecode_of_iso`). Hence:

* **Soundness.** It is `decode_sound`. When decoding fails, the structure
  encodes no instance, so `problem` is false on it, and `junk` is a
  no-instance.
* **Totality.** It is immediate, because `decode` always returns `some`.

**Polynomial time, as the linter sees it.** `scripts/check.sh` lints the
decoder (`scripts/lint-sides` is `dec`) and reports no flag on it.

* The four recursions `rebuildB`, `ofExprB`, `exprTB` and `layB` are written
  with `Coding.Budget.fix`. Their budgets are counts: `tokCount` (a length)
  and the cardinality `S.card`, the latter for `exprTB` and, times 3, for
  `layB`.
* `binVal` is an accepted structural recursion.
* Every iteration bound (`List.range n`, `List.range T`, the `Fin n`
  quantifiers of `relAgree`) is a count.
* No `Spec.Bound` certificate is needed.
* The decoder does not apply `Problem.size`. Its budgets come from the
  cardinality of the presented structure instead.

The `#guard`s at the end of `Spec.lean` check three things:

* the decoder recovers a sample instance from its encoding (same size, same
  nodes);
* the empty three-element structure decodes to `junk`;
* some relations of the encoder have the expected values.

## Changes from the previous statement

The previous statement was rejected because its decoder was flagged by the
linter: well-founded recursion in `RTree.size` and `RTree.mb`, mutual
recursion in `look`/`lookL`, two recursive calls in `exprT` and `ofExpr`,
the result of `rebuild` used under `List.map`, and a non-count bound in
`readPar` (`List.range a`).

**Unchanged:** the vocabulary `L`, the encoding (`instT`, `encRel`, `encoding`,
`encoding_size`), the problem `problem`, the sentence `wfSentence` and
`wellFormed`, `faithful`, and `MainStatement`.

**Changed: only the decoder.**

* `readPar` searches `List.range n` with the test `b < a`, not `List.range a`.
* `rebuild` (fuel-bounded, mapped over children) was replaced by `rebuildB`
  on a budget.
* `ofExpr`/`ofInst` were replaced by `ofExprB`/`ofInstB` on a budget.
  `rawDecode` now returns an `Option`.
* The verification step no longer calls the encoder's `N` and `encRel`, which
  go through `RTree.size`, `RTree.mb`, `look`/`lookL` and `exprT`. It uses
  `checkInstB`, built from `exprTB`, `layB`, `maxBits` and `encRelL`, and
  proved equal to the old check `checkInst`.
* `Spec.lean` now imports `Coding`.
