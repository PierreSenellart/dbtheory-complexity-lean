# Notes on `Spec.lean`

`Spec.lean` states Proposition 15 of Hanisch & Krötzsch (ICDT 2026) for the problem of
`Problem.lean`. The problem asks whether `F ⊨ G` holds for filter formulas over the predicates
`x = y + z`, `x = y · z` and `x = n` (`n ∈ ℕ`). The statement is

```lean
def MainStatement : Prop := DescriptiveComplexity.coRE.Hard (Spec.wellFormed ⊓ Spec.problem)
```

It is not proved and not assumed. Everything else is proved without `sorry` and without new
axioms: the size bounds of the encoding, `encoding_size`, `faithful`, and the soundness and
totality of `decoding`. `scripts/check.sh` prints `CHECK PASSED`.

## Vocabulary `Spec.L` (= `Language.filterEntailment`, prefix `fe`)

| Symbol | Arity | Meaning |
|---|---|---|
| `lt` | 2 | strict linear order of the universe (it orders the bit positions) |
| `pos` | 1 | the element is a bit position |
| `isAdd`, `isMul`, `isEq` | 1 | the node is an atom `i ≈ j + l`, `i ≈ j · l`, `i ≈ n` |
| `isTop`, `isBot` | 1 | the node is `⊤`, `⊥` |
| `isAnd`, `isOr` | 1 | the node is `∧`, `∨` |
| `left`, `right` | 2 | first / second operand of a connective node |
| `rootF`, `rootG` | 1 | root node of `F` / of `G` |
| `kBit` | 1 | binary digit `1` of the arity `k` at this position |
| `bit1`, `bit2`, `bit3` | 2 | binary digit `1` of the 1st / 2nd / 3rd marker of an atom node at a position |
| `cBit` | 2 | binary digit `1` of the constant `n` of an atom `i ≈ n` at a position |

The eight unary "kind" predicates (`pos` and the seven node kinds) are collected as
`Kind`/`kindSym`. The atom `i ≈ n` has one marker, `i`, written with `bit1`, and its constant
`n` is written with `cBit`. The atoms `i ≈ j + l` and `i ≈ j · l` write `i, j, l` with
`bit1, bit2, bit3`.

## Numbers: binary, on ordered positions

The number written by a set `R` of positions is `Σ_{p ∈ R} 2^{rank p}`. Here `rank p` is the
number of positions before `p` in `lt` (`numOf`, `rank`). This applies to the arity `k` (the set
`kBit`), to every marker (`bit1/2/3` at the atom node) and to every constant `n` (`cBit`).

**Why not unary, and why not capped.** `Problem.size` counts each of these numbers by its
binary length (`bitLength`). A unary encoding (a marked set of `m` elements for the number `m`)
would therefore break `card_le`. One example is the instance `k = 2^s` with `F = G = ⊤`, whose
size is about `s`. The task allows a cap only when it is polynomial in the size and leaves the
answer unchanged. None of the three kinds of numbers allows that:

* **constants `n`** carry arithmetic meaning. With `F = (1 ≈ 2^s) ∧ (2 ≈ 2^s)` and
  `G = (1 ≈ 2 + 3)`, changing the value of `2^s` changes which tuples satisfy `F`. In general
  any cap `B` merges all constants above `B`.
* **markers** matter through their identity (which positions they denote) and through the
  check `1 ≤ m ≤ k`. Markers can be as large as `k`, which is exponential in the size, and
  capping two different large markers merges them. For example, take
  `k = 2^s + 1`, `F = (2^s ≈ 0) ∧ (2^s + 1 ≈ 1)` and `G = ⊥`: `F` is satisfiable, but after
  merging the two markers it is not, so the answer changes.
* **the arity `k`** must stay at least every marker, so it cannot be capped by a polynomial
  either.

So all numbers are written in binary, as in the library's `BinarySubsetSum` encoding.

## Encoding (`encoding`, encoder `encRel`)

For an instance `x = ⟨k, F, G⟩`, the universe is `U x = NodeOf x ⊕ Fin (size x + 1)`:

* **Nodes.** There is one element per node of `F` and per node of `G`. A node is addressed by
  `(b, r)`, where `b = false` stands for `F` and `b = true` for `G`. `r` is the path from the
  root as a list of directions (`false` = first operand, `true` = second), stored *reversed*,
  so the operands of `(b, r)` are `(b, false :: r)` and `(b, true :: r)`. `subOf x (b, r)` is
  the subformula at that address, and `NodeOf x` is the subtype of valid addresses. Its
  `Fintype` instance enumerates the addresses with `paths`.
* **Positions.** There are `size x + 1` bit positions `0, …, size x`. Every number of the
  instance has binary length at most `size x`, so it fits.
* **Order `lt`.** All nodes come before all positions. Positions are ordered by value, so
  the rank of position `p` is `p`. Nodes are ordered by an injective key
  (`key (b, r) = 2·code r + b`, with `code` reading `1 c_m … c_1` in binary). Under this key
  an operand comes after its connective.
* **Kinds.** The kind of a node is the head constructor of its subformula (`formulaKind`).
  Positions have kind `pos`.
* `left`/`right` link `(b, r)` to `(b, false :: r)` / `(b, true :: r)`. `rootF`/`rootG` mark
  `(false, [])` / `(true, [])`. `kBit` marks the 1-bits of `k`. `bit1/2/3`/`cBit` mark the 1-bits
  of the markers and constant of each atom node; they are absent for a marker or constant the
  atom lacks, which `FilterAtom.m2/m3/cst` set to `0`.

`encoding.size = Problem.size` (`encoding_size`, by `rfl`). The size bounds are linear. The
universe has at most `size x` nodes plus `size x + 1` positions, so `card ≤ 2·(size + 1)`.
It always has more than `size x` elements, so `size ≤ card + 1`.

The encoder is a plain computable `def`, checked by `scripts/CheckSpec.lean`.

## Semantics (`problem`, predicate `Accepts`)

`Accepts A` holds when there are a root `rf` of `F` and a root `rg` of `G` such that, with
`k := kVal A` (the number written by `kBit`) and `N := Nat.card A`:

* `0 < k`;
* `inRange k N rf` and `inRange k N rg`: every marker of an atom node in the trees lies in
  `{1, …, k}` (`Problem.MarkerOk`);
* for every `c : Fin k → Const`, `eval k c N rf → eval k c N rg`.

This mirrors `Problem.IsYes` clause for clause. `eval` follows `Problem.Formula.Holds`. An
atom node is evaluated with **the filter atom of `Problem.lean`** whose markers and constant
are the numbers written at the node (`FilterAtom.add/mul/eqNat … |>.Holds c`). So the
arithmetic, the positional markers and the non-numeric constants (`Const.other`) are exactly
those of `Problem.lean`. Choices:

* **Depth bound.** `eval` and `inRange` unfold the tree to depth at most `N`, the number of
  elements. Below that depth, a node counts as `⊥` for `eval` and as in range for `inRange`.
  This keeps the semantics a total predicate on all structures, including cyclic or ill-formed
  ones. On well-formed structures operands are strictly later in the linear order `lt`, so no
  tree has depth `≥ N` and the bound changes nothing.
* **Operands and roots read existentially.** Connectives use `∃ y z, left x y ∧ right x z ∧
  …`, `inRange` uses `∀ y z, left x y → right x z → …`, and roots are taken with `∃`. On
  well-formed structures operands and roots are unique, so these readings agree.
* **Kinds.** A node is evaluated by the disjunction of its kinds. A node with no node kind
  (for example a position) is `⊥` for `eval` and imposes nothing for `inRange`.
* **Infinite structures.** `Nat.card` is then `0` and `finsum` is `0`. This is irrelevant,
  since the library's problems are only ever applied to finite structures.

Isomorphism invariance (`accepts_map`) transports ranks, numbers, `eval` and `inRange` along
the isomorphism.

## Well-formedness (`wfSentence`, read as `WF` by `realize_wfSentence`)

`wfSentence` is a first-order sentence, the conjunction of these clauses:

1. `lt` is irreflexive, transitive and total (a strict linear order);
2. every element has exactly one kind (`⋁` over kinds, and pairwise exclusion over pairs of
   distinct kinds);
3. operands are related only to connectives, are formula nodes, and come after their
   connective in `lt`;
4. every connective has exactly one first operand and exactly one second operand;
5. a node is an operand of at most one connective, and only in one direction;
6. a formula node is a root (of `F` or of `G`) iff it is the operand of no connective;
7. there is exactly one root of `F` and exactly one root of `G`. Both are formula nodes and
   they are distinct;
8. `kBit` holds only on positions. `bit1` links atom nodes (any of the three atom kinds) to
   positions; `bit2`/`bit3` link `+`/`·` atoms to positions; `cBit` links `≈ n` atoms to
   positions.

Together, 3–7 say the formula nodes form two disjoint finite trees, rooted at the two roots.
Clause 3 makes operands later in a finite linear order, so following parents always ends at a
parentless node, which is a root by 6. So every well-formed structure is the shape of a pair of
formulas together with some numbers in binary, and nothing else. The positions are not
constrained further. Leading zero digits and extra positions are allowed, since they do not
change the numbers. `faithful` proves that all encoded structures satisfy `wfSentence`
(`wf_enc`).

## Decoding (`decoding`, decoder `dec`)

`dec S` is computable. It first checks `Good S`, a decidable condition: each element has at
most one kind, every connective has exactly one first and one second operand, and roots are
unique. It then finds the first `rootF` and the first `rootG` element (returning `none` if
either is missing). It returns `⟨kS, F, G⟩`, where `F` and `G` are read by `readB` below the
two roots:

* `kS`, `bitsS`: the numbers written in binary, with ranks counted in the presented order
  `lt`, exactly as `numOf`;
* `readB u`: the formula read off the tree at `u`, as a recursion on a budget
  (`Coding.Budget.fix`, from `Coding.lean`). Each node is read by its kind (`kindS`), and a
  connective through its two operands (`operandS`). Every node read spends one unit of the
  budget. `dec` runs it with `Coding.Budget.run (readB S u) S.card`, so the budget is the
  number of elements, a count for the linter. If the budget runs out (possible only on
  structures that are not well-formed, for example cyclic ones or DAGs that share subtrees),
  the run returns `none`, and so does `dec`.

`readF` is the recursion step of `readB` as a separate definition, and `readB_eq` shows
`readB S = Budget.fix (readF S)` by `rfl`. The decoder does not use `readF`. It exists because
the linter only accepts the recursion when it is written inline as the argument of
`Budget.fix`. `readS f u` reads the same tree unfolded to depth `f` and is used only to state
what `readB` returns.

* **Soundness** (`dec_sound`). If the recursion of `readB` succeeds within depth `k`, its
  result is `readS f u` for every `f ≥ k` (`readF_sound`). `Budget.fix` starts with depth
  equal to the budget, so a successful run with budget `S.card` returns
  `readS S.card u` (`readB_run`). The rest of the proof is the same as before: `readS` is
  matched against `eval`/`inRange` with the same depth bound (`eval_read`, `inRange_read`).
  Soundness holds on every presentation, well-formed or not.
* **Totality** (`dec_total`). On a well-formed structure the budget `S.card` suffices
  (`readB_run_isSome`). Let `desc u` be the set of elements reachable from `u` along
  operands (`Child`), `u` included. Because operands come strictly later in `lt`
  (`reach_lt`) and each node has at most one parent, in one direction only (`parent_uniq`,
  `reach_total`, `reach_operand`), the reachable sets of the two operands of a connective
  are disjoint and do not contain the connective. So
  `|desc l| + |desc r| + 1 ≤ |desc u|` (`card_desc_split`). By induction on the number of
  elements after `u` in `lt` (`after`, `after_lt`), the recursion at `u` with budget
  `m ≥ |desc u|` (and depth `≥ m`) succeeds and spends at most `|desc u|` units
  (`readF_total`). Finally, `|desc u| ≤ S.card`.

Tested outside the project (not part of the files): we built a `FinPresentation` from the
encoder's tables, with the elements in the encoder's order and in reverse order, and decoded
it. This gave back exactly the original instance, both for an instance with nested `∧`/`∨`
and a constant `123456789`, and for `k = 10⁶` with a marker `999999`.

## Lint of the encoder and of the decoder

`scripts/lint-sides` is `dec`: the statement is a hardness statement, so only the decoder is
linted. The linter reports no flag on the decoder: `Spec.readB` is accepted as a recursion on
a budget, and the other decoder functions (`Good`, `rootS`, `kindS`, `operandS`, `numS`,
`rankS`) only use finite ranges over `Fin S.card` and powers `2 ^ rank` with a count as
exponent. The encoder side, which this stage does not check, still gets flags for
recursions in `Problem.Formula.size`, `Spec.paths` and `Spec.subAt`, which are structural
recursions over the instance's formulas.

## Changes from the previous statement

The previous statement was rejected for one flag on the decoder:
`recursion: Spec.readS [two recursive calls on the same path]`. The decoder read each
formula with `readS S.card`, a structural recursion on a depth bound that calls itself on
both operands of a connective. On a structure that is not a tree (for example a DAG in
which both operands of every connective are the same node), that unfolding has size
exponential in the depth.

What changed:

* `dec` now reads the formulas with `readB` (a `Coding.Budget.fix` recursion) and budget
  `S.card`, instead of `readS S S.card`. It returns `none` when a budget does not suffice.
* `readS` stays, unchanged, but only as the specification of what `readB` returns. It is
  no longer used by `dec`.
* New definitions and lemmas: `readB`, `readF`, `readB_eq`, `readF_sound`, `readB_run`
  (soundness), and the section `Budget` (`Child`, `desc`, `after`, `reach_lt`,
  `parent_uniq`, `reach_total`, `reach_operand`, `card_desc_split`, `after_lt`,
  `readF_total`, `readB_run_isSome`) for totality. `dec_sound` and `dec_total` are adapted.
* `Spec.lean` now also imports `Coding`.

Nothing else changed. The vocabulary `L`, the problem `problem` (`Accepts`), the
well-formedness sentence `wfSentence`, the encoding and `faithful` are the same as in the
previous statement. No size certificate (`Spec.Bound`) was needed: the budget `S.card` is a
count by itself.

## Statement

`MainStatement := coRE.Hard (wellFormed ⊓ problem)`. "There is no algorithm deciding
`F ⊨ G`" is read as co-RE-hardness under the library's reductions. Hardness is stated for the
problem restricted to well-formed structures, which by `faithful` and `decoding` correspond to
the concrete instances of `Problem.lean`.
