# Notes on `Spec.lean`

`Spec.lean` states Theorem 14 (testing `t ⇝ρ t⋆` for a tree pattern transformation
`ρ : σ ⇝ σ⋆` with interval variables is NP-hard, even when each interval variable occurs at
most once in `σ` and at most once in `σ⋆`) for the problem of `Problem.lean`. It does so as
NP-hardness, under the library's first-order reductions, of `Spec.wellFormed ⊓ Spec.problem`
(`MainStatement`). `MainStatement` is stated, not proved. Everything else is proved:
`encoding_size`, `faithful`, the size bounds of the encoding, and the soundness and totality
of the decoding.

## Vocabulary `Spec.L`

It is declared with the library's `fo_language` command and uses the symbol prefix `tp`.

| Symbol | Arity | Meaning on an encoded instance |
|---|---|---|
| `body`, `head`, `source`, `target` | 1 | the element is a node of `σ`, `σ⋆`, `t`, `t⋆` respectively |
| `root` | 1 | the node is the root of its tree |
| `pos` | 1 | the element is a bit position |
| `lab`, `nvar`, `tvar`, `ivar` | 1 | the node is a pattern node (of `σ` or `σ⋆`) whose label is a label of `Σ`, a node variable, a tree variable, an interval variable |
| `firstChild` | 2 | `firstChild(x, y)`: `y` is the first (leftmost) child of `x` |
| `nextSibling` | 2 | `nextSibling(x, y)`: `y` is the sibling immediately to the right of `x` |
| `succ` | 2 | `succ(p, q)`: bit position `q` is `p + 1` |
| `bit` | 2 | `bit(x, p)`: the number carried by node `x` has a 1 at bit position `p` |

## The encoding (`Spec.encoding`)

* **Universe.** `Univ I m` is a subtype of the raw type `Elem`, with `m` bit positions.
  The universe has:
  * `Elem.node k p`, one element for each node of each of the four trees (`k : TreeKind`).
    A node is named by its address `p`, a list of child indices with the innermost first:
    `[]` is the root, and `i :: p` is the `i`-th child (counting from 0) of the node at `p`.
  * `Elem.pos i` for `i < m`, the bit positions.

  The encoding of `I` uses `m = maxBits I` bit positions. `maxBits I` is the largest bit
  length (`Nat.size`) of a label of `t`, `t⋆`, or of a label or variable index of `σ`,
  `σ⋆`. So `encoding.Univ I = Univ I (maxBits I)`, which has exactly
  `nodes I + maxBits I` elements.
* **Tree shape.** Children are ordered by `firstChild` and `nextSibling`. This is enough to
  rebuild each tree as an ordered tree. Each tree is marked by its unary relation, and its
  root by `root`.
* **Labels and variables.** In `Problem.lean`, a label of `Σ` and the index of a node, tree
  or interval variable are natural numbers. The semantics only compares them for
  equality. The *kind* of a pattern label (`Σ`, `N`, `T`, `I`) is given by the unary
  relations `lab`, `nvar`, `tvar`, `ivar`. These relations hold only on nodes of `σ` and
  `σ⋆`. Nodes of `t` and `t⋆` always carry labels of `Σ` and are not marked. The *number*
  (the label of `Σ`, or the index of the variable) is written in **binary**: `bit(x, p)`
  holds iff bit `i` of the number of `x` is 1, where `p` is the `i`-th bit position. Bit
  positions are ordered by `succ`.
* **Why binary and not unary.** `Problem.size` counts every label and variable index by its
  bit length. A label `2^k` costs only `k + 2` in the size. A unary encoding (a marked set
  of `2^k` elements) would break the `card_le` bound. Capping does not help here. The
  numbers are names compared for equality, so replacing a number by its minimum with a
  bound would merge distinct labels or variables and change the answer. No other number
  occurs in an instance. So the binary representation is the only one used.
* **No checks in the encoder.** Some conditions on the input are part of `Problem.IsYes`:
  `T`/`I` nodes are leaves, every variable of the head occurs in the body, and each
  interval variable occurs at most once in `σ` and at most once in `σ⋆`. The encoder does
  not check them. Every instance is encoded the same way, and an instance that breaks one
  of these conditions is a no-instance.
* **Computability.** The relations are computed by the plain `def` `Spec.relRaw` (via
  `Elem.inTree`, `Elem.isRoot`, `kindIs`, `firstChildRaw`, `nextSiblingRaw`, `succRaw`,
  `bitRaw`), and `encoding.relBool I R x = relRaw I R (fun j => (x j).1)`. Evaluating them
  on small instances gives the expected tables. For example, a source root labelled 5 has
  `bit` at positions 0 and 2.

### Size bounds

With `nodes I` the total number of nodes of the four trees, and `allBits I` the list of
bit lengths of all node labels/indices (one per node):

* `size I = nodes I + sum (allBits I)` (`size_eq`);
* `card (Univ I m) = nodes I + m` (`card_univ`; addresses are pairwise distinct,
  `nodup_addrs`);
* `card_le`: `card = nodes I + maxBits I ≤ nodes I + sum (allBits I) = size I`;
* `le_card`: if `maxBits I ≤ m`, then `size I ≤ nodes I · (1 + m) ≤ (card + 1)^2`
  (`size_le_card`).

So `encoding_size : encoding.size = Problem.size` holds by `rfl`. The two bounds hold with
`c = 1` and degrees 1 and 2.

## The problem (`Spec.problem`)

`problem A` holds iff there are an instance `I` and a number `m ≥ maxBits I` such that
`IsYes I` and `A` is isomorphic to `Univ I m`. So the structures of `problem` are the
encodings of yes-instances, up to isomorphism. The only freedom is the number of bit
positions: there may be more than needed, and the extra ones carry no `bit` fact. This
allows a word width of any size, as in fixed-width binary encodings. The encoding itself
uses exactly `maxBits I` positions. Invariance under isomorphism follows from the
definition, because isomorphisms compose.

Defining the problem through the encoding makes it the concrete problem, read on
structures. The key fact about the encoding is `eq_of_iso`: if `Univ I m ≅ Univ J m'`
with `m ≥ maxBits I` and `m' ≥ maxBits J`, then `I = J`. An isomorphism fixes every root
(the unique element of its tree that is marked `root`), and by `firstChild`/`nextSibling`
it fixes every node. It fixes position 0 (the only position without a predecessor), and by
`succ` every position. Kinds and bits are then preserved, so equal addresses carry equal
labels. A tree is determined by the labels at its addresses (`ext_of_subtreeAt`).

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

`wfSentence` is the conjunction of these first-order clauses:

* `wfSorts`: every element is in exactly one of `body`, `head`, `source`, `target`, `pos`.
* `wfRoots`: roots are not bit positions, and each of the four trees has exactly one root.
* `wfKinds`: each pattern node (`body` or `head`) has exactly one of the kinds
  `lab`/`nvar`/`tvar`/`ivar`, and the other elements have none.
* `wfFirstChild`: `firstChild` relates nodes of the same tree, never points to a root, and
  is a partial injective function.
* `wfNextSibling`: `nextSibling` relates non-root nodes of the same tree, and is a partial
  injective function. A first child has no previous sibling.
* `wfParent`: every non-root node is the first child or the next sibling of some node.
* `wfSucc`: `succ` is a partial injective function on bit positions, and at most one bit
  position has no predecessor.
* `wfBit`: `bit` relates nodes (non-positions) to bit positions.

Every `Univ I m` satisfies `wfSentence`, for any `m` (`wellFormed_univ`). So `wellFormed`
holds on every structure of `problem`, and `wellFormed ⊓ problem` and `problem` have the
same yes-instances. The sentence is the local, first-order part of "being an encoding". The
rest cannot be expressed in first-order logic: acyclicity and connectedness of the
`firstChild`/`nextSibling` graph, and the positions forming a single chain. A structure
that is well-formed but not an encoding (for instance one with a `nextSibling` cycle) is a
no-instance of `problem`, and the decoder sends it to a no-instance.
`wfSentence` is `noncomputable` only because the library's `fo%` syntax builds formulas
with Mathlib's `iAlls`/`iExs`. It is data that is never run.

## Faithfulness (`Spec.faithful`)

`IsYes I ↔ (wellFormed ⊓ problem) (encoding.Univ I)`. From left to right: the encoding is
well-formed, and it is isomorphic to itself with `m = maxBits I`. From right to left: an
isomorphism `encoding.Univ I ≅ Univ J m` with `IsYes J` gives `I = J` by `eq_of_iso`.

## Decoding (`Spec.decoding`)

`dec S = some (decode S)` for every presented structure `S`, so totality is immediate.
`decode S` reads an instance off `S`, checks that `S` is isomorphic to its encoding through
an explicit map, and returns the instance if the check succeeds. Otherwise it returns
`noInstance`, a fixed no-instance whose head uses a node variable that does not occur in its
body. Every step takes time polynomial in `S.card`. Below, `n = S.card`, and `findEl P` is
the first element of `Fin n` that satisfies `P`.

**Reading the instance (`decodeInst`).**
* `treeRoot k`: the first element marked by the relation of tree `k` and by `root`.
* `chainFix R x`: the chain `x, y₁, y₂, …`, where each `yᵢ₊₁` is the first element related by
  `R` to `yᵢ`. It stops at an element with no `R`-successor. It is a recursion on a budget
  (`Coding.Budget.fix`) started with budget `n`. On a cycle the budget runs out, the
  computation fails, and the result is `[]` (`getD`).
* `positions`: the chain of `succ` from the first bit position, i.e. a bit position with no
  `succ`-predecessor. `m := (positions S).length`.
* `numOf x`: the number written by `bit` at `x`, read as `Σ bit(x, pᵢ)·2^i` over the
  positions `pᵢ` in order (a Horner `foldr`). `plabelOf x` puts the kind (`lab`, `nvar`,
  `tvar`, else `ivar`) together with `numOf x`.
* `childrenOf x`: the first child of `x` (by `firstChild`), followed by the chain of
  `nextSibling` from it.
* `buildFix lbl x`: the tree `node (lbl x) ts`, where `ts` is `buildFix` mapped over
  `childrenOf x` (`List.mapM` of the recursive call). It is a recursion on a budget started
  with budget `n`: there is one call per node, so a well-formed tree never needs more.
* `decodeInst`: the body and head built with `plabelOf`, and the source and target built
  with `numOf`, each from its root.

**The map to the encoding (`elemOf`).** A bit position `x` stands for `pos i`, where `i` is
its index in `positions S`. A node `x` stands for `node k p`, where `k` is the tree marked
on `x` (`kindOf`) and `p = addrFix x` is its address. `addrFix` reads the address upwards:
* a root has address `[]`;
* the first child of `y` has address `0 :: addr y`;
* the next sibling of a node of address `i :: q` has address `(i + 1) :: q`.

`addrFix` is a recursion on a budget started with budget `n * n + 1`. On the encoding of an
instance, a node of address `p` costs `1 + Σ_{j ∈ p} (j + 1)` calls. The depth `|p|` and
every index `j` are below `n`, so this cost is at most `n * n + 1`.

**The check (`isoCheck S I m`)**, with `e x = (elemOf x).getD (pos m)`:
1. every `elemOf x` is defined and is an element of `Univ I m` (`validB`);
2. `e` is injective, checked on all pairs;
3. the labels of the four trees, computed by `labelsFix` (a recursion on a budget of `n`,
   whose result is a list of length `nodes I`), number at most `n - m`, and each label has
   at most `m` bits;
4. for each of the 10 unary and 4 binary symbols, and for all elements or pairs of
   elements, `S` and the encoding of `I` agree on the relation through `e`.

Items 1, 2 and 3 make `e` a bijection onto `Univ I m`, since `|Univ I m| = nodes I + m`.
With 4 it is an isomorphism (`isoCheck_sound`), and 3 gives `maxBits I ≤ m`. Soundness of
`decode` then follows as for the encoding: if `S ≅ Univ J m'` with `IsYes J`, then `I = J`
by `eq_of_iso`. Conversely, if `S ≅ Univ J m'` with `maxBits J ≤ m'`, then each step above
computes exactly the corresponding data of `J`, and the check succeeds:
* `decodeInst S = some J` (`decodeInst_spec`);
* `positions` has length `m'`;
* `elemOf x = g x` for the isomorphism `g` (`elemOf_spec`);
* `isoCheck S J m' = true` (`isoCheck_complete`).

Hence, when the check fails, `problem` does not hold on `S` (`decode_sound`). The budgets
are proved to be enough on these structures: `buildFix_spec`, `addrFix_spec`, `chain_spec`,
`labelsFix_total`.

**Lint.** On the decoder side, `scripts/CodingLint.lean` flags nothing. The four recursions
`chainFix`, `buildFix`, `addrFix` and `labelsFix` are accepted as recursions on a budget, and
every budget (`S.card`, `S.card * S.card + 1`) and every iteration bound (`List.finRange
S.card`) is a count. No `Spec.Bound` certificate is needed. The decoder never calls the
mutually recursive `OTree.labels`/`addrs`, and never enumerates instances or bijections.

On small examples the decoder returns the instance from its encoding, also under
permutations of the elements, and returns `noInstance` on structures that are not
encodings (for example, one with a duplicated element). This was checked by evaluation in a
scratch file.

## Changes from the previous statement

The vocabulary `Spec.L`, the problem `Spec.problem`, the sentence `Spec.wfSentence` (with
`Spec.wellFormed`), the encoding `Spec.encoding` and `MainStatement` are unchanged. The
changes are:

* **The decoder.** The previous decoder searched all instances of size at most
  `(n + 1)^2` and all bijections `Fin n ≃ Univ I m`. It was flagged for enumerations
  (`Equiv.instFintype`), for non-count arguments, and for recursions (`lists`, `trees`,
  `subtreeAt`, and the mutual `OTree.labels` and `addrs`). It is replaced by the
  polynomial-time decoder described above. `isoCheck` keeps its name but now checks one
  given map instead of searching all bijections. `candidates`, `instancesUpTo`, `trees`,
  `lists`, `numsUpTo`, `plabelsUpTo` and `Preserves` are removed.
* **`subtreeAt`.** It was a structural recursion on the address, which the linter rejected
  ("a value that grows with the recursion is used under `GetElem?.getElem?`"). The decoder
  check needs it through `labelAt`/`relRaw`. It is now a `List.foldr` over the address with
  the same meaning. `subtreeAt_nil` and `subtreeAt_cons` restate its two defining
  equations, and the proofs use them instead of unfolding.
* `Spec.lean` now also imports `Coding`.

The encoder side (`deceq`, `fintype`, `relBool`) is still flagged by the linter: `maxBits`
uses `OTree.labels`, and `elems` uses `addrs`. Both are mutual recursions. For a hardness
statement, `scripts/lint-sides` asks only for the decoder side, which is clean. These
functions were left unchanged so that the encoding stays as it was.

## Other choices

* Addresses are innermost-first (`i :: p` is a child of `p`). This makes the child and
  sibling relations plain pattern matches on lists.
* Bit positions are ordered by a successor relation rather than a linear order. That is
  enough to read place values, and it keeps the vocabulary small.
* The vocabulary has no constants or functions. It is relational, as `DecisionProblem`
  requires.
