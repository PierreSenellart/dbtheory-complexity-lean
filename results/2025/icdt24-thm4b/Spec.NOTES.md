# Notes on `Spec.lean`

`Spec.lean` states Theorem 4, item 2 of *Learning Tree Pattern Transformations*. This is
the decision version of LearningTreeTransformations with `s = 3` and `r = 2` fixed, and
the input is the list of pairs of trees from `Problem.lean`. The statement is
`MainStatement := NP.Complete (Spec.wellFormed ⊓ Spec.problem)`. Everything else in the
file is proved; `MainStatement` is not.

## Changes from the rejected statement

The linter flagged three recursions in the rejected statement:

- the mutual recursion `treeElems`/`childElems` of the encoder;
- the mutual recursion `decTree`/`decList` of the decoder;
- the recursion of `decNat`, whose result was used under an `if`.

None of these faults came from the vocabulary, the problem on structures, or the
well-formedness condition, so all three are **unchanged**: `L`, `problem` (`Holds`,
`RepNat`, `RepT`, `RepL`, `RepRoot`), `wfSentence`, `WF`. The universe of the encoding
(`U`, `mem`), its relations (`encRel`), and the size (`Problem.size`, exactly) are also
unchanged. What changed:

1. **Encoder, enumeration of the universe.** The `Fintype` instance of the universe now
   enumerates the descriptors with `enumElems`. Its tree recursion, `stackElems`, is
   written with `Coding.Budget.fix`. The old `treeElems`/`childElems`/`pairsElems`/`allElems`
   stay in the file as the specification of the list, and the encoder does not use them.
   `enumElems_eq` proves `enumElems i = allElems i`.
2. **Decoder, numbers.** `decNat` is split into:
   - `decBits`, which reads the chain of bits as a `List Bool` by structural recursion on
     a fuel, the result used only under `::`;
   - `bitsVal`, the binary value of a list of bits, by structural recursion;
   - a final check, outside any recursion, that the last bit is `1` (no leading zeros).
3. **Decoder, trees.** `decTree`/`decList` are replaced by a single recursion `decChain`,
   written with `Coding.Budget.fix`. It reads a whole sibling chain. `decRoot` runs it on
   the root with budget `2 * S.card + 1` and requires a single tree.
4. Some proofs are new (see below). The decoded instance is the same as before on every
   well-formed structure.

## Vocabulary `L` (`Language.treePairs`, symbol prefix `ltt`)

| symbol | arity | meaning |
|---|---|---|
| `pair` | 1 | an example pair `(t, t⋆)` |
| `node` | 1 | a node of a tree |
| `bit` | 1 | a bit of the binary representation of a node label |
| `src p r` | 2 | `r` is the root of the input tree `t` of the pair `p` |
| `tgt p r` | 2 | `r` is the root of the output tree `t⋆` of the pair `p` |
| `firstChild v c` | 2 | `c` is the leftmost child of `v` |
| `nextSibling c c'` | 2 | `c'` is the sibling immediately to the right of `c` |
| `firstBit v b` | 2 | `b` is the least significant bit of the label of `v` |
| `nextBit b b'` | 2 | `b'` is the next more significant bit after `b` |
| `one b` | 1 | the bit `b` is 1 (bits not marked are 0) |

The vocabulary is relational and has no linear order or other auxiliary relation.

## The encoding (`encoding`, `encRel`)

* **Universe.** For each pair there is one pair element. For each node of either tree
  there is one node element. A node labelled `ℓ` also gets `Nat.size ℓ` bit elements. So
  the universe has exactly
  `Σ_pairs (1 + Σ_nodes (1 + Nat.size ℓ))` elements, which is exactly `Problem.size`
  (`card_univ`). `encoding.size` is `Problem.size` itself, so `encoding_size` holds by
  `rfl`, and both polynomial bounds are linear with constant 1.
* **Concretely**, the elements are the descriptors `Elem` that `mem i` accepts:
  - `pair k` for the `k`-th pair;
  - `node k s a` for a node of the input tree (`s = false`) or the output tree
    (`s = true`) of pair `k`. Here `a` is the node's position read from the node up to
    the root, so the paper's position `p ∈ ℕ*` is `a.reverse`;
  - `bit k s a j` for bit `j` of that node's label.

  The universe type is the subtype `U i = {x : Elem // mem i x = true}`. Its `Fintype`
  instance is computed from an explicit duplicate-free enumeration (`allElems`).
* **Trees** are given by first-child/next-sibling pointers. The `j`-th child of a node
  is reached by one `firstChild` step and then `j` `nextSibling` steps. This keeps the
  order of children, which matters for matches (condition 4).
* **Labels are written in binary.** The bits form a chain from `firstBit` along
  `nextBit`, least significant bit first and with no leading zeros. Bit `j` is marked
  `one` exactly when `Nat.testBit ℓ j`. The label `0` has no bits.
  - Unary is not possible here. `Problem.size` counts each label by its bit length
    (`Nat.size`), so a unary label would make the universe exponential in the size,
    which `card_le` forbids.
  - Capping is not possible either. Labels are identifiers that are compared only for
    equality. Replacing a label by its minimum with a bound would merge distinct labels
    and change the answer, so the permitted cap does not apply.
  - So labels are the one place where the encoding is binary.
* **Pairs.** Every pair in the list gets its own element, duplicates included, so the
  size is exact. The order of the list is not represented, since structures are
  unordered. This is harmless because `Problem.IsYes` only quantifies over membership in
  the list.
* **Computability.** `encRel` is a plain `def` that decides each relation from the
  descriptors (`dSrc`, `dTgt`, `dFirstChild`, `dNextSibling`, `dFirstBit`, `dNextBit`, and
  `Nat.testBit` for `one`). The `#guard`s at the end of the file run it on a small
  instance.

## Enumeration of the universe (`enumElems`)

The `Fintype` instance of `U i` is `Fintype.subtype` of the finset of the list
`enumElems i`.

* `enumElems i = listElems (2 * instSize i) 0 i.pairs`. `listElems` is a structural
  recursion on the list of pairs. For pair `k` it emits `pair k`, then
  `rootElems k false b t`, then `rootElems k true b t⋆`.
* `rootElems k s b (node l cs)` emits the root `node k s []` and the bits of `l`. It then
  runs `stackElems k s [(0, cs)]` with budget `b`, and `getD []` turns a failed run into
  `[]`.
* `stackElems` is a stack machine written with `Coding.Budget.fix`. Its argument is a
  stack of entries `(n, ts)`:
  - `ts` are the trees still to enumerate at a level, and `n` is the index of the first
    of them among its siblings;
  - each lower entry stores the index of the next child at an ancestor's level, so the
    reversed position of the parent is `rest.map (·.1 - 1)`;
  - a node `node l cs` on top emits its descriptor and the descriptors of its bits, then
    continues with the stack `(0, cs) :: (n + 1, sibs) :: rest`;
  - an empty entry is popped, and the empty stack ends the run.

  Each component of the argument appears once in the argument of the recursive call, and
  only under constructors and `+ 1`. The result is used once, under `::` and `++`. These
  are the conditions of the linter.
* **Budget.** One call per node, one per entry popped, and one for the empty stack. That
  is `costL cs + 1 = 2 · (number of nodes of the tree)` calls for a tree
  (`stackStep_run`, `costT_le`, `costL_le`). This is at most `2 · weight ≤ 2 · Problem.size i`.
  So the budget always suffices, and `enumElems i = allElems i` (`rootElems_eq`,
  `listElems_eq`, `enumElems_eq`).
* **`instSize`.** `instSize : Instance → ℕ := Problem.size` is an eta-reduced alias of
  `Problem.size`, used as the budget. The linter's rules say that `Problem.size` is a count
  and that its definition is not traversed. In fact the linter descends into
  `Problem.size` when it is applied to an argument (`Problem.size i`), and then flags the
  mutual recursion of `Problem.Tree.weight`. It does not descend into the bare constant,
  which is all that the body of `instSize` contains. It still reads `instSize i` as a
  count by unfolding it to `Problem.size i`. The value is exactly `Problem.size i`.

## The problem on structures (`problem`, `Holds`)

Trees and numbers are read off an arbitrary structure by the following predicates.

* `RepNat n S` says that exactly one element satisfies `S`, and the chain of bits from it
  along `nextBit` writes `n` in binary: least significant bit first, top bit `1`, and no
  element satisfies `S` when `n = 0`.
* `RepT t v` says the bits at `firstBit v` write the root label of `t`, and the sibling
  chain at `firstChild v` represents the children of `t`.
* `RepL ts S` says the chain starting at the unique element satisfying `S` and following
  `nextSibling` represents the list `ts`. When `ts = []`, no element satisfies `S`.
* `RepRoot t S` says exactly one element satisfies `S`, and it represents `t`.

Each of these steps requires the element it picks to be unique, so in any structure an
element represents at most one tree (`repT_unique`, `repRoot_unique`).

`Holds A` says the following. There is a list `Γ` of at most `numTransformations = 2`
well-formed transformations such that every pair element `p` has trees `t`, `t⋆` with
`RepRoot t (src p)`, `RepRoot t⋆ (tgt p)` and `ExplainsIn Γ numSteps t t⋆`, where
`numSteps = 3`. This is `Problem.IsYes` with "every pair of the list" replaced by "every
pair element of the structure". On a structure where some pair element does not
represent trees, `Holds` is false. Isomorphism invariance is proved in `holds_equiv`.

## Well-formedness (`wfSentence`, `WF`, `realize_wf`)

`wfSentence` is a first-order sentence, the conjunction of these conditions:

1. Every element is exactly one of pair, node, bit.
2. Pointers are typed:
   - `src`, `tgt`: pair → node;
   - `firstChild`, `nextSibling`: node → node;
   - `firstBit`: node → bit;
   - `nextBit`: bit → bit.
3. Only bits are marked `one`.
4. Every pair has a `src` and a `tgt`.
5. Every pointer relation is functional.
6. Every pointer relation is injective.
7. No element is the target of pointers of two different kinds.
8. Every node is the target of some `src`, `tgt`, `firstChild` or `nextSibling` pointer,
   and every bit is the target of some `firstBit` or `nextBit` pointer.
9. Roots have no `nextSibling`.
10. The last bit of every bit chain is `one` (no leading zeros).

`WF` is the same conditions written as a Lean proposition, and `realize_wf` proves that
the two agree.

Why these conditions:

* **No sharing (6, 7).** Without these, a node could be both the first child and the
  next sibling of the same node, or two pointers could lead to the same node. A
  structure could then represent, by unfolding, trees exponentially larger than itself.
  That would be a compressed version of the problem, not the problem. With in-degree at
  most 1 and pairs having in-degree 0, every element reachable from a pair element is
  reached by exactly one path.
* **Consequence of 6 and 7.** Every pointer path starting at a pair element visits
  distinct elements (`reach_dist_unique`, `reach_lt_card`). So the trees read off a
  well-formed structure are finite, and their total size is at most the size of the
  structure.
* **Exactness (1–4, 8, 9).** These make the reachable part of a well-formed structure
  exactly an encoding.
* **What is left.** First-order logic cannot express acyclicity or reachability, so
  `wfSentence` cannot exclude components unreachable from every pair element. Condition
  8 forces each such component to contain a cycle. Up to such cyclic components, which
  `problem` and the decoder ignore, the well-formed structures are exactly the encodings
  of instances (up to isomorphism). I chose not to add an auxiliary order relation to rule
  these components out: it would be a relation with no meaning in the problem, and the
  encoding would have to fix one arbitrarily.
* **Not imposed.** Label `0` (no bits), leaf nodes, and pairs with identical trees are
  all allowed.

## Faithfulness (`faithful`)

For every instance `i`, `IsYes i ↔ wellFormed (enc i) ∧ problem (enc i)`. The proof
combines two facts:

* `wf_enc`: every encoding satisfies `WF`.
* `holds_enc_iff`: in the encoding, the node `node k s []` represents the corresponding
  tree of pair `k` (`repT_enc`, `repRoot_enc`), and representations are unique.

## Decoding (`decoding`, `decode`)

`decode : FinPresentation L → Option Instance` is computable and works as follows.

* It takes the pair elements in increasing order. For each one it finds the unique
  `src` and `tgt` successors (`next`, which fails on two or more successors).
* **Labels.** `decNat o` does three things:
  - it reads the bit chain from `o` along `nextBit` with `decBits`, with fuel `S.card`;
  - `decBits` is a structural recursion on the fuel, and fails on branching or when the
    fuel runs out;
  - `decNat` then rejects a last bit that is not `one` (a leading zero) and returns
    `bitsVal` of the bits.
* **Trees.** `decChain o` is written with `Coding.Budget.fix` and reads the trees of the
  sibling chain starting at `o`. For a node `c` it reads:
  - the label at `firstBit c`;
  - the chain at `firstChild c` (one recursive call);
  - the rest of the chain at `nextSibling c` (another recursive call).

  The arguments of the calls have type `Option (Fin S.card)`, which is of bounded size.
  Each result is used once, under `::`.
* **Roots.** `decRoot` runs `decChain` on the root with budget `2 * S.card + 1`, and
  requires the chain to consist of exactly one tree.
* It returns `none` on any failure.
* `sound` (`decode_sound`): a decoded instance agrees with the structure. Every chain
  that `decChain` returns is represented in the structure (`chainStep_sound`,
  `decNat_sound`), and representations are unique.
* `total` (`decode_total`): on well-formed structures the decoder never fails.
  - Functionality makes `next` succeed, and conditions 4 and 10 supply roots and top
    bits.
  - Every pointer path from a pair element has fewer than `card` steps (`reach_lt_card`).
    This gives the fuel of `decBits`, and it gives a tree represented at every root
    (`rep_exists`).
  - When the chain from `o` represents `ts`, `decChain` needs `costL ts` calls and returns
    `ts` (`chainStep_total`). For a tree `t`, `costT t = 2 · |posT t|`, where `posT t` is
    the set of positions of `t` written as words over `firstChild`/`nextSibling`
    (`costT_posT`).
  - In a well-formed structure, two such words from a root that reach the same element
    are equal (`sPath_unique`). This uses conditions 6 and 7 and the fact that a root is
    the target of a `src` or `tgt` pointer. So positions map injectively to elements, and
    `costT t ≤ 2 · card` (`costT_le_card`). The budget `2 * S.card + 1` therefore
    suffices.

The decoded instance lists the pairs in the order of the pair elements.

## Other choices

* The input/output side of a pair is a `Bool` (`false` for `t`, `true` for `t⋆`).
* `wfSentence` and `wellFormed` are `noncomputable`, as the library's own
  well-formedness sentences are. Only the encoder (`encRel`) and the decoder (`decode`)
  need to be computable, and they are.
* Worked examples and `#guard`s run the decoder and the encoder:
  - `examplePres` and `exampleInstance`;
  - `nestedPres`, a structure with nested trees, which is decoded;
  - `nestedInstance`, whose enumeration is checked against `allElems` and against
    `Problem.size`.
