# Notes on `Spec.lean`: `MA^RA_dec` on finite structures

Source: J. Comer and V. Tannen, *The Complexity of Finding Missing Answer Repairs*,
Corollary 4.3, item 3 ("MA^RA_dec is undecidable"). The concrete problem is
`Problem.IsYes` on `Problem.Instance` (see `Problem.NOTES.md`). `Spec.lean` gives the
vocabulary `Spec.L`, the problem `Spec.problem` on finite structures, the
well-formedness sentence `Spec.wfSentence`, the encoding `Spec.encoding` with its size
`Problem.size`, the faithfulness theorem `Spec.faithful`, the decoding `Spec.decoding`,
and `MainStatement`. The paper calls the problem undecidable. The statement asks for
RE-hardness of `Spec.wellFormed ⊓ Spec.problem`, which is the library's form of that
claim (every RE-hard problem is undecidable).

## The vocabulary `Language.maRA` (`Spec.L`)

| Symbol | Arity | Meaning on an encoded input |
|---|---|---|
| `lt` | 2 | a strict linear order on the whole universe |
| `bit` | 1 | bit positions; the `k`-th in `lt` order has place value `2^k` |
| `sym` | 1 | schema symbols; the `R`-th in `lt` order is relation symbol `R` |
| `fact` | 1 | facts of the database instance `I` |
| `ans` | 1 | entries of the tuple `a`, in `lt` order |
| `root` | 1 | the root node of the query |
| `kRel`, `kConst`, `kSelEq`, `kSelConst`, `kProj`, `kProd`, `kUnion`, `kDiff` | 1 | the operator of a query node |
| `numA` | 2 | `numA(x, b)`: bit `b` of the (first) binary number of `x` is 1 |
| `numB` | 2 | `numB(x, b)`: bit `b` of the second binary number of `x` (only `σ_{i=j}`) is 1 |
| `symBelow` | 2 | `symBelow(x, s)`: `s` counts towards the relation symbol of `x` |
| `val` | 2 | `val(x, c)`: the constant carried by `x` is the element `c` |
| `child₁`, `child₂` | 2 | first (or only) and second argument of a query node |
| `entry` | 2 | `entry(e, o)`: `e` is an entry of the list owned by `o`, in `lt` order |

## The encoding (`Spec.encoding`)

The universe of the encoding of `i` is the finite set `Spec.elts i` of element
descriptors `Spec.Elt`:

* `bit k` for `k < Problem.size i`: the bit positions;
* `sym k` for `k < Σ.length`: the schema symbols;
* `cst c` for every constant `c` occurring in `Q`, `I` or `a` (`Spec.consts`);
* `node p` for every node of the syntax tree of `Q`, named by its path `p`
  (`Spec.paths`, `Spec.sub`). A path lists the arguments taken from the node up to
  the root. `false` is the first or only argument and `true` the second;
* `fact f` for every fact `f ∈ I`;
* `fent f j` for every fact `f ∈ I` and `j < len(f)`: the entries of its tuple;
* `pent p j` for every projection node `π_{i₁,…,iₖ}` at path `p` and `j < k`: the
  entries of its position list;
* `ans j` for `j < len(a)`: the entries of the tuple `a`.

`lt` compares the keys `Spec.key` lexicographically. A key is a list of numbers whose
first entry is the sort of the element (`0` for bit positions, …, `7` for entries of `a`).
After it come the index `k` or `j`, where there is one, and then the relation symbol and
tuple of a fact, or the path of a node written as a list of `0`s and `1`s. The key map is
injective (`Spec.key_injective`), so `lt` is a strict linear order. Bit positions, schema
symbols, the entries of one fact, the entries of one projection list and the entries of
`a` all come in the order of their index. The relative order of anything else does not
matter. Comparing two keys takes time linear in their length, which is at most the size
of the instance. The relations are computed by `Spec.encRel`. Each one is a plain
`Bool`-valued computation, so the encoder is computable.

### How each number of the input is represented

* **Constants** (`Dom = ℕ`) are not written as numbers. Each distinct constant is one
  element (`cst c`), and every occurrence is a `val` link to it: in a node `{⟨c⟩}`, in
  a node `σ_{i=c}`, in an entry of a fact, or in an entry of `a`. This is the usual
  representation of a database by its active domain. It does not change the answer,
  because `IsYes` is invariant under any permutation of `ℕ` (`Spec.isYes_renI_perm`). The
  reader numbers a constant by the rank of its element. A constant can be as large as
  `2^size`, so unary is not possible. Capping it would merge distinct constants and
  change the answer: `σ_{0=c}({⟨c'⟩})` with `c ≠ c'` is empty in every instance, but
  it becomes nonempty once `c` and `c'` are capped to the same value.
* **Relation symbols** (`R` in a node `R` or in a fact) are written **in unary**, as
  the size of a marked set: `R` is the number of schema symbols `s` with
  `symBelow(x, s)`. The encoder marks the symbols of index `< R`. If `R ≥ Σ.length`,
  every symbol is marked, so the encoding records `min(R, Σ.length)`. This is the
  allowed capping, with the bound `Σ.length ≤ size`. It does not change the answer
  (`Spec.isYes_capI`). A node `R` with `R ≥ Σ.length` makes the query ill-typed, and a
  fact with `R ≥ Σ.length` makes `I` not an instance over `Σ`. Both stay so after
  capping, and `arity(R)` is `Σ.getD R 0 = 0` in both cases.
* **Arities** of schema symbols and **positions** (`i`, `j` in `σ_{i=j}`, `i` in
  `σ_{i=c}`, and the entries of a projection list) are written **in binary**, with
  `numA`/`numB` over the bit positions. Unary is not possible here. A schema
  `[2^50]` with the query `π_{}(R₀)` and the empty tuple has size about 60, but a
  unary arity would need `2^50` elements, which breaks the no-padding bound `card_le`.
  Capping is not possible either, because it changes the answer. For example, with arities
  `2^50` and `2^50 + 1`, `π_{}(R₀ ∪ R₁)` is ill-typed. Capped at any polynomial bound,
  both arities become equal and the query becomes well-typed and satisfiable. Positions
  are compared with arities, and two distinct large positions would be merged by
  capping. There are `Problem.size i` bit positions, which is enough for every number
  of the input: its bit length is counted in `Problem.size`.
* **List positions** (the order of the schema, of a fact's tuple, of a projection list
  and of `a`) are given by `lt` on the entries (or symbols). They are not written as
  numbers. The length of a list is in unary: it is the number of its entries.

### Size bounds

`Encoding.size` is `Problem.size` (`Spec.encoding_size` is `rfl`).

* `card_le`: `|elts i| ≤ 8 (size + 1)²` (`Spec.card_elts_le`). Each part has at most
  `size` elements, except the projection entries. Those are bounded crudely by
  (number of nodes) × (longest list) `≤ size²`.
* `le_card`: `size ≤ |elts i|`, since there are `size` bit positions
  (`Spec.size_le_card_elts`). This bound is linear.

## The problem on structures (`Spec.problem`)

A structure is read as an input by `Spec.instOf`:

1. every element is numbered by its **rank** in `lt`: the number of elements before it
   (`Spec.rankOf`). On a strict linear order this numbers the elements `0, …, N − 1`;
2. the structure is transported to these numbers (`Spec.tableOf`). A `Spec.Table` holds
   the unary and the binary relations, which are all the relations of the vocabulary. A
   number, or a pair of numbers, is in relation `R` when some element, or pair of
   elements, with these ranks is;
3. the resulting table is read by `Spec.read`, which uses only the relations:
   * the schema is the list of arities of the `sym` elements, in increasing order;
   * the query is read from the first `root` element by `Spec.readNode`, a recursion on
     a budget (`Coding.Budget.fix`) started with the budget `N`, the number of elements.
     Every node read spends one unit. The operator is the first of `kRel`, …, `kDiff`
     that holds. The arguments are the first `child₁`/`child₂` successors (`Spec.child`).
     If the budget runs out, the query read is `{⟨0⟩}`;
   * the database is the set of facts read off the `fact` elements, each with its
     relation symbol and its list of `entry` elements;
   * the tuple is read off the `ans` elements.

   A constant is the number of the element its `val` link points to. A binary
   number is `Σ 2^k` over the `k`-th bit positions that are marked.

`Spec.problem` holds on a structure when `Problem.IsYes` holds on the input it is read
as. The reading only uses the relations and the rank, so the problem is
isomorphism-invariant (`Spec.instOf_iso`).

Junk conventions of the reading are total. A missing link reads as the element `0`. A
missing child, an element that is not a node, or running out of budget reads as the
query `{⟨0⟩}`. Running out of budget happens only when the child links, unfolded from the
root, give more than `N` nodes. That requires a cycle, or nodes shared by several
parents, neither of which occurs in an encoded input. An unmarked bit reads as `0`. Extra
links are ignored: the first one in `lt` order is used. A structure whose `lt` is not a
strict linear order is still read, with ranks that may collide.

## Well-formedness (`Spec.wfSentence`)

`wfSentence` says that `lt` is a strict linear order: irreflexive, transitive and
total. Under this condition the ranks number the universe bijectively, so the reading
sees the whole structure. Every such structure represents the input it is read as, so
this is the condition that cuts out the structures representing inputs. Junk inside a
linearly ordered structure (several roots, missing links, cycles among nodes, elements
with several sorts) is resolved by the reading conventions above. It is not excluded by
the sentence. Encoded inputs satisfy it, since `lt` compares injective keys
(`Spec.wellFormed_enc`).

## Faithfulness (`Spec.faithful`)

Reading the encoding of `i` gives `i` back with two changes (`Spec.instOf_enc`). Each
constant `c` is replaced by the rank of its element `cst c`, an injective renaming.
Each relation symbol `R` is replaced by `min(R, Σ.length)`. Binary numbers are read
back exactly, since every number of `i` is below `2^size`. The query is read back in
exactly as many steps as it has nodes (`Spec.readNode_eq`, `Spec.ncount`). That is at
most its size, so at most the number `N` of elements, and the budget `N` suffices. Neither change affects
`IsYes` (`Spec.isYes_renI_perm`, `Spec.isYes_capI`), and the encoding is well-formed. So
`IsYes i ↔ (wellFormed ⊓ problem) (encoding.Univ i)`.

## Decoding (`Spec.decoding`)

`Spec.decode` is the computable counterpart of `Spec.instOf` on a presented structure
(`FinPresentation`), with `N = S.card`:

1. it computes the rank of each element once by counting the elements before it
   (`Spec.rankC`, `Spec.ranks`), in `O(N²)` evaluations of `relBool`;
2. it checks that distinct elements have distinct ranks (`Spec.ranksInjective`, `O(N²)`
   comparisons). If they do not, it returns `none`;
3. otherwise it reads the input with the same function `Spec.read`, on the table
   `Spec.tableC`. That table finds the element of rank `m` by a linear scan
   (`Spec.elemOf`) and asks `relBool` on it. No tuples are enumerated.

It is sound: when the ranks are injective, the element of a given rank is unique, so
`Spec.tableC` is the table `Spec.tableOf` of the presented structure (`Spec.tableOf_pres`).
`Spec.problem` on the presented structure is by definition `IsYes` of `Spec.instOf`,
which is then the decoder's output (`Spec.instOf_pres`). When `decode` returns `none`,
soundness holds trivially. It is total on well-formed structures: under a strict linear
order, `x < y` implies that the rank of `x` is smaller than the rank of `y`
(`Spec.rankC_lt`), so the ranks are injective (`Spec.rankC_injective`).

The decoder runs in polynomial time. `Spec.read` scans `List.range N` a polynomial number
of times, and each lookup in the table is a linear scan. The query is read in at most `N`
calls of `Spec.readNode`, since the budget is spent once per node. A call writes one node
and scans for its children and its numbers. Every binary number has at most `N` bits. The
lint of `scripts/CodingLint.lean` reports no flag on the decoder. Its output lists
`Spec.readNode` as an accepted recursion on a budget (`BUDGET`). The budget `N = S.card`
is a count, so no `Spec.Bound` theorem is needed.

The encoder and the decoder were run outside the build, on the input with
`Σ = [2, 3]`, `Q = π_{1}(σ_{0=5}(R₀)) ∪ σ_{0=0}({⟨7⟩})`,
`I = {R₀(5, 7), R₁(7, 7, 9), R₅(1)}` and `a = (7)` (76 elements). Decoding the presented
encoding gives back `Σ` and `Q` with the constants `5, 7, 9, 1` renamed to the ranks
`56, 57, 58, 55` of their elements. The fact `R₅(1)` becomes `R₂(55)`, its relation
symbol capped at `|Σ| = 2`. The decoder was also run on presented structures with
`k + 1` elements forming a chain of `k` product nodes, each with both arguments equal to
the next node, whose unfolding has `2^(k+1) − 1` nodes. It returns the query `{⟨0⟩}`
immediately, for `k = 2` and for `k = 60`. A structure in which `lt` holds everywhere
(ranks collide) decodes to `none`.

## Other choices

* The encoding's universe is a subtype of a `Finset` of descriptors rather than
  `Fin N`, so that relations are defined by pattern matching. The descriptors of facts
  carry the fact itself. This avoids a computable enumeration of the `Finset` of facts.
* The query is encoded as its syntax tree, one element per node. A node shared by
  several subexpressions is not merged.
* `Problem.Instance` carries the schema (see `Problem.NOTES.md`), so the schema is part
  of the encoding.

## Changes from the previous statement

The previous statement was rejected by the lint of the decoder (`previous/REPORT.md`).
The vocabulary `Language.maRA` and the well-formedness sentence `wfSentence` (`lt` is a
strict linear order) are unchanged. The changes are:

1. **The table (fault in `Spec.tableC`).** The previous table had type
   `∀ {n}, L.Relations n → (Fin n → ℕ) → Bool`. The decoder's version enumerated, with
   `Fintype.piFinset`, all `n`-tuples of elements with the given ranks, and the arity
   `n` was not fixed at the call. `Spec.Table` now holds only the unary and the binary
   relations, which are all the relations of the vocabulary. On the abstract side,
   `Spec.tableOf` says the same as before, restricted to those arities. The decoder now
   finds the unique element of each rank directly. Because it relies on that uniqueness,
   it first checks that the ranks are injective and returns `none` otherwise. Such
   structures are not well-formed, so `total` is unaffected. The problem on structures is
   unchanged by this item.
2. **The query reader (fault in `Spec.readNode`).** The previous reader unfolded the
   child links to depth `N`. On a structure whose nodes are shared by several parents
   (a chain of `k` product nodes, each with both arguments equal to the next one), the
   unfolding has `2^k` nodes, so the output itself was exponential. This could not be
   removed without changing the reading, so the problem on structures changed here.
   `Spec.readNode` is now a recursion on a budget (`Coding.Budget.fix`) of `N` node
   reads in total. Its argument is a node in `Fin (N + 1)` (`Spec.child`), and when the
   budget runs out the query read is `{⟨0⟩}`. On every structure whose child links from
   the root form a tree, which includes every encoded input, the new reading gives the
   same query as the old one. It differs only on structures with shared or cyclic child
   links. There the old reading produced the depth-`N` unfolding and the new one gives
   `{⟨0⟩}` once the unfolding exceeds `N` nodes.
3. **The key of the order (encoder).** The lint does not check the encoder for this
   statement, but the previous key `Spec.key` used `Encodable.encode` of paths and facts
   inside `Nat.pair`. That gives numbers whose bit length is exponential in the length of
   a path. The key is now a list of numbers compared lexicographically (see above). The
   order it induces on bit positions, schema symbols and list entries is the same as
   before. The encoder lint still reports the structural recursions `Problem.RAExpr.size`,
   `Spec.paths`, `Spec.qConsts` and `Spec.sub`, which each run in time polynomial in the
   query (one pass over the syntax tree, or along one path), but whose shape (two
   recursive calls, a recursive result under `Finset.image`) the linter does not accept.
   That side is not checked for this statement, so they were left as they are.

The proofs were adapted accordingly. `Spec.readNode_eq` shows that reading the node at
path `p` with a budget of at least `Spec.ncount q` (the number of nodes of the subquery
`q` at `p`) spends exactly `Spec.ncount q` units. `Spec.readStep` is the body of
`Spec.readNode` as a function of the recursive call, with `Spec.readNode_eq_fix : readNode
N t = Budget.fix (readStep N t)` by `rfl`. It is used in proofs only. The decoder writes
the body inline, as the lint requires.
