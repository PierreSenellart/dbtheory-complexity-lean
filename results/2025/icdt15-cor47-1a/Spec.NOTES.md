# Notes on `Spec.lean`

`Spec.lean` states Corollary 4.7(1), first sentence, of ten Cate, Kolaitis, Lutz, *Query
Repairs* (“⪯^cod-generalization-existence is coNExpTime-complete”) for the problem of
`Problem.lean`, as

    def MainStatement : Prop := DescriptiveComplexity.coNEXPTIME.Complete (Spec.wellFormed ⊓ Spec.problem)

where `coNEXPTIME` is the library's `NEXPTIME.compl`. `MainStatement` is neither proved nor
assumed. Everything else (`encoding_size`, `faithful`, `decoding`) is proved. The only axioms
used are `propext`, `Classical.choice` and `Quot.sound`.

## Vocabulary (`Spec.L = Language.codGen`)

| symbol | arity | meaning |
|---|---|---|
| `pt p` | 1 | `p` is a point of the *ruler* |
| `lt p p'` | 2 | point `p` comes before point `p'` |
| `qry b` | 1 | `b` is the block of the query `q` |
| `pex b` | 1 | `b` is the block of a positive example (in `E⁺`) |
| `nex b` | 1 | `b` is the block of a negative example (in `E⁻`) |
| `inb a b` | 2 | `a` is an atom of the body (query block) or a fact (example block) of `b` |
| `arg o a` | 2 | `o` is an entry of the argument list of atom `a` |
| `tup o b` | 2 | `o` is an entry of the head (query block) or the tuple (example block) of `b` |
| `idx o p` | 2 | entry `o` is at position `rank p` of its list |
| `bit o p` | 2 | bit number `rank p` of the number carried by `o` is 1 |

`rank p` is the number of points before `p`. An atom carries its relation symbol, and an entry
carries a query variable or a database value.

**Query as a block.** A CQ `q(x̄) :- α₁,…,αₙ` and a data example `(I, ā)` have the same shape: a
list of atoms plus a list of numbers. So the query is encoded as one more block. Its body plays
the role of the facts and its head the role of the tuple. Block kinds are told apart by `qry`,
`pex` and `nex`.

## Encoding (`Spec.encoding`)

For an instance `x` (`size x` is `Problem.size x`), the universe `Spec.Univ x` is

    Fin (size x) ⊕ (blocks) ⊕ (atoms) ⊕ (argument entries) ⊕ (tuple entries)

* **Ruler.** There are `size x` points, ordered as numbers (`lt` is `<`).
* **Blocks.** `blocks x = (body, head) :: (E⁺ ++ E⁻)`. Block 0 is the query, blocks
  `1 … |E⁺|` are the positive examples, and the remaining ones are the negative examples.
* **Atoms.** There is one element per *list entry* of the body / of the facts of each example.
  Repeated atoms or facts get separate elements, because `Problem.size` counts every list entry.
* **Entries.** There is one element per list entry of each argument list, head and tuple. The
  entry at position `k` has `idx` to the point `k`. So list positions, and hence arities and
  tuple lengths, are written in **unary**, as sets of points.
* **Numbers in binary.** Every relation symbol, variable and value `n` has `bit o p_j` iff
  `Nat.testBit n j`. It is written in binary along the shared ruler.

### Why binary for the numbers, and why the ruler has `size x` points

The numbers of `Problem` are *names* (relation symbols, variables, values), and the semantics
compares them only for equality. `Problem.size` counts their binary length (`numSize`).

* **Unary was ruled out by the size bounds.** If a name `n` were the size of a marked set, the
  universe would have `n` elements while `size` grows like `log n`, which breaks `card_le`. A
  unary name would also turn name equality into equal cardinality, which is not first-order.
* **Capping was ruled out because it changes the answer.** Replacing a name by its minimum with
  a bound would merge distinct names.
* **Binary on a shared ruler.** Equality of the names carried by `o` and `o'` is the
  first-order formula `∀p (pt p → (bit o p ↔ bit o' p))`.
* **Ruler length.** The ruler has exactly `size x` points. This is enough for every number
  (`numSize n ≤ size x`, so `n < 2^(size x)`) and every list position (every list is shorter than
  `size x`). It keeps the size bounds linear:
  `size x ≤ card ≤ 2 · size x` (`card_le` with `c = 2, d = 1`, `le_card` with `c = 1, d = 1`).
  The non-point elements number `Σ_blocks (1 + #atoms + #arguments + tuple length)`, which is
  bounded by `size x` (`blockCount_le`, `blocks_sum`).

The encoder `relBool` is a plain computable `def`, and `encoding_size` holds by `rfl`.

## Semantics on structures (`Spec.problem`)

A structure `A` *represents* an instance `x` (`Spec.Represents`) when:

* `A` has exactly one query block, and that block represents `(q.body, q.head)`; and
* the `pex` blocks represent exactly the examples of `E⁺`, and the `nex` blocks exactly those of
  `E⁻`. Every example is represented by some block of its kind, and every block of that kind
  represents some example.

A block `b` represents a data example `e` (`BlockIs`) when:

* the facts of `e` (as a set) are exactly the atoms `α` represented by some `a` with `inb a b`;
  and
* the tuple of `e` is the list read off the `tup`-entries of `b`.

An element represents an atom (`AtomIs`) when it carries the relation symbol (`HasVal`) and its
`arg`-entries read as the argument list (`ListIs`). `ListIs r a l` says: position `i` of `l` is
`v` iff some `r`-entry of `a` is at position `i` (`AtPos`) and carries `v`.

`problem A := ∃ x, Represents A x ∧ Problem.IsYes x`.

* **Isomorphism invariance** holds because `Represents` is preserved by isomorphisms
  (`represents_iso`). Ranks are cardinalities of definable sets (`Nat.card`), so they are
  invariant too.
* **What a structure determines.** A structure fixes the numbers exactly, through the ruler
  order. It does not fix the order or the multiplicity of the atoms of a block, or of the
  examples in `E⁺` and `E⁻`. All instances it represents agree up to those (`SameInst`), and
  `Problem.IsYes` depends on these lists only through membership (`isYes_congr`). So `problem`
  is well-defined in this sense: on a well-formed structure it gives the answer of the instance
  the structure represents.
* `Problem.IsYes` already contains the paper's input conditions (safe query, consistent
  arities, example arity = query arity; see `Problem.NOTES.md`, choice 3). So structures that
  represent ill-formed annotated CQs are well-formed structures and no-instances, exactly as
  `Problem` treats those inputs. `wfSentence` only checks *structural* well-formedness.

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

`wfSentence` is a first-order sentence. Its meaning is `Spec.WF`, and `realize_wfSentence`
proves the two equivalent. It says:

1. there is exactly one `qry` element;
2. `lt` is a strict linear order on the points (irreflexive, transitive, total);
3. for `r ∈ {arg, tup}` and every `a`, the `r`-entries of `a` form a list (`ListWF`):
   * every entry has exactly one position point;
   * two distinct entries of `a` never share a position;
   * the positions used are downward closed (if an entry is at `p` and `p' < p`, some entry of
     `a` is at `p'`).

These conditions are exactly what makes a structure decodable. Nothing else is required:

* elements may have no role or several roles;
* an atom may belong to several blocks, and an entry to several atoms;
* `bit` / `idx` edges to non-points are ignored;
* bits at the top of the ruler may be anything.

Every such structure still represents an instance, and its answer is that instance's answer
(`represents_build`). Every encoded structure satisfies `wfSentence` (`wf_univ`), so `faithful`
holds for `wellFormed ⊓ problem`.

## Decoding (`Spec.decoding`)

`dec S` computes on a presentation `S : FinPresentation L`:

1. It checks well-formedness on the relation tables (`WFB`, definitionally `WF`), with a
   computable `Decidable` instance. If the check fails, it returns `none`.
2. Otherwise it returns `some (build S)`:
   * ranks are counted with `Finset.card`;
   * a number is assembled from its `S.card + 1` lowest bits with `Nat.ofBits` (Batteries),
     a fold over `Fin (S.card + 1)`; `bitB S o i` gives bit `i`;
   * each list has length = number of entries, and its `i`-th element is the value of the entry
     at position `i`;
   * the query is read off the (unique) `qry` block;
   * `E⁺` and `E⁻` list the `pex` / `nex` blocks in the order of `Fin S.card`.

`sound` follows from `represents_build` and `isYes_congr`. `total` holds because the check
succeeds on every presentation satisfying `wfSentence`.

The encoder and decoder are plain `def`s and compile (`scripts/CheckSpec.lean`). Decoding a
presentation of the encoding of a sample instance (outside the repository) returned that same
instance.

## Changes from the previous statement

The previous statement was rejected by the lint of the encoder and the decoder with one flag, on
the decoder: the helper `Spec.ofBits` was a structural recursion whose function argument changed
in the recursive call (`ofBits (fun i => f (i + 1)) k`).

* `Spec.ofBits` and its lemma are removed. `valB S o` is now
  `Nat.ofBits fun i : Fin (S.card + 1) => bitB S o i.1`, with `Nat.ofBits` from Batteries. It
  gives the same number as before: bits `0 … S.card` are read from the ruler, and all higher
  bits are `0`. The proof `hasVal_valB` now uses `Nat.testBit_ofBits`.
* Nothing else changed. The vocabulary, `problem`, `wfSentence` / `wellFormed`, the encoding,
  `faithful`, and the rest of the decoding are the same as in the previous statement.
* No `Coding.Budget` recursion or `Spec.Bound` certificate is needed. The lint reports no flag
  on either side, and `scripts/check.sh` prints `CHECK PASSED`.
