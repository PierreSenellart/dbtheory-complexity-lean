# Notes on `Spec.lean`

`Spec.lean` states Proposition 7.6 of the published paper (Proposition 7.5 of the full version),
"The resilience problem for the language ab|bc|ca is NP-hard", as

    def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)

over the vocabulary `Spec.L`. It also provides an encoding of the concrete instances of
`Problem.lean` that is proved faithful, and a computable decoding of the well-formed structures.
`MainStatement` is neither proved nor assumed. Everything else is proved, with no `sorry` and
no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. `scripts/check.sh` prints
`CHECK PASSED`.

## Vocabulary `Spec.L`

| Symbol | Arity | Meaning |
|---|---|---|
| `edgeA`, `edgeB`, `edgeC` | 2 | `edgeℓ(x, y)`: the fact `x →ℓ y` is in the database |
| `budget` | 1 | `x` is a *budget token*; the number of tokens is the bound `k` |

`Spec.edgeRel : Letter → L.Relations 2` picks the edge symbol of a letter, and
`Spec.budgetRel` is the budget symbol. `L` is relational: it has no function symbols.

Choices:
- **Facts as binary relations, one per letter.** A graph database is a set of labeled edges, so
  each letter gets one binary relation. A relation is a set, so the set semantics (no duplicate
  facts) is built in. Representing facts as universe elements would have needed a
  well-formedness axiom forbidding duplicates.
- **Nodes are not marked.** An element counts as a node only through the facts it occurs in. An
  element with no fact and no budget mark is padding. Padding cannot be told apart from an
  isolated node, and neither affects resilience.
- **The bound is a marked set of separate elements** (unary). It cannot be a marked set of
  nodes: resilience can reach |D|, and |D| can be about 3·|nodes|², which is more than the number
  of nodes.

## The problem on structures (`Spec.problem`)

For any node type `N` and any `F : Set (N × Letter × N)`:
- `HasLWalk F` copies `Problem.Satisfies Problem.L` with nodes in `N`. It asks for a list of
  facts of `F` in which each fact starts where the previous one ends, labeled by a word of
  `Problem.L`. For `N = ℕ` and a `Finset`, the two agree by `Iff.rfl` (`Spec.hasLWalk_coe`).
- `ResAtMost F b` says that some `C ⊆ F` with `C.encard ≤ b` leaves `¬ HasLWalk (F \ C)`, so
  the set-semantics resilience is at most `b`. `Spec.isYes_iff` proves that `Problem.IsYes (D, k)`
  is exactly `ResAtMost ↑D k`.

On an `L`-structure `A`:
- `facts A` is the set of triples `(x, ℓ, y)` with `edgeℓ(x, y)`;
- `budgetSet A` is the set of budget tokens;
- `ResHolds A := ResAtMost (facts A) (budgetSet A).encard`, so the resilience of the facts of
  `A` is at most the number of budget tokens.

`problem` bundles `ResHolds` with its proof of isomorphism-invariance (`Spec.resHolds_iso`).
Cardinalities are `Set.encard` values in `ℕ∞`. That keeps the definition meaningful, and
isomorphism-invariant, on infinite structures too, although only finite structures matter.
On structures that are not well-formed, `problem` still reads every edge and every budget
token. A token may then also be a node.

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

    ∀ x y, budget(x) → ¬edgeA(x,y) ∧ ¬edgeA(y,x) ∧ ¬edgeB(x,y) ∧ ¬edgeB(y,x) ∧ ¬edgeC(x,y) ∧ ¬edgeC(y,x)

This says that no budget token is an endpoint of a fact (`Spec.realize_wfSentence`). It carves
the universe into two disjoint kinds, budget tokens and everything else (nodes and padding), as
in every encoded structure. `wellFormed := DecisionProblem.ofSentence wfSentence`.

Encoded structures also satisfy two properties that are not first-order: the number of tokens
is at most the number of facts, and the padding has an exact size. `wfSentence` does not
include them. `problem` is defined on every structure anyway, so no further condition is needed.

## Encoding (`Spec.encoding`)

An instance `i = (D, k)` is encoded on the universe

    Univ i = {v // v ∈ nodes D} ⊕ Fin (min k |D|) ⊕ Fin (Problem.size i)

- `nodes D` lists the tails and heads of the facts of `D`. An element `⟨v, _⟩` represents node
  `v`. `edgeℓ(⟨v,_⟩, ⟨v',_⟩)` holds iff `(v, ℓ, v') ∈ D` (`Spec.edgeBool`), and edges never touch
  the other two summands.
- `Fin (min k |D|)` holds the budget tokens, the only elements marked `budget`
  (`Spec.tokenBool`). This writes **k in unary, capped at |D|** (`Spec.cap`). The cap is needed
  because `Problem.size` counts `k` in binary, so `k` itself in unary would break the
  no-padding bound `card_le`. Capping keeps every answer, because a contingency set is a subset
  of `D` and therefore has at most |D| facts. Formally,
  `ResAtMost F (min b F.encard) ↔ ResAtMost F b` (`Spec.resAtMost_min_encard`). The bound |D| is
  polynomial in the size, since `|D| ≤ Problem.size i` (`Spec.card_db_le_size`).
- `Fin (Problem.size i)` holds unmarked padding elements. They are needed for the
  no-compression bound `le_card`. `Problem.size` counts the bit lengths of node names and of `k`,
  which can be arbitrarily large while |D| stays small, for example a single fact between two
  huge node names, or `D = ∅` with a huge `k`. The structure does not represent node names (a
  decision problem only sees structures up to isomorphism) or the bits of `k` above the cap.
  The padding keeps the universe at least as large as the declared size. It also makes the
  universe nonempty, since `Problem.size i ≥ 1`.

Size bounds, proved when `encoding` is built:
`Nat.card (Univ i) = |nodes D| + min k |D| + size i`, with `|nodes D| ≤ 2|D|` and
`|D| ≤ size i`. This gives `card ≤ 4 · (size i + 1)` (`card_le`) and `size i ≤ card + 1`
(`le_card`). Both bounds are linear. `encoding.size = Problem.size` holds by `rfl`
(`Spec.encoding_size`).

The encoder `Spec.relBool` is a plain computable `def`. It decides membership in the `Finset`
`D` and pattern-matches on the summands. The universe has computable `Fintype` and
`DecidableEq` instances. A small instance was evaluated with `#eval` in a scratch file (not part
of the project): `D = {0 →ᵃ 1, 1 →ᵇ 2, 2 →ᶜ 0}` and `k = 1000` give size 21, 3 budget tokens,
and a universe of 27 elements.

**Faithfulness** (`Spec.faithful`): every encoded structure is well-formed (`Spec.wf_enc`).
`problem` holds on it iff `Problem.IsYes i`. The proof has two steps. First, the facts of the
encoded structure map onto `D` by naming each node element with its node
(`Spec.nodeName`, `Spec.db_eq_image`), and this map is injective on the nodes
(`Spec.nodeName_injOn`). Second, resilience transports along such maps
(`Spec.resAtMost_image`), and the budget set has `encard = min k |D|`
(`Spec.budgetSet_enc_encard`).

## Decoding (`Spec.decoding`)

`Spec.decode : FinPresentation L → Option Problem.Instance` is computable:
- it returns `none` when the presentation is not well-formed. `Spec.wfBool` decides `wfSentence`
  on `Fin card`, so `none` is exactly the junk case;
- otherwise it returns `(decFacts S, decBound S)`. The facts are the edges of the presentation,
  each node `x : Fin card` named by its index `x.val`, and the bound is the number of budget
  tokens. Padding and isolated elements leave no trace.

Soundness (`Spec.decode_sound`) uses the same transport lemma, with `Fin.val` as the injective
node map. Totality (`Spec.decode_total`) turns `wfSentence` into `wfBool S = true`. A scratch
`#eval` (not part of the project) decoded a 4-element presentation with edges `0 →ᵃ 1`, `1 →ᵇ 2`
and one budget token into 2 facts with `k = 1`. Moving the token onto a node made the decoder
return `none`.

## Other choices

- `Spec` adds a `Fintype` instance for `Problem.Letter`, defined in `Spec.lean`. `Problem.lean`
  is unchanged. The decoder's enumeration over triples and `wfBool` use this instance.
- `wfSentence` and `wellFormed` are `noncomputable`, as the library's `Formula.iAlls` is. They
  are propositions about structures, not part of the encoder or the decoder.
- The words of `Problem.L` all have length two, so a walk labeled by one of them is a pair of
  consecutive facts (`Spec.hasLWalk_iff`). The definitions use general walks, matching
  `Problem.lean`. The pair form is used only inside the proofs of faithfulness and decoding.
