# Notes on `Spec.lean`

Statement, with the DescriptiveComplexity library, of Theorem 5.5 of Amarilli, Gatterbauer,
Makhija, Monet, *Resilience for Regular Path Queries: Towards a Complexity Classification*
(PODS 2025): "If L is four-legged then RES_set(L) is NP-hard". The concrete problem
(`Problem.Param`, `Problem.Instance`, `Problem.size`, `Problem.IsYes`) is the one of
`Problem.lean`; see `Problem.NOTES.md` for its modeling choices.

```lean
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.NP.Hard (Spec.wellFormed q ⊓ Spec.problem q)
```

`MainStatement` is stated, neither proved nor assumed. Everything else (`encoding_size`,
`faithful`, `decoding`, and the size bounds inside `encoding`) is proved, with no `sorry` and
only the standard axioms.

## Vocabulary (`Spec.L q`)

The vocabulary depends on `q` only through the alphabet size `n = q.alphabetSize`. Its
relation symbols are the constructors of `Spec.Rel n`:

| symbol | arity | meaning |
|---|---|---|
| `edge a`, one per letter `a : Fin n` | 2 | the fact `u →a→ v` |
| `other` | 2 | some fact `u →b→ v` whose label `b` is not a letter (`b ≥ n`) |
| `marked` | 1 | membership in the marked set, whose cardinality is the threshold `k` |

There are no function symbols (`instIsRelational`). Since the alphabet is fixed by `q`, one
binary relation per letter is a finite vocabulary, and it is the usual reading of a graph
database over Σ as a relational structure over a signature of binary relations.

## The problem on structures (`Spec.problem q`, `Spec.Holds`)

On a structure `A`, the database is the edge predicate `Edge q u a v` (the `edge a` facts).
`Holds q A` is the conjunction of

1. `Finite A` (cardinality thresholds are read on finite structures only);
2. no `other` fact (this is the `OnAlphabet` part of `Problem.IsYes`);
3. `ResAtMostIn q.lang (Edge q) k` with `k = |{x | marked x}|` (as `Set.ncard`): there is a
   set `C` of `edge` facts with `|C| ≤ k` such that the facts outside `C` contain no
   `L`-walk.

Walks (`WalkIn`, `HasWalkIn`, `SatisfiesIn`) mirror `Problem.WalkFrom`, `Problem.HasWalk`,
`Problem.SatisfiesRPQ`: a walk labeled `a₁⋯a_m` is a sequence of consecutive facts, nodes
and letters may repeat, and the empty word is labeled by the empty walk, which exists on
every structure, including the empty one (as `Problem.HasWalk D []` holds for every `D`).
The language `q.lang` is an arbitrary set of words, used as is; the semantics does not use
the four-legged hypothesis.

Isomorphism invariance is proved by transporting facts, walks and contingency sets along the
isomorphism.

## Encoding (`Spec.encoding q`)

The declared size is exactly `Problem.size` (`encoding_size` is `rfl`).

**Universe.** `Univ I = {x : ℕ // x ∈ adom I} ⊕ Fin (Problem.size I)`:

* the *node elements* are the nodes of the active domain `adom I` (nodes occurring as the
  source or target of some fact), kept as their own natural numbers. Only equality of nodes
  matters to the problem, and distinct nodes are distinct elements;
* the *padding elements* are `Problem.size I` further elements that occur in no fact.

The padding is there for the `le_card` bound (no compression). `Problem.size` counts the
binary lengths of every node, label and of `k`, which can be much larger than the number of
distinct nodes (for instance one fact `0 →0→ 2^1000`), so a universe made of the nodes alone
would be too small. With the padding, `Nat.card (Univ I) = |adom I| + size I`, hence
`size I ≤ card` (`le_card`, linear) and `card ≤ 2·|D| + size I ≤ 3·size I` (`card_le`,
linear), using `|adom I| ≤ 2·|D|` and `|D| ≤ size I` (each fact contributes at least 3 bits).
Elements that occur in no fact have no effect on walks or contingency sets.

**Relations** (`Spec.encRel`, a plain computable `def` returning `Bool`):

* `edge a (inl u) (inl v)` iff `(u, a, v) ∈ I.facts`; false when an argument is padding;
* `other (inl u) (inl v)` iff some fact `(u, b, v) ∈ I.facts` has `b ≥ n`; false when an
  argument is padding;
* `marked (inr j)` iff `j < cappedK I`; node elements are never marked.

**Labels.** A letter `a < n` is a relation symbol. Labels `b ≥ n` are not letters of Σ, and
any fact carrying one makes the instance a no-instance (`Problem.OnAlphabet`, see
`Problem.NOTES.md`). They are all recorded by the single relation `other`, which keeps the
endpoints of such facts but forgets the value of `b` (beyond `b ≥ n`). That value never
affects the answer. Every instance, including one with such labels, is encoded as a
well-formed structure.

**Threshold.** `k` is written in binary in `Problem.size`, so writing it in unary would break
`card_le` (`k` can be exponential in the size). The encoder therefore caps it first:
`cappedK I = min k |D|` where `D = I.facts`. The cap is polynomial (indeed `|D| ≤ size I`), and
it does not change the answer: a contingency set is a subset of `D`, so it has at most `|D|`
facts, and `RES_set(Q_L, D) ≤ k ⟺ RES_set(Q_L, D) ≤ min k |D|`. The capped value is written
in unary as the cardinality of the marked set, the initial segment `initSeg (size I)
(cappedK I)` of the padding (the library's unary convention, `DescriptiveComplexity.initSeg`),
which fits since `cappedK I ≤ |D| ≤ size I`.

**Faithfulness** (`Spec.faithful q`): for every instance `I`,
`Problem.IsYes q I ↔ (wellFormed q ⊓ problem q) (Univ I)`. Well-formedness always holds;
`OnAlphabet` corresponds to the absence of `other` facts; the `edge` facts are exactly the
facts of `D` (when `D` is on the alphabet), through the naming of node elements by their
numbers, which is injective; and the marked set has `cappedK I` elements. The general
correspondence between the concrete `Problem.ResilienceAtMost` on a `Finset` of facts and
`ResAtMostIn` on an edge predicate is `Spec.resilienceAtMost_iff`.

## Well-formedness (`Spec.wfSentence q = ⊤`)

Every finite structure of the vocabulary represents an instance, so no structure has to be
excluded and the well-formedness sentence is the true sentence `⊤`:

* elements become nodes, named by their index in the presentation `Fin card`;
* `edge a` facts become facts `(u, a, v)`;
* `other` facts become facts `(u, n, v)`, with the label `n = q.alphabetSize`, which is not a
  letter, so that the decoded instance is a no-instance exactly when the structure has an
  `other` fact;
* the threshold is the cardinality of the marked set, whatever elements it contains (marked
  nodes, unmarked padding, a marked set larger than the number of facts are all allowed:
  the semantics only reads the cardinality, and the concrete problem accepts every `k`).

Elements occurring in no fact (like the padding of encoded structures) are harmless: they
decode to nodes that occur in no fact, which do not appear in the instance at all. Hence
`wellFormed q` holds of every structure, and `wellFormed q ⊓ problem q` has the same
yes-instances as `problem q`; the conjunction is kept because `MainStatement` is required in
that form.

## Decoding (`Spec.decoding q`)

`Spec.decode q S = some ⟨decFacts q S, decK q S⟩` for every presentation `S`, computed from
the `Bool` tables: `decFacts` is the union of the images of the `edge` facts
`(u, a, v) ↦ (u.val, a.val, v.val)` and of the `other` facts `(u, v) ↦ (u.val, n, v.val)`,
and `decK` is the number of marked elements. It never returns `none`, so `total` holds
trivially (consistent with `wfSentence = ⊤`). `sound` states that the decoded instance is a
yes-instance of `Problem.IsYes q` iff the presented structure satisfies `problem q`; it is
proved with the same correspondence `Spec.resilienceAtMost_iff`, the naming of nodes being
`Fin.val`, which is injective.

The encoder and the decoder are plain computable definitions (compiled by
`scripts/CheckSpec.lean`). On a small example (alphabet size 2, facts `5 →0→ 7`,
`7 →1→ 100`, `7 →3→ 5`, `k = 1000`) the encoder gives `adom = {5, 7, 100}`,
`cappedK = 3`, `edge 0 (5, 7)`, `other (7, 5)`, and marks padding elements `0, 1, 2`; a
three-element presentation with one `edge 1` fact `0 → 1` and one marked element decodes
to `({(0, 1, 1)}, 1)`.

## Notion of hardness

`DescriptiveComplexity.NP.Hard P` is the library's notion: cofinal hardness, equivalent
(`DescriptiveComplexity.cofinalHard_iff`) to every problem of the library's NP (`Σ₁ᵖ`, the
problems definable in existential second-order logic) reducing to `P` by a relativized
first-order reduction with a linear order (`≤ʳᶠᵒ[≤]`). The statement is required in this
form, for every value `q` of the fixed part, i.e. for every alphabet size and every
four-legged language over it.
