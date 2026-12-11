# Notes on `Spec.lean` (Lemma 5.4 of Standke & Kimelfeld, over finite structures)

`Spec.lean` restates the counting problems of `Problem.lean` as counting problems on finite
structures of the DescriptiveComplexity library. For each aggregate query `q : Problem.Param` it
gives a vocabulary, a counting problem, a first-order well-formedness sentence, an encoding of
`Problem.Instance` with its size and faithfulness proofs, and a computable decoding. It closes
with `MainStatement`. Everything except `MainStatement` is proved, with no `sorry` and no
axioms beyond `propext`, `Classical.choice` and `Quot.sound`. `MainStatement` is stated only.

## Declarations

| Declaration | Content |
| --- | --- |
| `Spec.shap`, `Spec.L q` | The vocabulary (below), the same for every `q`. `L` is an `abbrev` for `Spec.shap`, with an explicit `(L q).IsRelational` instance. |
| `Spec.problem q` | `Problem.count q` of the instance read off the structure (`instOfStr`), or `0` if that reading fails. |
| `Spec.wfSentence q`, `Spec.wellFormed q` | The well-formedness sentence and `DecisionProblem.ofSentence` of it. `Spec.WF` is the same condition as a Lean proposition (`realize_wfSentence`). |
| `Spec.encoding q`, `Spec.encoding_size q` | The encoder. Its size is `Problem.size`, by `rfl`. |
| `Spec.faithful q` | `CountFaithful` for `(problem q).restrict (wfSentence q)`. |
| `Spec.decoding q` | A `CountDecoding` whose decoder is `Spec.decode`. |
| `MainStatement` | `∀ q, SharpP.OneCallHard ((Spec.problem q).restrict (Spec.wfSentence q))`, exactly as required. |

## The vocabulary `shap`

| Symbol | Arity | Meaning |
| --- | --- | --- |
| `le` | 2 | Order of the bit positions (a linear order on well-formed structures). |
| `neg` | 1 | `neg(c)`: the constant `c` is negative. |
| `num` | 2 | `num(c, p)`: bit `p` of the numerator of `c`, in absolute value, is `1`. |
| `den` | 2 | `den(c, p)`: bit `p` of the denominator of `c` is `1`. |
| `rEndo`, `rExo` | 2 | `R(c, c')` is an endogenous / exogenous fact. |
| `sEndo`, `sExo` | 1 | `S(c)` is an endogenous / exogenous fact. |
| `rFact`, `sFact` | 2, 1 | The distinguished fact `f` is `R(c, c')` / `S(c)`. |

Every element of the universe is both a **constant** and a **bit position**. The rank of a
position is the number of positions strictly below it in `le`, and it is the exponent of the
position's place value. The library's `binNum` reads a set of positions as a natural number.

An element `c` denotes the rational `val c = ± bin(num(c, ·)) / bin(den(c, ·))`, with sign `−`
exactly when `neg(c)` holds. The instance read off a structure has:

* `Dⁿ` = `{R(val a, val b) | rEndo(a, b)} ∪ {S(val b) | sEndo(b)}`;
* `Dˣ` = the same with `rExo` and `sExo`;
* `f` = the unique element of `{R(val a, val b) | rFact(a, b)} ∪ {S(val b) | sFact(b)}`.

## The counting problem `problem q`

`problem q` attaches to a structure `A` the number `Problem.count q I`, where `I` is the
instance read off `A` (`instOfStr`). The number is the `Nat.pair` encoding of the Shapley
value that `Problem.lean` defines (see `Problem.NOTES.md`). The count is computed from the
structure and is never written into it.

The reading is defined for every structure, well formed or not:

- **Non-singleton distinguished facts.** If the set of distinguished facts read off `A` is not
  a singleton, the count is `0`.
- **Order.** Ranks are defined for any relation `le`, linear or not.
- **Infinite structures.** An infinite set of facts is read as `∅`. Only finite structures
  matter to the library.

Isomorphism invariance holds because the instance read off a structure depends only on the
sets of facts. Those sets are built from the values of the elements, and an isomorphism
preserves values (`binNum_equiv`).

Only the restriction `(problem q).restrict (wfSentence q)` enters `faithful` and
`MainStatement`. That restriction is `0` on structures that are not well formed.

## Well-formedness (`wfSentence`)

`wfSentence` is a first-order sentence, the conjunction of:

1. **Linear order.** `le` is a linear order (the library's `linOrdSentence`). Positions then
   have distinct ranks `0, …, n−1`, so `bin` is genuine binary notation.
2. **Nonzero denominators.** Every element has some `den` bit: `∀ c ∃ p, den(c, p)`. So every
   element denotes a well-defined rational `num/den` with `den > 0`.
3. **Exactly one distinguished tuple.** Some tuple is marked by `rFact` or `sFact`, two
   `rFact`-tuples are equal, no element is in `sFact` when a pair is in `rFact`, and two
   `sFact`-elements are equal.

What a well-formed structure may still contain:

- **Fractions not in lowest terms.** Such an element denotes the rational number `num/den`.
  Lean's `ℚ` normalises it.
- **Equal values.** Distinct elements may denote the same rational. The facts are read as sets,
  so facts that coincide merge, just as `Problem.Instance` stores `Finset`s.
- **Unused elements.** Elements that occur in no fact are allowed. They only serve as positions.
- **Overlapping or missing facts.** A fact may be marked both endogenous and exogenous, and the
  distinguished fact need not be endogenous. `Problem.Instance` can express both, and
  `Problem.count` gives `0` there.

Every well-formed structure therefore represents a `Problem.Instance`. Conversely, every
instance is encoded by a well-formed structure (`wf_enc`).

## The encoding (`encoding q`, the same for every `q`)

For an instance `I`:

- **Universe.** `Fin (Problem.size I)`, with `le` its natural order.
- **Constants.** The distinct constants of `I` (from `Dⁿ`, `Dˣ` and `f`) are sorted
  increasingly (`constList`, `Finset.sort`). The `i`-th constant is the element `i`.
- **Numbers.** For the element of constant `v`, `neg` holds iff `v < 0`. `num(i, p)` is
  `Nat.testBit |v.num| p` and `den(i, p)` is `Nat.testBit v.den p`, where `v.num / v.den` is
  Lean's lowest-terms form.
- **Unused elements.** The elements past the constants denote `0`: no `neg`, no `num` bit, and a
  single `den` bit at position `0` (denominator `1`). They satisfy clause 2 of well-formedness.
- **Facts.** `rEndo(i, j)` holds iff `R(vᵢ, vⱼ) ∈ Dⁿ`, and likewise for the other five fact
  relations. `rFact(i, j)` holds iff `R(vᵢ, vⱼ) = f`, and `sFact(i)` iff `S(vᵢ) = f`.

The universe has enough room for this:

- **Constants.** There are at most `Problem.size I` distinct constants (`card_consts_le`). Each
  fact `R(a, b)` (resp. `S(b)`) has at most 2 (resp. 1) constants and size at least 3 (resp. 2).
- **Bits.** Every numerator and denominator has at most `ratSize v ≤ Problem.size I` bits
  (`ratSize_le_size`), so its value is below `2 ^ Problem.size I`.

**Size bounds.** The universe has exactly `Problem.size I` elements, so both `card_le` and
`le_card` hold linearly, with constant 1. The extra elements beyond the constants and bits pad
the universe by at most a linear amount.

**Computability.** `relB`, the encoder's relations, is a plain `def`. It sorts a `Finset ℚ`,
indexes a list, computes `Nat.testBit`, and decides membership in `Finset Fact`, which has
decidable equality.

**Faithfulness.** On an encoded instance:

- each element of constant `v` has `val = v` (`val_eq`, via the library's
  `binNum_fin_of_testBit`);
- the sets of facts read off are `I.endo`, `I.exo` and `{I.fact}`;
- the structure is well formed.

So `(problem q).restrict (wfSentence q)` returns `Problem.count q I`.

### Unary versus binary

The only numbers in an instance are its constants, which are arbitrary rationals.
`Problem.size` measures them by their binary length. A unary representation, as the size of a
marked set, would put about `2^k` elements on a constant of bit length `k`, which breaks the
`card_le` bound. Capping is not an option either:

- for `Avg ∘ τ_ReLU`, the Shapley value depends on the exact values of the positive
  `x`-constants;
- for both queries, it depends on equalities between constants.

Replacing a constant by its minimum with a polynomial bound would change the answer. So
numerators and denominators are written in binary on the ordered positions.

The count itself (the `Nat.pair` code of the Shapley value) is not part of the input. It is
the output of the counting problem, so no encoding of it is needed.

### One encoding for all `q`

For `Qnt_q ∘ τ_{>0}`, the value depends only on the signs of the constants and the equalities
between them. The same faithful binary encoding is still used for every `q`, so that a
structure determines the instance itself and not just its answer. The vocabulary, the
well-formedness sentence and the encoder do not depend on `q`; only the count does.

## The decoding (`decoding q`)

`decode` (all its parts are plain `def`s) reads a `FinPresentation` in four steps:

1. **Check.** It checks the well-formedness condition by `decide` over `Fin card` (`wfD`); it
   returns `none` if the check fails.
2. **Values.** It computes each element's value (`valD`), with ranks given by counting the
   positions strictly below in the presented order (`binD`).
3. **Facts.** It computes `Dⁿ` and `Dˣ` as images of the marked tuples (`factsD`).
4. **Distinguished fact.** It finds the distinguished fact with `List.find?`: the first
   `rFact` pair, or else the first `sFact` element (`factD`).

- **`sound`.** The computed values and sets equal those of the semantics (`val_eqD`,
  `factsOf_D`), and on a well-formed presentation the distinguished set is the singleton found.
  So the decoded instance has the count of the presented structure.
- **`total`.** A presentation satisfying `wfSentence` passes the check, and its existence
  clause makes `factD` succeed.

A test (outside the project) encodes small instances, decodes them back, and recovers them
exactly. It also confirms that a presentation with several distinguished facts is rejected.
