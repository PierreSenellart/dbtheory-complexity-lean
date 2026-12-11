# Notes on `Spec.lean`

`Spec.lean` states Theorem 3.3 of Standke–Kimelfeld (*Tractability Frontiers of the
Shapley Value for Aggregate Conjunctive Queries*) over finite structures, using the
DescriptiveComplexity library. The concrete problem is the one in `Problem.lean`.
For a fixed parameter `q : Problem.Param` (a schema and an AggCQ
`A = α ∘ τ ∘ Q` restricted as in the theorem), the input is an `Instance`
`(Dⁿ, Dˣ, f)` and the output is
`Problem.count q I = |Dⁿ|! · Shapley(f, A)[D] / α({{c}})`, or `0` on invalid
instances. `Problem.NOTES.md` explains why this natural number determines the
rational value, and is determined by it, in polynomial time.

The statement is

    def MainStatement : Prop :=
      ∀ q, DescriptiveComplexity.SharpP.OneCallHard ((Spec.problem q).restrict (Spec.wfSentence q))

That is: for every parameter, the counting problem restricted to well-formed
structures is `#P`-hard under the library's one-call reductions. These are an
interpretation followed by a post-processing term, the library's logical counterpart
of a single `#P` oracle call. `MainStatement` is neither proved nor assumed.
Everything else is proved, using only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Vocabulary `Spec.L q`

The relation symbols of arity `n` (the inductive type `Spec.Rel q n`) are:

| Symbol | Arity | Meaning |
|---|---|---|
| `rel endo i _` | arity of the `i`-th schema relation `R` | tuples `a⃗` with `R(a⃗) ∈ Dⁿ` |
| `rel exo i _` | same | tuples `a⃗` with `R(a⃗) ∈ Dˣ` |
| `rel fact i _` | same | tuples `a⃗` with `R(a⃗) = f` |
| `cst j _` | 1 | the element standing for the `j`-th constant of `qConsts q` |
| `invalid _` | 1 | marks every element if some listed fact is not over the schema |

There are no function symbols, so `(L q).IsRelational` holds.

* `qConsts q` lists the constants that occur in the atoms of `Q`, without
  repetitions. The arity is a parameter of `Rel`, not an index; each constructor
  carries a proof that its arity is `n`. This avoids dependent elimination problems.
  `rRel`, `rCst` and `rInvalid` are the symbols at their own arities.
* There is one triple of relations per relation of the schema, indexed by its
  position in `q.schema`. Its arity is the schema arity, which may be `0`.
* The schema and the query are part of the vocabulary, as they belong to the fixed
  part. Relation names do not appear in the structure: the relation symbol carries
  them.

## Encoding `Spec.encoding q`

**Universe.** The universe of instance `I` is `Fin (Problem.size I)`. Its
cardinality is exactly the declared size, so both size bounds (`card_le` and
`le_card`) hold with constant 1 and degree 1. `encoding_size` is `rfl`.

**Elements.** `adomList I` lists the distinct constants of all listed facts (`Dⁿ`,
then `Dˣ`, then `f`). Element `j < |adomList I|` stands for the `j`-th of these
constants. The remaining elements are padding: element `j` stands for
`fresh q I + j`, where `fresh q I` is larger than every constant of the instance and
of the query. This is `elemConst`, an injective map from the universe to `Const`.
The constants of an instance fit: `|adomList I| ≤ size I`, because every
occurrence of a constant contributes at least 1 to `factSize`.

**Relations** (`encRel`, a `Bool`-valued computation):

* `rel s i x`: holds iff the fact `(name of i, [elemConst (x 0), …])` is in the
  list of kind `s`. That list is `I.endo`, `I.exo`, or `[I.fact]`. The list of
  constants has the length `arity q i` of the relation (fixed by the parameter).
  It is built with `List.ofFn` over `Fin (arity q i)`, with the tuple `x` read
  through `Fin.cast` along the equation `arity q i = n` carried by the symbol.
* `cst j x`: holds iff `elemConst (x 0)` is the `j`-th constant of `qConsts q`.
  Padding elements are never marked, since their constants are above every query
  constant.
* `invalid x`: holds (for every `x`) iff some fact of `I.endo ++ I.exo ++ [I.fact]`
  is not over the schema. A schema check is `(R, k) ∈ q.schema`.

### Why constants are elements, and why there is padding

The value of a constant matters only through equality: with other constants of
the database, and with the constants of `Q`. `gCount_ren` proves that the count is
invariant under every injective renaming of the domain that preserves the
interpretation of the query's constants. So constants are encoded as elements, the
standard reading of a database as a finite structure. Elements that stand for
query constants are marked by `cst`. No number is encoded in unary, because the
problem uses no numeric value of a constant. A unary encoding of the constants
themselves would also break `card_le`, because `Problem.size` counts constants in
binary. Numbers do not need to be capped either.

`Problem.size` measures constants in binary. With one element per distinct
constant, an instance with few but huge constants would have a universe much
smaller than its size, and `le_card` would fail. So the universe is padded to
exactly `size I` elements. The padding elements are isolated: they occur in no
relation, are marked by no constant, and do not change the count. Duplicate
facts in the lists also count in the size, and are absorbed the same way.

### Facts not over the schema

A fact whose relation name is not in the schema, or whose arity is wrong, cannot be
represented by the vocabulary. The encoder marks such instances with `invalid`, and
the well-formedness sentence rejects them. Problem.count is `0` on them because
they are not `Valid`. The restricted problem is also `0` on them, because they
fail the sentence. The other two ways to be invalid are represented by the
structure itself, and the sentence rejects them:

* a fact in both `Dⁿ` and `Dˣ`;
* `f ∉ Dⁿ`.

## The counting problem `Spec.problem q`

The concrete definitions of `Problem.lean` are restated over an arbitrary domain
`Δ` (section `Generic`):

* `TermMatch`, `GHom`, `GAnswers`: homomorphisms and `Q(D)`. The query's constants
  are interpreted by a relation `κ : Const → Δ → Prop`.
* `gAgg`: `α(replicate |Q(D)| c)`, which is `α({{τ(t⃗) | t⃗ ∈ Q(D)}})` for `τ ≡ c`.
* `gCount q κ Dn Dx f`:
  `⌊|Dⁿ|! · shapley Dⁿ (C ↦ A(C ∪ Dˣ) − A(Dˣ)) f / α({{c}})⌋₊`. It uses
  `Problem.shapley` itself.

`count_eq` proves that `Problem.count q I` equals `gCount` with `Δ = Const`, constants
interpreted by themselves (`natConst`), and `Dⁿ`, `Dˣ`, `f` from `I`, on valid
instances. The proof goes through `Problem.coe_answersFin`.

On a structure `A`:

* `strFacts q A s` is the finite set of facts `(name of R, [a₁, …, a_k])` with
  `rel s R (a₁, …, a_k)`.
* `StrConst q A k a` holds iff `a` is marked by a `cst` symbol of a position of
  `qConsts q` holding `k`.
* `countOn q A` is `0` on an infinite structure. On a finite structure it is the
  sum, over the facts `f` of kind `fact`, of
  `gCount q (StrConst q A) (strFacts endo) (strFacts exo) f`.
* `problem q` packages `countOn` with its isomorphism invariance (`countOn_iso`).

The sum over the facts of kind `fact` makes the definition choice-free on all
structures. On well-formed structures exactly one such fact exists, so the sum
has one term.

## Well-formedness `Spec.wfSentence q`

`WF q A` has eight fields, and `wfSentence q` expresses them in first-order logic
(`realize_wfSentence`):

1. no element is `invalid`;
2. each `cst j` marks at most one element;
3. no element is marked by two different `cst` symbols;
4. for each relation, no tuple is both `endo` and `exo`;
5. some tuple of some relation is `fact`;
6. no two tuples of two different relations are both `fact`;
7. two `fact` tuples of the same relation are equal;
8. every `fact` tuple is also `endo`.

The sentence is a finite conjunction, indexed by the schema relations, the query
constants, and the pairs of distinct ones, of universal or existential closures
of quantifier-free formulas (`allS` and `exS` close a formula whose free variables
lie in a finite type). `wellFormed q` is `DecisionProblem.ofSentence (wfSentence q)`.

Every encoded valid instance satisfies the sentence (`wf_of_valid`), and every
encoded invalid instance violates it (`not_wf_of_not_valid`). Conversely, every
nonempty well-formed structure decodes to a valid instance with the same count (see
below), so the sentence cuts out exactly the structures that represent instances.
Isolated elements are allowed, and so are query constants that occur in no fact.

## Faithfulness `Spec.faithful`

For a valid `I`, the encoding is well-formed, so the restricted problem equals
`countOn`. The map `elemConst` sends the encoded `endo`, `exo` and `fact` facts onto
`I.endo.toFinset`, `I.exo.toFinset` and `{I.fact}` (`enc_strFacts`). It also matches
the `cst` marks with the constants of `Q` (`enc_strConst`). `countOn_eq` then
transfers the count along this injective renaming. For an invalid `I`, the
encoding is not well-formed, so both sides are `0`.

## Decoding `Spec.decoding q`

The decoder `decode` is a plain computable function on `FinPresentation (L q)`. It
returns `none` unless the presentation is nonempty and satisfies `WF`. `WF` is
decided by finite enumeration (`decWF`). The enumeration goes through `wf_iff'`,
which states `WF` with every pair of distinct positions (of the schema, or of
`qConsts q`) quantified one position at a time: `∀ i i', i ≠ i' → …`. The
quantifiers range over `Fin q.schema.length`, `Fin (qConsts q).length`, tuples
`Fin (arity q i) → Fin S.card` and `Fin 1 → Fin S.card`. These are
`S.card ^ arity q i` tuples, a polynomial in the number of elements for a fixed
parameter. Instance synthesis needs `synthInstance.maxSize` to be raised.
Otherwise:

* element `j` is named `decConst S j`. This is the `m`-th constant of `qConsts q`
  for the first `m` whose `cst m` marks `j`. If no such `m` exists, it is
  `sum(qConsts q) + 1 + j`, which is distinct for distinct elements and above every
  query constant.
* `decFacts S s` lists, for each schema relation and each tuple in that relation of
  kind `s`, the fact with the named elements. Tuples are enumerated by
  `allTuples S k`, the list of all `Fin k → Fin S.card`. It is the image of
  `List.finRange (S.card ^ k)` under `finFunctionFinEquiv.symm`, which reads a
  number below `S.card ^ k` as its `k` digits in base `S.card`. There is no
  recursion. `mem_allTuples` shows that every tuple is listed.
* the instance is `⟨decFacts endo, decFacts exo, first of decFacts fact⟩`.

Soundness: under `WF`, `decConst` is injective (`decConst_injective`), the decoded
instance is valid (`decode_valid`), and all facts of kind `fact` coincide
(`decFacts_fact_eq`). So `countOn_eq` gives `Problem.count q I = problem q (Fin n)`.
Totality: under `WF`, `decFacts S fact` is nonempty.

The decoded instance need not re-encode to an isomorphic structure: for example,
the padding may differ. The counts agree, which is all `CountDecoding` asks for.

## Computability

`encRel` and `decode` are plain `def`s; `scripts/CheckSpec.lean` compiles both.
The linter of `scripts/CodingLint.lean` flags nothing in either of them:

* every enumeration in the decoder is over `Fin c` for a fixed `c` (positions
  of the schema, of `qConsts q`, arities), over `Fin S.card`, or over tuples
  whose domain is `Fin (arity q i)` for a position `i` of the schema, which is
  fixed;
* the only range whose bound is not fixed is `List.finRange (S.card ^ arity q i)`,
  a count to a fixed power;
* there is no recursion: no `Coding.Budget.fix` is needed, and there is no
  theorem in `Spec.Bound`.

The decoder was run with `#eval` on a small parameter in a scratch file, not
kept in the project. The parameter was `Q() ← R(x), S(x,y), T(y,7)` (proof
fields stubbed, as they are erased) and the encoded instance was
`Dⁿ = {R(3), S(3,4), T(4,7)}` with `f = R(3)`:

* the decoded instance is `Dⁿ = {R(10), S(10,8), T(8,7)}`, `f = R(10)`. The
  constants `3` and `4` are renamed and the query constant `7` is kept. The
  decoded instance is valid;
* an instance with an off-schema fact decodes to `none`.

## Changes from the previous statement

The previous statement was rejected by the linter on its decoder (see
`previous/REPORT.md`). The vocabulary `L q`, the problem `problem q`, the
well-formedness condition `WF` and the sentence `wfSentence q`, the universe and
relations of the encoding, and the decoded instance are all unchanged. What
changed:

1. **`allTuples`.** It used to be a structural recursion on the arity. The
   result of the recursive call was used under a function
   (`(allTuples k n).map (Fin.cons a)` inside a `flatMap`), and the range was
   over a bound `n` that the linter did not recognize as a count. It is now a
   single `List.finRange (S.card ^ k)` mapped through
   `finFunctionFinEquiv.symm`. It takes the presentation `S` instead of a
   number `n`, so the base of the power is `S.card`, a count, and the exponent
   is the fixed arity at each call.
2. **`decWF`.** It used to decide `WF` through `wf_iff`, which quantifies over
   the subtypes `{p : Fin _ × Fin _ // p.1 ≠ p.2}`. The tuples
   `Fin (arity q p.1.1) → _` then had a domain that depended on a variable
   which the linter did not see as fixed. It now decides the equivalent
   statement `wf_iff'`, with the two positions of a pair quantified separately
   over `Fin q.schema.length` (or `Fin (qConsts q).length`) and their
   distinctness as a hypothesis.
3. **`encRel`** (encoder side, which a hardness statement does not need to
   pass the linter). The list of constants of a tuple is built over
   `Fin (arity q i)` instead of `Fin n`, through `Fin.cast`. The relation it
   computes is the same, and the encoder is no longer flagged either.

`wfSentence` was not touched: `wf_iff'` is used only to decide `WF` in the
decoder.
