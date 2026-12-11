# Notes on Spec.lean

`Spec.lean` states Theorem 4.4 of the paper ("For any non-hierarchical SJF-BCQ Q, the
Bag-Set Maximization Decision problem for Q is NP-complete") over finite structures, using
the DescriptiveComplexity library. The concrete problem (`Problem.Param`, `Problem.Instance`,
`Problem.size`, `Problem.IsYes`) is the one of `Problem.lean`. Everything except
`MainStatement` is proved, with no `sorry` and no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`.

## Declarations

| Lean | Meaning |
|---|---|
| `Spec.L q` | The relational vocabulary for the query `Q` of `q` (below). |
| `Spec.problem q` | Bag-Set Maximization Decision for `Q`, on `L q`-structures. |
| `Spec.WF q A`, `Spec.wfSentence q`, `Spec.wellFormed q` | Well-formedness, as a predicate, as a first-order sentence (`realize_wfSentence`: they agree on every structure), and as a decision problem (`DecisionProblem.ofSentence (wfSentence q)`). |
| `Spec.encoding q`, `Spec.encoding_size q` | The encoding of instances; its size is exactly `Problem.size` (`rfl`). |
| `Spec.faithful q` | `IsYes q I ↔ (wellFormed q ⊓ problem q)` on the encoding of `I`, for every `I`. |
| `Spec.decoding q` | A computable decoder from well-formed presented structures to instances. |
| `MainStatement` | `∀ q, NP.Complete (Spec.wellFormed q ⊓ Spec.problem q)`; stated, not proved. |

## The vocabulary `L q`

`q` is fixed, so the vocabulary may depend on the query. Write `m` for the number of atoms
and `vars(Q)` for the variables. The relation symbols (`Spec.Rel q`) are:

* `inD`, `inDr` (unary): the element is a fact of `D`, resp. of `Dr`. An element with
  either relation is a *fact element*.
* `label_i` (unary, one per atom `i : Fin m`): the fact element is a fact of the relation
  `R_i` of the `i`-th atom.
* `arg_y` (binary, one per variable `y ∈ vars(Q)`): `arg_y(f, v)` holds when the tuple of
  fact element `f` maps `y` to value element `v`.
* `budget`, `target` (unary): two marked sets, whose sizes are the budget `θ` and the
  target `τ`.

There are finitely many symbols, all of arity 1 or 2. A tuple is given by one binary
relation per variable, not by one relation of arity `|X_i|` per atom. This follows the
paper, where an atom's variables `X` form a set with no order. It also handles nullary atoms
`R()`: such a fact element simply has no arguments.

## The problem on structures (`Spec.Holds`, `Spec.problem`)

A structure `A` is a yes-instance when there is a set `S` of elements such that

* every element of `D` is in `S`, and every element of `S` is a fact element
  (`D ⊆ S ⊆ D ∪ Dr`);
* `|S \ D| ≤ |budget|` (the repair cost, compared with `θ`);
* `|target| ≤` the number of maps `w : vars(Q) → A` such that for every atom `i` some
  `f ∈ S` with `label_i(f)` has `arg_y(f, w y)` for every `y ∈ X_i`.

The last count is `Q(S)` under bag-set semantics: the number of distinct satisfying
assignments. All cardinalities are `Nat.card`. The predicate is defined on every structure,
including ill-formed ones. It is isomorphism-invariant (`holds_of_iso`), so it is a
`DecisionProblem`. As in `Problem.IsYes`, the maximum over valid repairs is written as "some
valid repair reaches the target".

## Well-formedness (`Spec.WF`, `Spec.wfSentence`)

A structure is well-formed when:

1. every fact element has at least one label;
2. no fact element has two different labels;
3. a fact element labelled `i` has, for every variable `y` of atom `i`, some `v` with
   `arg_y(f, v)`;
4. … and that `v` is unique;
5. two fact elements with the same label and the same arguments on the atom's variables
   are equal (no duplicate facts).

The sentence is the conjunction of five first-order sentences. Each one is built with the
library's `fo%` syntax, using finite conjunctions or disjunctions over atoms and over the
variables of an atom. `realize_wfSentence` shows that it means exactly `WF`.

Choices:

* **Kept minimal.** `WF` only requires what decoding needs. It says nothing about
  non-fact elements: labels or arguments on them are allowed and are ignored by `problem`.
  An argument value may be any element. Value, budget, target and padding elements are not
  required to be disjoint sorts. Arguments of a fact element for variables outside its atom
  are allowed and ignored.
* **No duplicates (condition 5).** Two fact elements that carry the same fact would make the
  structural repair cost count the fact twice, while a concrete database is a set and counts
  it once. Condition 5 excludes such structures. The encoding never produces duplicates:
  a fact in both `D` and `Dr` is one element with both `inD` and `inDr`.
* **Junk instances.** `Problem.Instance` allows "facts" that are not over the schema of `Q`
  (relation index `≥ m`, or a tuple that is not a function on `X_i`), and `IsYes` rejects
  them. The encoder still creates a fact element for such a fact but gives it no label, so
  the encoding violates condition 1 (`enc_not_wf`). Junk instances are thus no-instances on
  both sides.

## The encoding (`Spec.encoding`)

For an instance `I = (D, Dr, θ, τ)`, the universe (`Spec.Univ q I`) is the disjoint sum of:

1. **fact elements**: one per fact of `D ∪ Dr` (the subtype of the finset);
2. **value elements**: one per value of the active domain `adom I`, i.e. every value in
   some (variable, value) pair of a fact of `D ∪ Dr`;
3. **budget elements**: `budgetCap I = min θ |Dr|` of them, all marked `budget`;
4. **target elements**: `targetCap q I = min τ (|D ∪ Dr| ^ m + 1)` of them, all marked
   `target`;
5. **padding elements**: `Problem.size I` of them, with no relation.

Relations (`Spec.encRel`, a `Bool`-valued computation):

* `inD(f)` iff `f ∈ D`; `inDr(f)` iff `f ∈ Dr` (only on fact elements);
* `label_i(f)` iff `f = (i, t)` and `t` is a tuple over `X_i` (i.e. `IsTupleOver`, decided
  by a local `Decidable` instance). A fact not over the schema of `Q` therefore has no
  label;
* `arg_y(f, v)` iff `v` is the value element of a value `a` with `(y, a)` in the tuple of
  `f`;
* `budget`, `target` hold exactly on the elements of blocks 3 and 4.

### Numbers: unary encoding with caps

Following the instructions, `θ` and `τ` are written in unary, as the sizes of the marked
sets `budget` and `target`. `Problem.size` counts them in binary, so writing them in unary
without a cap would make the universe exponential in the size and break the bound
`card_le`. Each is therefore first capped by a bound that is polynomial in the instance and
does not change the answer (`isYes_capped : IsYes q (capped q I) ↔ IsYes q I`, proved):

* **Budget:** `min θ |Dr|`. Every valid repair has `D' \ D ⊆ Dr`, so its cost is at most
  `|Dr|`. Hence `cost ≤ θ ↔ cost ≤ min θ |Dr|`.
* **Target:** `min τ (|D ∪ Dr| ^ m + 1)`. Every valid repair satisfies
  `Q(D') ≤ |D'| ^ m ≤ |D ∪ Dr| ^ m` (`bagSetValue_le`: a satisfying assignment is
  determined by the `m` facts it restricts to). If `τ` exceeds the cap, both `τ` and the cap
  are above every achievable value, so the answer is "no" either way. The cap is
  polynomial in the size because `m` is fixed by the parameter.

### Values and variable names

Values matter only up to equality: the problem is invariant under renaming values. Each
value is therefore one element, and its numeric name is not written in the structure.
Variable names and relation indices are fixed by `Q`, so they appear in the vocabulary
(`arg_y`, `label_i`) and not in the universe.

### Padding, and the size bounds

`Problem.size` counts the binary length of every relation index, variable name and value in
every fact, plus the binary lengths of `θ` and `τ`. The elements of blocks 1–4 do not grow
with these bit lengths: a single fact with a huge value has one fact element and one value
element but an arbitrarily large declared size. The library's no-compression bound
`le_card` (size polynomial in the universe) would then fail. Block 5 adds `size I` padding
elements, which carry no relation and are ignored by `problem` and by `WF`. With them:

* `le_card`: `size I ≤ |Univ|` (linear, `c = 1`);
* `card_le`: `|Univ| = |D ∪ Dr| + |adom I| + budgetCap + targetCap + size I`, where
  `|D ∪ Dr| ≤ size`, `|adom I| ≤ size` (every value occurrence costs at least one bit),
  `budgetCap ≤ |Dr| ≤ size`, and `targetCap ≤ |D ∪ Dr| ^ m + 1`. So
  `|Univ| ≤ 6 · (size + 1) ^ (m + 1)`.

`encoding_size` is `rfl`: the encoding's declared size is `Problem.size` itself.

## Faithfulness (`Spec.faithful`)

`Spec.Represents q A I φ ν Val` is a predicate saying that structure `A` represents the facts
of `I`. It has three parameters: a map `φ` from fact elements to facts (injective on fact
elements), a naming `ν` of value elements, and a set `Val` of value elements on which `ν` is
injective. Labels and arguments must agree with `φ` and `ν`, and every fact must be over the
schema of `Q`. `Represents.holds_iff` states that under this predicate, `problem` on `A`
coincides with `IsYes` for `I` once `θ` and `τ` are read as the sizes of the budget and
target sets. `Represents.wf` states that such a structure is well-formed.

The encoding of an instance whose facts are all over the schema satisfies `Represents`
(`enc_represents`), so it is well-formed and decided like the capped instance, which is
decided like `I`. The encoding of an instance with a junk fact is not well-formed, and `I`
is a no-instance.

## The decoding (`Spec.decoding`)

`Spec.dec` maps a presented structure (`FinPresentation`, universe `Fin n`) to
`Option Instance`. It is computable:

* it returns `none` unless the structure satisfies `WFp`. `WFp` is `WF` with every relation
  read from the presentation's `relBool` table; the two are definitionally equal
  (`wfp_iff`). `WFp` is decided by an explicit `Decidable` instance;
* the label of element `x` is the first atom `i` with `label_i(x)` (`List.find?`). The
  value of variable `y` in its tuple is the index of the first element `v` with
  `arg_y(x, v)`. So **values are renamed to element indices**: the decoded instance is
  equidecided with the structure but is not, in general, the instance that was encoded;
* `D` (resp. `Dr`) is the set of facts of the elements marked `inD` (resp. `inDr`).
  `θ` and `τ` are the numbers of `budget` and `target` elements. Padding and any other
  unmarked elements are dropped.

`sound` holds because a well-formed presentation `Represents` its decoded instance
(`dec_represents`). `total` holds because `wellFormed` implies `WFp`.

## Examples

At the end of `Spec.lean`, the query `Q() :- R(A), S(A, B), T(B)` is shown non-hierarchical
by `decide`. `#guard`s run the encoder on a small instance (declared size 34, universe of
43 elements, two `inD` elements, one budget element, three `arg_B` pairs). They also run the
decoder on a six-element presentation, recovering `D`, `Dr`, `θ = 1`, `τ = 1` up to value
renaming, and on an ill-formed one-element presentation, returning `none`.
