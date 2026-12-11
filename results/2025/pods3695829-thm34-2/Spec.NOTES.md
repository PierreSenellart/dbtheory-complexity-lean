# Notes on `Spec.lean`

`Spec.lean` states Theorem 3.4, item 2, of Calautti, Livshits, Pieris and Schneider, *Below and Above
Why-Provenance for Datalog Queries* (PODS 2024): for each PT ∈ {ALL, NR, UN},
WhyMinimal_PT[LDat] is NL-complete in data complexity. The fixed part `q : Problem.Param` is the class
PT together with the linear Datalog query Q = (Σ, R). The measured part `Problem.Instance` is (D, t̄, D′).
`MainStatement` is stated, not proved.

## Changes from the previous (rejected) statement

The linter rejected the previous statement with one flag on the encoder: in `Spec.relBool`, the old
`Spec.factBool` received `P.arity` as the implicit length `n` of the tuple `x̄`, and the linter requires
`n` to be a count there. The old `factBool` had used `n` as an iteration bound: it decided
`∀ j : Fin n, (x j).isLeft` and built `List.ofFn (fun j : Fin n => …)`. The linter cannot read
`P.arity` as a count or as fixed, because `P` is a variable of the `match` on the relation symbol, of type `Pred`.

The only change is to the body of `Spec.factBool`. It no longer ranges over `Fin n`: it goes through the facts of
D (or D′) and, for each fact, through its list of arguments (`List.zipIdx`, `List.all`, with the test
`Spec.argMatch`). `n` is now used only in comparisons (`f.args.length = n`, `j < n`). Its value, as a
Boolean function, is unchanged, and `Spec.factBool_eq` proves it equal to the old definition. The proofs
of faithfulness use this lemma in place of unfolding `factBool`. The vocabulary, the problem on structures,
well-formedness, the universe of the encoding, its size bounds, and the decoder are unchanged.

## Declarations

| Declaration | Role |
|---|---|
| `Spec.Rel q`, `Spec.L q` | the relational vocabulary for the value `q` of the fixed part (`L q` is an `abbrev`, with an `IsRelational` instance) |
| `Spec.Gen.*` | proof trees, minimality, whymin and the yes-question over an arbitrary type `τ` of constants |
| `Spec.Gen.isYes_iff` | `Problem.IsYes` is the case `τ = ℕ` of `Spec.Gen.IsYes` |
| `Spec.Gen.isYes_rename` | `Spec.Gen.IsYes` does not change under an injective renaming of constants |
| `Spec.Holds`, `Spec.problem q` | the question asked of a structure, as a `DecisionProblem (L q)` |
| `Spec.wfSentence q`, `Spec.wellFormed q` | the well-formedness sentence and the problem it defines (`DecisionProblem.ofSentence`) |
| `Spec.argMatch`, `Spec.factBool`, `Spec.relBool`, `Spec.encoding q` | the encoder, and the `Encoding` with its two size bounds |
| `Spec.factBool_eq` | `factBool` tests that all entries are constants and that the fact they form is in the given set |
| `Spec.encoding_size` | `(encoding q).size = Problem.size` (by `rfl`) |
| `Spec.faithful` | `(encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q)` |
| `Spec.decode`, `Spec.decoding q` | the decoder, and the `Decoding` with its soundness and totality |
| `MainStatement` | membership in NL for every `q`, and for each case some `q` with NL-hardness |

## The vocabulary `L q`

Data complexity fixes Σ and R, so the schema of the database is the fixed finite set edb(Σ). The vocabulary
has one relation symbol per extensional predicate, as usual when a database is a finite structure:

- `db P` (arity `ar(P)`) for each `P ∈ edb(Σ)`: the facts of D over `P`;
- `cand P` (arity `ar(P)`) for each `P ∈ edb(Σ)`: the facts of D′ over `P`;
- `tup i` (unary) for each `i < ar(R)`: the `i`-th constant of t̄;
- `digit` (binary), `digitSucc` (binary), `digitOne` (unary): the binary digits of the constants (see below);
- `junk` (unary): elements standing for data that the vocabulary cannot represent (see below).

The symbols `db P` and `cand P` carry a proof that `P ∈ edb(Σ)`; their arity is `P.arity`. No symbol is
needed for the intensional predicates, which never occur in D. The tuple t̄ has the fixed length `ar(R)`,
so it is given by one unary marker per position (for `ar(R) = 0` there is none).

## The encoding

### Universe

For an instance I, `consts I` is the finite set of constants occurring in D, in t̄ or in D′. The universe is

    Univ q I = ConstOf I ⊕ (DigitOf I ⊕ Fin (junkCount q I))

- `ConstOf I`: one element per constant of `consts I`;
- `DigitOf I`: for each constant `c`, the digits `0, …, binLen c − 1` of its binary representation
  (digit `0` is the least significant one; `binLen c = Nat.log2 c + 1`, the length used by `Problem.size`);
- `Fin (junkCount q I)`: the `junk` elements.

### Relations

- `db P x̄` holds iff all the `x_j` are constants and `P(x̄) ∈ D` (values read off the constants); same for
  `cand P` with D′. This is computed by `Spec.factBool`. It goes through the facts `f` of D (or D′) and
  accepts when `f` is over `P`, has as many arguments as `x̄` has entries, and, for each pair `(c, j)` of
  `f.args.zipIdx`, the entry `x_j` is the constant `c` (`Spec.argMatch`). `Spec.factBool_eq` proves this
  equal to the direct test "all `x_j` are constants and `P(x_0.val, …) ∈ F`".
- `tup i a` holds iff `a` is the constant `t̄[i]`.
- `digit b c` holds iff `b` is a digit of the constant `c`; `digitSucc b b′` iff `b′` is the digit right after
  `b` in the same constant; `digitOne b` iff the digit `b` is `1` (`Nat.testBit`).
- `junk a` holds iff `a` is a junk element.

### Numbers

The instance contains three kinds of numbers: constants, predicate names, and predicate arities (plus,
implicitly, the length of t̄).

- **Constants.** Only the identity of a constant matters for the question, and constants are elements of the
  universe. A unary encoding (the value `c` as a marked set of `c` elements) is ruled out by the size bound
  `card_le`: the constant `2^k` has size `k + 1`. Capping is ruled out too: replacing `c` by `min c B`
  identifies distinct constants and changes the answer. The constants are therefore written in binary, one
  element per binary digit, exactly as `Problem.size` counts them. These digits are needed for the size
  bound `le_card`: the instance `{E(2^k)}` has size about `k` but a single constant. With them the structure
  determines the instance up to isomorphism. The question (`Spec.problem`) and well-formedness do not read
  the digits.
- **Predicate names and arities.** For representable instances, these belong to the fixed schema edb(Σ) and
  are carried by the relation symbols. They are not data.
- **Tuple length.** Fixed to `ar(R)` for representable instances.

No number in the instance has a magnitude that matters for the question, so no number is written in unary
and none is capped.

### Unrepresentable instances (`junk`)

`Problem.Instance` allows any facts. `Problem.IsYes` turns the input restrictions of the paper (D is a
database over edb(Σ), t̄ ∈ dom(D)^{ar(R)}, D′ ⊆ D) into conjuncts, so an input that violates them is a
no-instance. Three violations cannot be written in the fixed vocabulary: a fact of D or D′ whose predicate
is outside edb(Σ), a fact whose number of arguments differs from the arity of its predicate, and a tuple
whose length differs from `ar(R)`. The computable test `representable q I` checks these three conditions
(`edbB` decides membership in edb(Σ) from the finite program).

- Representable instance: `junkCount q I = 0`.
- Otherwise: `junkCount q I = size I + 1`. The structure keeps every part it can represent and gets
  `size I + 1` elements marked `junk`. With at least one junk element, the structure is not well-formed.
  The `size I` part keeps the bound `le_card` (the size of such an instance can come entirely from
  unrepresentable facts, e.g. a predicate name `2^k`). The `+ 1` makes the junk set nonempty even when
  `size I = 0`.

The other restrictions (t̄ within dom(D), D′ ⊆ D) can be written in the vocabulary and are checked by the
question itself, not by the encoder.

### Size bounds

`Nat.card (Univ q I) = |consts I| + Σ_{c ∈ consts I} binLen c + junkCount q I`.

- `card_le` (no padding): every constant of `consts I` occurs in D, t̄ or D′, and `Problem.size` counts its
  binary length there at least once. So `Σ binLen c ≤ size I`, and also `|consts I| ≤ Σ binLen c`. Together
  with `junkCount ≤ size + 1` this gives `card ≤ 3 (size + 1)`.
- `le_card` (no compression): for a non-representable instance, `size < junkCount ≤ card`. For a
  representable one, let `N = card` and `K = Σ_{P ∈ edb(Σ)} ar(P) + ar(R)`:
  - each fact has size at most `predBound q + K · N`, where `predBound q` bounds the sizes of the
    predicates of edb(Σ);
  - D and D′ each contain at most `|edb(Σ)| · (N + 1)^K` facts (injection of a fact to its predicate and
    the padded list of its arguments);
  - t̄ contributes at most `K · N`.

  Hence `size ≤ (2 |edb(Σ)| (predBound q + K) + K + 1) · (N + 1)^(K+1)`. The exponent depends on the fixed
  part `q` only, as data complexity allows.

`encoding_size` holds by `rfl`: the declared size is `Problem.size`.

## The question asked of a structure (`Spec.problem`)

For a structure A, `factsOf A` and `candOf A` are the sets of atoms `P(x̄)` (with `P ∈ edb(Σ)` and `x̄` over A)
held by `db P` and `cand P`. `Holds q A` says: there are elements `x_0, …, x_{ar(R)−1}` with `tup i (x_i)`,
such that `Spec.Gen.IsYes PT Σ R (factsOf A) [x_0, …] (candOf A)`. That is the same conjunction as
`Problem.IsYes`, with A as the set of constants:

- `Gen.GDatabaseOver` and the length condition (they always hold for structures; kept so that the question
  is literally `Problem.IsYes` read over A);
- each `x_i` is in the active domain of `factsOf A`;
- `candOf A ⊆ factsOf A`;
- `candOf A ∈ whymin_PT(x̄, factsOf A, Q)`, with proof trees labeled by atoms over A.

`Spec.Gen` repeats the definitions of `Problem.lean` (`LabeledTree`, `IsTree`, `Edge`, `IsLeaf`,
`support`, `InSubtree`, `SubtreeIso`, `IsProofTree`, `NonRecursive`, `Unambiguous`, `Case.Mem`,
`IsMinimal`, `InWhyMin`), word for word, with `Const = ℕ` replaced by an arbitrary type `τ` and finite
databases by sets of atoms. There is one deliberate difference, in condition (3) of Definition 2.1. The
assignment of the rule's variables is partial, `h : Var → Option τ`, and the instantiated atoms are compared
after embedding the labels in `Option τ`, so `h` must be defined on every variable of the rule. This is the
paper's `h : ⋃ x̄ᵢ → C`. A total `h : Var → τ` (as in `Problem.lean`, where `τ = ℕ`) would require `τ` to be
nonempty. A structure over an empty universe can still hold nullary facts, and a rule with only nullary atoms
could then not fire over the empty universe even though it fires over ℕ. `Spec.Gen.isYes_iff` proves that,
for `τ = ℕ`, both forms give exactly `Problem.IsYes`.

On structures where some `tup i` marks several elements, the existential reads them disjunctively. Such
structures are not well-formed. The digits and the junk elements play no role in the question.

`problem q` is isomorphism-invariant by `Spec.Gen.isYes_rename`, applied to the isomorphism.

## Well-formedness (`Spec.wfSentence`)

    (∀ a, ¬ junk(a)) ∧ ⋀_{i < ar(R)} ∃ a, (tup i (a) ∧ ∀ b, tup i (b) → b = a)

(the finite conjunction is `BoundedFormula.iInf` over `Fin q.answer.arity`). This is all a decoder needs.
Nothing else is imposed:

- the digit relations are unconstrained, since the question ignores them;
- elements outside every relation are allowed;
- a `db`/`cand` tuple may use any element, digits included.

The decoder reads every element as a distinct constant, so each such structure is still an instance.
Whether `cand ⊆ db` and whether the tuple lies in the active domain is left to the question, as in
`Problem.IsYes`.

## Faithfulness (`Spec.faithful`)

- For a non-representable instance, both sides are false. `Problem.IsYes` implies representability, and the
  encoding has a junk element.
- For a representable instance, the encoding is well-formed. Each `tup i` marks exactly the constant `t̄[i]`.
  The atoms held by `db`/`cand` are the facts of D/D′ renamed into the universe. The two sides then agree by
  `Gen.isYes_rename` (along `ConstOf I → Univ q I` and `ConstOf I → ℕ`) and `Gen.isYes_iff`.

## The decoding (`Spec.decode`, `Spec.decoding`)

From a `FinPresentation (L q)` with universe `Fin n`:

- `wfB S` decides well-formedness: no junk element, and for each `i` exactly one element is marked by `tup i`
  (a `Finset.filter` of cardinality 1). If it is false the decoder returns `none`.
- Otherwise the element `a : Fin n` is read as the constant `a.val`.
  - D is the set of facts `P(a_1.val, …)` for `P ∈ edbFinset q` (edb(Σ) computed as a `Finset` from the
    program) and for the tuples in `db P`.
  - D′ is built the same way from `cand P`.
  - t̄[i] is the first element marked by `tup i` (`List.find?`).

Soundness follows from `Gen.isYes_rename` along `Fin.val` and from `Gen.isYes_iff`. Totality follows from
the meaning of `wfSentence`.

## Computability

The encoder (`Spec.relBool`, through `Encoding.relBool`) and the decoder (`Spec.decode`) are plain
computable definitions. The polynomial-time linter of `scripts/CodingLint.lean` flags neither of them. No
recursion is written in either, so neither uses `Coding.Budget`. Neither needs a size certificate (`Spec.Bound`). Membership in edb(Σ) is decided by `edbB`, edb(Σ) is enumerated by `edbFinset`,
and quantifiers range over `Fintype`s. They were run on a small instance with `#eval`, outside the
project. Only `wfSentence` and `wellFormed` are `noncomputable`, because `BoundedFormula.iInf` is; they are
not part of the encoder or the decoder.

## Main statement

`MainStatement` is exactly the required definition:

- membership in NL of `wellFormed q ⊓ problem q` for every `q : Problem.Param`;
- for each case `c`, a `q` with `Problem.caseOf q = c` such that `wellFormed q ⊓ problem q` is NL-hard.

Hardness for *some* linear query per class matches the paper's "WhyMinimal_PT[LDat] is NL-complete in data
complexity": hard for some query of the class, in NL for each one. It is neither proved nor assumed. All
other declarations are proved, without `sorry` and with only the standard axioms.
