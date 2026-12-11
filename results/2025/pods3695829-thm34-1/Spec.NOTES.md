# Notes on `Spec.lean`

`Spec.lean` states Theorem 3.4, item 1 of Calautti, Livshits, Pieris, Schneider (PODS 2024):
for each `PT ∈ {ALL, NR, UN}`, `WhyMinimal_PT[Dat]` is PTIME-complete in data complexity.
The concrete problems are those of `Problem.lean`, one for each fixed part
`q = (PT, Σ, R)`. The measured part is an instance `x = (D, t̄, D')`.

## Vocabulary `Spec.L q`

The vocabulary depends on the fixed part. Only the program `Σ` and the answer predicate `R`
matter. It has no function symbols. Its relation symbols (`Spec.Rel q`) are:

| symbol | arity | meaning |
|---|---|---|
| `fact .db P` for each `P ∈ edb(Σ)` | `ar(P)` | the tuples `c̄` with `P(c̄) ∈ D` |
| `fact .sub P` for each `P ∈ edb(Σ)` | `ar(P)` | the tuples `c̄` with `P(c̄) ∈ D'` |
| `tup` | `ar(R)` | the tuple `t̄` |
| `bad` | 0 | some fact of `D` or `D'` is not over `edb(Σ)` |

Here a fact is over `edb(Σ)` (`Spec.Valid`) when its predicate is extensional and its tuple
has the arity of the predicate. `edb(Σ)` is computed as a `Finset` (`Spec.edbF`). It is
proved equal to `Problem.edb` (`Spec.mem_edbF`).

This is the standard representation of a database as a relational structure, which fits data
complexity: `Σ` is fixed, so `edb(Σ)` is a fixed finite set of relation symbols. A
predicate is a name together with an arity. A fact of `D` or `D'` over `edb(Σ)` is therefore
stored in the relation of its own predicate, and its name and arity are carried by the
symbol. Other facts cannot be represented by finitely many symbols, since their names and
arities are unbounded. Any such fact makes the instance a no-instance: it violates "`D` is
a database over `edb(Σ)`", or else "`D' ⊆ D`". For these instances only the nullary flag
`bad` is raised.

Facts with a nullary extensional predicate, or a nullary answer predicate, give nullary
relations. This is allowed.

## Encoding `Spec.encoding q`

- **Constants are universe elements.** `Problem.IsYes` compares constants only for equality.
  Rules are constant-free, and a proof tree uses constants only through labels and the
  instantiation map `h`. So a constant is represented by an element and not by its numerical
  value. The invariance is proved: `Spec.isYes_rename_iff` says that renaming the constants
  of an instance by a map injective on them does not change the answer.
- **Universe.** `Spec.EncUniv x = {c // c ∈ consts x} ⊕ Fin (size x - #consts x)`. This is
  one element for each distinct constant of `D`, `D'` and `t̄`, followed by padding elements.
  The universe has exactly `Problem.size x` elements (`Spec.card_encUniv`). This uses
  `#consts x ≤ size x` (`Spec.card_consts_le`), since every occurrence of a constant costs
  at least one bit. Both size bounds of `Encoding` are therefore linear, and
  `(encoding q).size = Problem.size` holds by `rfl`.
- **Why padding.** Without padding, the universe would hold only the constants. But
  `Problem.size` counts the binary length of every constant, predicate name and arity. A
  single fact `P(2^k)` has size about `k`, while it has one constant. The no-compression
  bound `le_card` would then fail. Padding up to `size x` elements is the simplest choice
  that satisfies both bounds. It is linear in the declared size. Padding elements occur in
  no relation, so they cannot change the answer. No marker relation for them is needed.
- **Denotation** (`Spec.denote`). A constant element denotes itself. The `j`-th padding
  element denotes `max(consts x) + 1 + j`, a number that occurs nowhere in `x`. This map is
  injective (`Spec.denote_injective`).
- **Relations** (`Spec.encRel`, `Bool`-valued, computable):
  - `fact k P` holds of `(a₁,…,aₙ)` iff `P(denote a₁,…,denote aₙ)` is in `D` (`k = .db`) or
    in `D'` (`k = .sub`). The encoder decides this by scanning the facts of that database:
    it looks for a fact with predicate `P`, a tuple of length `ar(P)`, and, at each position
    `i` of that tuple, the constant `denote aᵢ`. The positions range over the stored tuple
    (`Fin a.args.length`), not over `Fin ar(P)`. `Spec.enc_relMap_fact` proves that this
    test agrees with membership of `P(denote a₁,…,denote aₙ)`;
  - `tup` holds of `(a₁,…,aₙ)` iff `(denote a₁,…,denote aₙ) = t̄`;
  - `bad` holds iff some fact of `D ∪ D'` is not over `edb(Σ)`.

  If `t̄` does not have length `ar(R)`, then `tup` is empty.
- **Numbers.** No number is written in unary, and nothing is capped. The only numbers in an
  instance are constants, predicate names and arities. Constants are identities, encoded
  as elements. Names and arities of facts over `edb(Σ)` are encoded by the relation
  symbol, and other facts only raise `bad`. The length of `t̄` is the arity of `tup`.

## The problem `Spec.problem q`

Let `A` be an `L q`-structure. For an injective `ι : A → ℕ`, an instance `x` is *read off `A`
through `ι`* (`Spec.Reads`) when:

- `D` is the set of facts `P(ι a₁,…,ι aₙ)` with `P ∈ edb(Σ)` and `(a₁,…,aₙ)` in `fact .db P`;
- `D'` is defined the same way from `fact .sub P`;
- `t̄ = (ι a₁,…,ι aₙ)` for some `(a₁,…,aₙ)` in `tup`.

`problem q A` holds when, for some injective `ι` and some `x` read off `A` through `ι`,
`Problem.IsYes q x` holds. The semantics is therefore exactly `Problem.IsYes`, with no
second definition of proof trees, minimality and so on. Isomorphism invariance is immediate:
compose `ι` with the isomorphism. When `tup` has at most one tuple, `problem q A` agrees
with `IsYes q x` for *every* injective reading `(ι, x)` (`Spec.problem_iff_of_reads`). This
follows from `isYes_rename_iff`.

`problem` does not look at `bad`, or at the padding elements. The input conditions of the
paper are conjuncts of `Problem.IsYes`, as in `Problem.lean`: `D` over `edb(Σ)`,
`t̄ ∈ dom(D)^{ar(R)}`, `D' ⊆ D`. They are thus part of the problem and not of
well-formedness.

## Well-formedness `Spec.wfSentence q`

`¬bad ∧ ∃! x̄. tup(x̄)`: the flag is off and exactly one tuple is marked as `t̄`
(`Formula.iExsUnique`). These structures are exactly the ones that represent an instance
`(D, t̄, D')`. The instance has facts over `edb(Σ)` and `|t̄| = ar(R)`, and it is unique up
to renaming of constants.

Concrete instances that have a fact not over `edb(Σ)`, or a tuple of the wrong length, are
encoded as structures that are not well-formed: `bad` holds, or `tup` is empty. They are
no-instances of `Problem.IsYes`, so `Spec.faithful` holds against
`wellFormed q ⊓ problem q` for every instance.

## Decoding `Spec.decoding q`

`Spec.decode q S` reads a presented structure on `Fin n`, with element `i` denoting the
constant `i`. If `bad` is off and `tup` has exactly one tuple, it returns the instance read
off (`Spec.decFacts`, and the tuple found by `Fintype.choose`). Otherwise it returns `none`.
It is computable. It returns `some` on every well-formed presentation. Its result is
equidecided with the structure, by `problem_iff_of_reads`.

## Statement

`MainStatement` is the required definition, verbatim. It states membership of
`wellFormed q ⊓ problem q` in `PTIME` for every fixed part `q`. For each case `c` (the class
`PT`), it states `PTIME`-hardness for some `q` with `q.pt = c`. Hardness for some `q` per
class matches the paper's "`WhyMinimal_PT[Dat]` is PTIME-hard": some Datalog query makes
the problem hard. Data complexity corresponds to fixing `q` and letting the structure vary.

## Auxiliary results proved in `Spec.lean`

- Renaming of facts, trees and instances (`renameFact`, `renameTree`, `renameInst`). It
  commutes with subtrees, isomorphism of trees, supports and proof trees. Under injectivity
  on the relevant constants, it also preserves non-recursiveness and unambiguity
  (`inClass_rename`).
- `isYes_rename_iff`: invariance of `Problem.IsYes` under injective renaming.
- Size bounds of the encoding, faithfulness, and soundness and totality of the decoder. All
  are proved without `sorry` and use only the standard axioms.

## Changes from the previous statement

The linter rejected the previous statement for one reason: an *iteration bound* in the
encoder (`Spec.encRel`, `List.ofFn` over `p.arity`). In the `fact k P` case, the encoder built
the list `(denote a₁,…,denote aₙ)` with `List.ofFn`, over `Fin ar(P)`. The predicate `P` is
taken from the relation symbol by pattern matching, so the linter does not recognize `ar(P)`
as a count or as fixed.

What changed: only the `fact` case of `Spec.encRel`. It now tests, for some fact of the
database, that the fact has predicate `P` and a tuple of length `ar(P)`, and that the tuple
agrees with `(denote a₁,…,denote aₙ)` at every position. The positions range over
`Fin (length of the stored tuple)`, a count. The relation it computes is the same as
before, and `Spec.enc_relMap_fact` keeps its statement, with a new proof. All other proofs
are unchanged.

Unchanged: the vocabulary `Spec.L q` (with `Spec.Rel q`), the problem `Spec.problem q`,
the well-formedness sentence `Spec.wfSentence q`, the universe and the size of the encoding,
and the decoder. The decoder enumerates the tuples of `fact k P` over `Fin ar(P)` with `P`
ranging over the attached finite set `edb(Σ)`, which the linter recognizes as fixed. It was
not flagged before, and it is not flagged now. No recursion on a budget and no size
certificate (`Spec.Bound`) is needed.
