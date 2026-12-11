# Notes on Spec.lean (Lemma 21: Shapley value in the positive CNF game)

## The number that is computed

`Problem.count I` is `m! · Shapley(p, ν_CNF)` for a well-formed instance and `0` otherwise
(Problem.NOTES.md). This natural number and the rational Shapley value determine each other:
Shapley(p, ν_CNF) = count / m! and count = m! · Shapley(p, ν_CNF). Both directions take polynomial
time because m is written in unary in the instance size. So no report is needed: the problem on
structures computes this natural number.

## Vocabulary `Spec.L`

Declared with the library's `fo_language` command, so it has the library's usual shape: an inductive
of relation symbols `Spec.LRel`, the relational language `Spec.L`, and the abbreviations `cgVar`,
`cgPlayer`, `cgClause`, `cgOcc`.

| symbol   | arity | meaning                                                    |
|----------|-------|------------------------------------------------------------|
| `var`    | 1     | the element is a variable `X_j`, i.e. a player of the game |
| `player` | 1     | the element is the player `p` whose value is asked for     |
| `clause` | 1     | the element is a clause of ϕ                               |
| `occ`    | 2     | `occ(c, x)`: the variable `x` occurs in the clause `c`     |

All literals are positive, so a clause is fully described by the set of variables in it. Variable
indices are not numbers in the structure: a variable is an element, and an index `j` in a clause
becomes an `occ` edge to the element of `X_j`. The player index `p` becomes a mark on the element of
`X_p`. Only one number matters to the answer, m, and it is written in unary as the size of the marked
set `var`.

## The problem `Spec.problem`

On a finite structure `A` (`Spec.count`), let V be the elements marked `var`, P the elements marked
`player`, and, for a finite set C of elements, ν(C) = 1 if every `clause` element has an `occ`
successor in C, and 0 otherwise. The count is

  ( Σ_{C ⊆ V \ P} |C|! (|V| − |C| − 1)! · (ν(C ∪ P) − ν(C)) ).toNat

(`shapleySum V P ν`). On an infinite structure the count is 0 (finiteness is not part of the
library's semantics). On a well-formed structure P = {p} with p ∈ V. The count is then exactly
`m! · Shapley(p, ν_CNF)` for the game whose players are the variables of the structure, with
m = |V|. The formula is the same as Equation (1) multiplied by m!, as in `Problem.scaledShapley`.
Off the well-formed structures the value of `problem` does not matter, since the statement is about
`problem.restrict wfSentence`.

The problem is isomorphism-invariant (`count_iso`). The proof reindexes the sum along the
isomorphism, using `shapleySum_image`: the sum is unchanged when the players are renamed by a map
injective on them.

## Well-formedness `Spec.wfSentence`

A first-order sentence, the conjunction of:

1. no element is both a variable and a clause;
2. `occ(c, x)` implies that `c` is a clause and `x` is a variable;
3. exactly one element is marked `player`, and it is a variable.

These are exactly the conditions that the encodings of well-formed instances satisfy (padding
elements carry no relation at all). The decoder needs only condition 3. Conditions 1 and 2 are
included so that the well-formed structures are the structures that look like encodings of
instances.

`wellFormed` is `DecisionProblem.ofSentence wfSentence`, as required.

## The encoding `Spec.encoding`

For an instance I = (m, [D₁, …, D_ℓ], p), the universe is

  `Fin m ⊕ Fin ℓ ⊕ Fin (padCount I)`

- `Sum.inl v` is the variable `X_{v+1}` (marked `var`);
- `Sum.inr (Sum.inl k)` is the clause at position k of the list (marked `clause`);
- `Sum.inr (Sum.inr z)` are padding elements, which carry no mark.

`padCount I = Nat.size p + Σ_{D} Σ_{j ∈ D} (Nat.size j + 1)`: one element per bit of the player index,
and, for each occurrence of an index in a clause, one per bit of the index plus one. The universe
therefore has exactly `Problem.size I = m + Nat.size p + Σ_D (1 + Σ_{j∈D} (Nat.size j + 1))` elements
(`card_univ`). Both size bounds of `Encoding` are linear with constant 1, and
`encoding.size = Problem.size` holds by `rfl`.

Why padding is needed: the size counts the binary length of every index and one unit per occurrence.
Neither is reflected in the number of variables and clauses: a clause may repeat an index many times,
and an out-of-range index or player can be arbitrarily large. Without padding, the `le_card` bound
(no compression) would fail.

Relations (`encRel`, a computable `Bool`-valued function):

- `var(x)` iff `x = Sum.inl v`;
- `player(x)` iff `x = Sum.inl v` with `v + 1 = p`. If p ∉ [m], no element is marked;
- `clause(x)` iff `x = Sum.inr (Sum.inl k)`;
- `occ(Sum.inr (Sum.inl k), Sum.inl v)` iff `v + 1 ∈ D_k`;
- `occ(Sum.inr (Sum.inl k), Sum.inr (Sum.inr z))` iff `D_k` contains an index outside [m] = {1, …, m}:
  an out-of-range index points to the padding elements, which are not variables;
- nothing else.

Repeated indices within a clause give a single `occ` edge. Repeated clauses give distinct clause
elements with the same edges. Empty clauses give clause elements with no edge. None of these change
ν, matching the modeling choices of Problem.NOTES.md.

Behavior on instances that are not well formed (`Problem.count = 0`). If p ∉ [m], no element is
marked `player`, which violates condition 3. If some clause D_k contains an index j ∉ [m], the
padding is nonempty, since it has at least `Nat.size j + 1` elements, and the `occ` edges from clause k
to the padding violate condition 2. In both cases the encoded structure fails `wfSentence`, so the
restricted count is 0 (`faithful`, second case).

On well-formed instances, the encoded structure satisfies `wfSentence`, and its count equals
`Problem.count I` (`faithful`, first case). This goes through the general transfer lemma
`count_eq_of_transfer` with the map `encIndex` (`Sum.inl v ↦ v + 1`, others ↦ 0).

## The decoding `Spec.decoding`

`decode` works on a `FinPresentation` (elements `Fin n`):

- it finds the first element marked `player` (`List.find?`) and checks that it is a variable and that
  no other element is marked `player`; otherwise it returns `none`;
- the variables are the elements marked `var`, in increasing order (`decVars`). The variable at
  position i gets index i + 1 (`decIndex`), and `numVars` is their number;
- each element marked `clause`, in increasing order, gives one clause: the list of the indices of the
  variables x with `occ(c, x)`, in increasing order. `occ` edges to non-variables are ignored;
- the player is the index of the marked player.

The decoded instance is always well formed. Its count equals `problem` on the presented structure
(`decode_sound`, via `count_eq_of_transfer` with `decIndex`). The decoder returns an instance on
every well-formed presentation (`decode_total`). Elements that are neither variables nor clauses
are ignored, as are `clause` marks on variables and edges out of non-clauses: they do not affect
the count on structures either.

## Computability

`encRel` and `decode` are plain computable definitions, compiled by the check script. Membership
tests use `decide` on decidable list propositions and `List.find?`/`List.all`/`List.idxOf`. `problem`,
`wfSentence` and `wellFormed` are `noncomputable`, which is allowed: `problem` uses classical
finiteness of an arbitrary structure.

## The statement

`MainStatement := SharpP.OneCallHard (Spec.problem.restrict Spec.wfSentence)`: every `#P` problem
reduces by a one-call reduction to computing `m! · Shapley(p, ν_CNF)` on well-formed structures. This
is the library's form of the paper's FP^#P-hardness. It is stated, not proved and not assumed.
