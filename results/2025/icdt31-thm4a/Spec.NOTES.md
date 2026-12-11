# Notes on Spec.lean

Spec.lean states Theorem 4, first claim, for datalog^○◇ queries that need not be linear,
in data complexity. The fixed part is a well-formed query `q = (π, G)` (`Problem.Param`).
For each `q` there is a vocabulary `Spec.L q`, a problem `Spec.problem q` on finite
structures, a first-order well-formedness sentence `Spec.wfSentence q`, an encoding
`Spec.encoding q` of the concrete inputs `Problem.Instance`, a proof `Spec.faithful q`
that the encoding is faithful for `wellFormed q ⊓ problem q`, and a computable decoding
`Spec.decoding q`. `MainStatement` is stated as required. It is neither proved nor
assumed.

## The vocabulary `L q`

`L q` is relational. Its symbols (`Spec.Rel q`) are:

| symbol | arity | meaning in the encoding of `I = (D, d̄, ℓ)` |
|---|---|---|
| `time` | 1 | the element is a time point of `tem(D) = [l, r]`, one per slice |
| `lt` | 2 | strict order of the time points: slice `l + i` before slice `l + j` iff `i < j` |
| `now` | 1 | the time point `ℓ`. No element is marked when `ℓ ∉ tem(D)` |
| `pad` | 1 | a padding element (see "Padding") |
| `goal i`, `i < k` | 1 | the element is the `i`-th object of `d̄`. `k` is the arity of `G` |
| `edb R m` | `m + 1` | `(t, e₁, …, eₘ)`: the atom `R(e₁, …, eₘ)` belongs to the slice of the time point `t` |
| `bad` | 0 | the input is ill-typed for `q` (see "Ill-typed inputs") |

- **EDB symbols.** There is one symbol `edb R m` for each pair `(R, m)` in
  `Spec.edbSyms π`. These are the relation symbols of `π` that are not in `IDB(π)`, each
  with the arity it has in `π`. The constructor carries a proof that `(R, m)` is in that
  list. So the vocabulary is finite, and it depends only on `q`. The lemma
  `Spec.mem_edbSyms` shows that `(R, m) ∈ edbSyms π` iff `R ∈ EDB(π)` and `R` has arity
  `m` in `π`.
- **Goal arity.** `k = Spec.goalArity π` is the length of the arguments of the first atom
  of `π` over `G`. Since `q` is well-formed, `G` occurs in `π` with a single arity, and
  `Spec.hasArity_goal_iff` shows that this is that arity.

## The universe of an encoded instance

`Spec.Univ I = Fin |slices| ⊕ Fin |objs I| ⊕ Fin (Problem.size I)`:

- **Time points.** There is one time point per slice. The slice at `l + i` is `Sum.inl i`,
  of rank `i` in `lt`.
- **Objects.** There is one element per distinct object (natural number) that occurs in an
  atom of `D` or in the tuple `d̄` (`Spec.objs I`, a deduplicated list). Element `j`
  stands for the `j`-th object of that list. Objects of `d̄` that occur in no atom of `D`
  still get an element. Such an element is in no `edb` atom, so it is outside the active
  domain, and the problem rejects the input. This matches the condition `d̄ ∈ Δ_D^k` of
  `Problem.IsYes`.
- **Padding.** There are `Problem.size I` elements marked by `pad`.

## Numbers

- **Positions on the timeline are in unary.** The length `|tem(D)|` is the number of time
  points. The offset `ℓ − l` is the rank of the time point marked `now`.
- **`ℓ` is capped to `tem(D)`.** If `ℓ ∉ [l, r]`, no element is marked `now`. The input
  is then a no-instance (`Problem.IsYes` requires `ℓ ∈ tem(D)`), and the problem on
  structures requires a `now` element. So no number outside the timeline is ever written.
- **`l` is not represented.** The answer depends on `l` and `ℓ` only through `ℓ − l` and
  `tem(D)`, because the semantics is invariant under a shift of time. The problem on
  structures puts the time point of rank `i` at the integer `i`, so the timeline is
  `0, …, n − 1`. The faithfulness proof relates the two timelines by the shift `l`
  (`Spec.encCorr`).
- **Object names and relation names are not numbers here.** Objects are represented by
  their identity: one element per distinct name. Their binary values are not written,
  because the answer is invariant under injective renaming of objects. Relation symbols
  of `D` become symbols of `L q`.

## Padding

`Problem.size` counts the binary lengths of `l` and `ℓ`, of every object occurrence and of
every relation symbol. It also counts every atom of every slice, repeated atoms included,
since slices are lists. Atoms outside the schema and overlong tuples count as well. Most of
this has no counterpart in the structure. Without padding, the no-compression bound
`le_card` of `Encoding` would fail. For example, with `l = 2^K` and a fixed database, the
size grows like `K` while the structure stays fixed. The encoding therefore contains
`Problem.size I` padding elements: the size of the input written in unary, as the size of
a marked set. The problem ignores them.

Since `|slices| + |objs I| ≤ Problem.size I` (`Spec.univ_bound`: every slice costs at least
one unit and every object occurrence at least two), the universe has between
`size I` and `2 · size I` elements:

- `card_le` holds with `c = 2`, `d = 1`;
- `le_card` holds with `c = 1`, `d = 1`.

`encoding_size` is `rfl`: the declared size is exactly `Problem.size`.

## Ill-typed inputs

`Spec.good q I` is a syntactic check. It holds when every atom of `D` is over an EDB symbol
of `π` with the arity used in `π`, and the tuple has length `k`. These are two of the
conditions of `Problem.IsYes`. When the check fails, the nullary relation `bad` holds, and
the problem rejects every structure in which `bad` holds. In that case the rest is
encoded as usual:

- atoms over schema symbols with the right arity are still given by `edb`; other atoms
  have no symbol to go to;
- `goal i` still marks the `i`-th object of `d̄` when it exists.

The remaining conditions of `Problem.IsYes` are represented directly:

- `l < r` is "at least two time points";
- `ℓ ∈ tem(D)` is "some time point is marked `now`";
- `d̄ ∈ Δ_D^k` is "each `goal i` marks an element of the active domain".

## The problem on structures (`Spec.problem q`, `Spec.AbsYes`)

A structure `A` is a yes-instance when all of the following hold:

- `bad` does not hold;
- there are two distinct time points;
- some time point `a` is marked `now`;
- there is `tup : Fin k → A` with `goal i (tup i)` and `tup i` in the active domain for
  every `i`, and `tup` is a certain answer at time `rank a` over the temporal database the
  structure represents.

That temporal database (`Spec.absTDB`) is defined as follows:

- **Atoms.** `R(e₁, …, eₘ)` is at time `t ∈ ℤ` iff some time point `a` of rank `t` (the
  number of time points `lt`-before it) has `edb R m (a, e₁, …, eₘ)`. Every other integer
  time has an empty slice.
- **Active domain.** The active domain is the set of elements that occur in these atoms.

Certain answers are given by `Spec.GCertain`. It is a copy of `Problem.CertainAnswer`
with the type of objects as a parameter: `Spec.GHolds`, `Spec.GIsModel` and
`Spec.GCertain` are `Problem.Holds`, `Problem.IsModel` and `Problem.CertainAnswer`
verbatim, and `Spec.certainAnswer_iff` is `Iff.rfl`. Models range over all of `ℤ`, and
rule variables range over the active domain, as in Problem.lean.

The problem is defined on all structures, junk included. Isomorphism invariance is proved
by transporting models along the isomorphism (`Spec.absYes_of_equiv`).

## Well-formedness (`Spec.wfSentence q`)

A first-order sentence. Its meaning is `Spec.WF`, and `Spec.realize_wfSentence` proves the
equivalence. It says:

- **Time.** `lt` relates time points only and is a strict linear order on them
  (irreflexive, transitive, total).
- **`now`.** `now` marks at most one element, and that element is a time point.
- **Padding.** No time point is a padding element.
- **`goal i`.** Each `goal i` marks at most one element, which is neither a time point nor
  a padding element.
- **`edb`.** Each `edb R m` atom has a time point first and then `m` elements that are
  neither time points nor padding elements.

Every encoded structure satisfies it (`Spec.wf_encoding`), well-typed or not, so
`faithful` holds against `wellFormed q ⊓ problem q`. It does not require:

- that `now` or `goal i` mark an element, since inputs with `ℓ ∉ tem(D)` or ill-typed
  tuples are legitimate no-instances;
- a particular number of padding elements;
- that elements outside time points and padding occur in an atom.

It also says nothing about `bad`.

## The decoder (`Spec.decode`)

From a presented structure `S` on `Fin N`:

- **Conditions.** It returns `none` unless `lt` is irreflexive and `now` and every
  `goal i` mark at most one element (`Spec.DecCond`). These conditions follow from
  `wfSentence`, which gives totality.
- **`bad`.** If `bad` holds, it returns the input with `l = 0`, no slice, an empty tuple
  and `ℓ = 0`. This is a no-instance, since `l < r` fails.
- **The decoded input** (`Spec.dInst`), otherwise:
  - **Slices.** There are `n` slices, `n` being the number of time points. Slice `i`
    holds the atoms `R(e₁.val, …, eₘ.val)` given by `edb R m` at the time points of rank
    `i`. An element `e : Fin N` stands for the object `e.val`.
  - **Timeline.** `l = 0`.
  - **`ℓ`.** `ℓ` is the rank of the time point marked `now`, and `-1` (outside the
    timeline) if there is none.
  - **Tuple.** The `i`-th object is the element marked `goal i`, and `N` if there is
    none. `N` occurs in no atom, so the input is then a no-instance, as is the structure.

For each EDB symbol `edb R m`, the tuples `(e₁, …, eₘ)` of elements are listed as the numbers
`c < N ^ m`. Each number is read through Mathlib's `finFunctionFinEquiv.symm` as its `m` digits
in base `N`: `eₖ` is `(c / N^k) % N`. The arity `m` comes from the fixed list `edbSyms π`, so
the list has `N ^ m` entries, a polynomial in `N` for the fixed query. Ranks are counted with
`Finset.filter` over `Fin N`. Elements are found with `List.find?`.

## Computability

- **Encoder.** `encRel` is a plain `Bool`-valued `def`. It decides `good` by `decide` on
  list quantifiers. For `edb R m` at a time point `i` and elements `e₁, …, eₘ`, it scans
  the atoms `a` of slice `i`. It accepts when some `a` has relation `R` and `m` arguments,
  and every position `k < |a.args|` holds an object element `e_{k+1}` whose object is
  `a.args[k]`. The loop runs over the arguments of the atom, not over the arity `m`.
  `Spec.enc_edb` shows that this is equivalent to "every `eₖ` is an object element and
  `R(objVal e₁, …, objVal eₘ)` is in slice `i`".
- **Decoder.** `decode` is a plain `def` with no recursion of its own (see "The decoder" for
  the enumeration of tuples).
- **Linter.** `scripts/CodingLint.lean` reports no flag on the encoder or the decoder. No
  recursion on a budget (`Coding.Budget.fix`) and no size certificate (`Spec.Bound`) is
  needed.

`scripts/CheckSpec.lean` compiles both. `wfSentence` and `wellFormed` are
`noncomputable`, as `Formula.iAlls` and `Formula.iInf` are in Mathlib. They are
propositions about structures, not computations.

## Changes from the previous statement

The previous statement was rejected by the linter of the encoder and the decoder, which
flagged two places (`previous/REPORT.md`). Only these two definitions changed. The
vocabulary `L q`, the problem `problem q`, the sentence `wfSentence q`, the universe and size
of the encoding, and the decoded instance are the same as before. The relations of the
encoded structures are also the same; only the way they are computed changed.

1. **Encoder, `Spec.encRel`, case `edb R m`.** Before, the encoder built the list
   `List.ofFn (fun k : Fin m => …)` over the arity `m`. The linter does not count `m`,
   because `m` is a field of the relation symbol obtained by matching. The new version
   iterates over the arguments of each atom of the slice instead (see "Computability").
   The relation it computes is the same. `Spec.enc_edb` keeps its statement and has a new
   proof.
2. **Decoder, `Spec.allTuples`.** Before, a structural recursion on `m` enumerated the
   tuples `Fin m → Fin N`. Its recursive result was used under a function (`map`
   inside `flatMap`). This definition is removed. `Spec.atomsAt` now lists the tuples as
   `(List.finRange (N ^ m)).map finFunctionFinEquiv.symm`, where `N = S.card` is a count and
   `m = p.1.2` comes from the fixed list `edbSyms π`. The lemma `Spec.mem_allTuples` now
   says that every tuple occurs in this list. The decoded instance is unchanged up to the
   order of the atoms within a slice.
