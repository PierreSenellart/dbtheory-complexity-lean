# Notes on Spec.lean

`Spec.lean` states Proposition 5.7, first sentence, of ten Cate, Kolaitis and Lutz,
*Query Repairs*: testing `edit-dist(q₁, q₂) ≤ n` is in `Σ₂ᵖ` and DP-hard. The statement
is `MainStatement`, about the decision problem `Spec.wellFormed ⊓ Spec.problem` on finite
structures of the vocabulary `Spec.L`. The concrete problem is `Problem.IsYes` on
`Problem.Instance`. Three proved results tie the two together:

* `Spec.encoding` has declared size `Problem.size` (`Spec.encoding_size`, by `rfl`).
* `Spec.faithful` says that `x` is a yes-instance iff its encoding is well formed and a
  yes-instance of `problem`.
* `Spec.decoding` is a computable decoder. Every well-formed finite structure decodes to
  a concrete instance with the same answer.

## The vocabulary `Spec.L = Language.editDist`

| symbol | arity | meaning |
|---|---|---|
| `pos p` | 1 | `p` is a *position* |
| `lt p p'` | 2 | position `p` comes strictly before position `p'` |
| `ans1 p x` | 2 | the answer variable of `q₁` at position `p` is `x` |
| `ans2 p x` | 2 | the answer variable of `q₂` at position `p` is `x` |
| `atom1 a` | 1 | `a` is an atom of the body of `q₁` |
| `atom2 a` | 1 | `a` is an atom of the body of `q₂` |
| `sym a r` | 2 | the relation symbol of atom `a` is `r` |
| `arg a p x` | 3 | the argument of atom `a` at position `p` is the variable `x` |
| `bnd b` | 1 | `b` is one unit of the (capped) bound `n` |

The vocabulary is fixed and finite, but atoms in the paper have arbitrary arity. That is
why argument tuples and the answer tuples `x̄`, `ȳ` are spread over *position* elements,
which `lt` orders linearly. Relation symbols are elements too, so an instance may use any
number of them, as `Problem` allows (the schema is not fixed).

## The encoding (`Spec.encoding`)

The universe `Univ x` of the encoding of `x = (q₁, q₂, n)` is a sum of seven sorts:

1. **positions** `Fin (size x)`, ordered by `<`;
2. **variables of `q₁`**: one element per distinct variable name occurring in `q₁` (answer
   variables and atom arguments), `cqVars q₁`;
3. **variables of `q₂`**: likewise, `cqVars q₂`;
4. **relation symbols**: one element per distinct symbol occurring in `q₁` or `q₂`,
   `instSyms x`;
5. **atoms of `q₁`**: one element per *entry* of the body list (`Fin q₁.body.length`);
6. **atoms of `q₂`**: likewise;
7. **bound units**: `Fin (min n (|body(q₁)| + |body(q₂)|))`, all marked by `bnd`.

The relations are computed by `encRel` (Bool-valued, a plain `def`):

* `pos` holds on the positions, and `lt` is the order of their indices.
* `ans1 (pos k) (var₁ v)` holds iff `q₁.answerVars[k]? = some v`, and likewise for `ans2`.
* `atom1` holds on the atoms of `q₁`, and `atom2` on those of `q₂`.
* `sym (atom₁ j) (sym r)` holds iff the `j`-th atom of `q₁` has symbol `r`, and likewise
  for `q₂`.
* `arg (atom₁ j) (pos k) (var₁ v)` holds iff the `k`-th argument of the `j`-th atom of
  `q₁` is `v`. For `q₂`, the variable elements of `q₂` are used.
* `bnd` holds on the bound units.

### Choices made

* **Names are identities, not numbers.** Variables and relation symbols are named by
  natural numbers in `Problem` (Problem.NOTES.md, choice 1). Only their identity matters:
  `IsYes` is invariant under renaming the variables of each query and the relation
  symbols bijectively (`Spec.isYes_rename`). So each name becomes an element, and the
  number itself is not recorded. A unary encoding of the names would be exponential, and
  capping them would merge distinct names, so neither applies.
* **Separate variables for `q₁` and `q₂`.** Variables are renamed by `ρ` in Definition 5.4,
  so a name shared by `q₁` and `q₂` means nothing. The two queries therefore get disjoint
  sets of variable elements. Relation symbols *are* shared, since `⊕` compares facts of
  `q₁` and of `ρ(q₂)` symbol by symbol, so both queries use one set of symbol elements.
* **Positions.** There are exactly `size x` positions. Every list to index has at most
  that many entries (answer lists, argument lists; each entry costs at least one bit in
  `size`). The answers and the arguments of all atoms share the same positions, so two
  atoms denote the same fact exactly when they have the same symbol and agree at every
  position. Having `size x` positions also keeps the universe at least as large as the
  declared size. The structure does not record the binary lengths of the names and of `n`,
  which `Problem.size` counts, so this keeps the `le_card` bound linear: `size x ≤ |Univ x|`.
* **Atoms per list entry.** The body is a list. Repeated atoms get separate elements that
  denote the same fact, and they collapse in the set of facts read off the structure, as
  in `canonInst`.
* **The bound `n`: capped, then unary.** `n` is in binary in `Problem.size`, so a unary set
  of `n` elements would break `card_le`. The encoder therefore first replaces `n` by
  `min n B` with `B = |body(q₁)| + |body(q₂)| ≤ size x` (`Spec.capInst`, `Spec.boundCap`),
  then writes it as the set of `bnd` elements. This does not change the answer
  (`Spec.isYes_capInst`). For cores `C₁ ⊆ I_{q₁}` and `C₂ ⊆ I_{q₂}` and any renaming `ρ`,
  `|C₁ ⊕ ρ(C₂)| ≤ |C₁| + |C₂| ≤ B`, so `edit-dist ≤ n` and `edit-dist ≤ min n B` agree.
* **Ill-formed concrete inputs are encoded faithfully, not excluded.** Some inputs violate
  the conditions of `Problem.WellFormed`: unsafe queries, repeated answer variables,
  answer tuples of different lengths, or a symbol used with two arities. They are encoded
  like any other input. Repeated answer variables, for instance, are two positions holding
  the same variable element. `problem` rejects them through `IsYes`. Thus `wfSentence`
  holds on the encoding of *every* instance (`Spec.wf_enc`). It cuts out exactly the
  structures that can be read as an instance, and does not encode the paper's input
  conditions.

### Size bounds

`|Univ x| = size x + |cqVars q₁| + |cqVars q₂| + |instSyms x| + |body(q₁)| + |body(q₂)| +
min n B`. Each summand is at most `size x`, so `|Univ x| ≤ 7 (size x + 1)` (`card_le`).
Also `size x ≤ |Univ x|` (`le_card`). Both bounds are linear.

## Well-formedness (`wfSentence`, `wellFormed`)

`wfSentence` is a first-order sentence, the conjunction of:

1. `lt` is a strict linear order on the positions (irreflexive, transitive, total on `pos`);
2. `ans1`, `ans2`, and every `arg a` are functional (`ans1 p x ∧ ans1 p y → x = y`, …);
3. each of them is defined on an initial segment of the positions: if it has an entry at
   position `p` and `q` is a position before `p`, it has an entry at `q`;
4. every atom (`atom1` or `atom2`) has a relation symbol, and every element has at most one.

`Spec.WFProp` is the same condition as a Lean predicate (`Spec.realize_wfSentence`).
Anything not constrained is allowed and ignored by the reading below:

* elements that play no role, or several roles at once (an element can be an atom of both
  queries, or a position and a variable);
* tuples of `ans1`/`ans2`/`arg` whose position argument is not a position;
* `arg` tuples of elements that are not atoms;
* `lt` between non-positions.

Every finite structure satisfying the sentence can be read as an instance, and the
decoder never rejects one.

## The problem on structures (`Spec.problem`)

`Spec.Reads A x` says that the instance `x` is *read off* the structure `A`. There must be
injective namings `ν₁, ν₂, τ : A → ℕ` (variables of `q₁`, variables of `q₂`, relation
symbols) such that:

* the `k`-th answer variable of `q₁` is `ν₁(v)` iff `ans1 p v` holds for the position `p`
  of index `k`. The index of a position is the number of positions before it (`posIdx`).
  The same holds for `q₂` with `ν₂`.
* the facts of `q₁`'s body (as a set) are exactly the facts `(τ(r), [ν₁(v₀), …])` read off
  the `atom1` elements `a`, where `sym a r` holds and `v_k` is the argument of `a` at the
  position of index `k`. The same holds for `q₂` with `atom2` and `ν₂`.
* `n` is the number of `bnd` elements.

Then `problem A := ∃ x, Reads A x ∧ Problem.IsYes x`. `problem` is
isomorphism-invariant because readings transport along isomorphisms (`Spec.reads_equiv`).
Any two instances read off the same finite structure differ only by renamings of the
variables and symbols and by the order and repetition of body atoms. So they have the
same answer (`Spec.reads_isYes`), and the existential does not choose among instances with
different answers. The encoding of `x` reads `capInst x` (`Spec.enc_reads`). Together with
`isYes_capInst` and `wf_enc`, this gives `Spec.faithful`.

Junk conventions: `problem` is meant for well-formed finite structures. On structures
violating `wfSentence` it may hold or not, and `MainStatement` only concerns
`wellFormed ⊓ problem`.

## The decoder (`Spec.decoding`)

`Spec.decode : FinPresentation L → Option Instance` is a plain computable `def`. It first
decides `WFProp` on the presented structure and returns `none` if it fails. Otherwise it
reads off the instance:

* every element is named by its number (`Fin.val`), for variables and symbols alike;
* the index of a position is the number of positions before it;
* each list (answers of `q₁`, answers of `q₂`, arguments of an atom) has one entry per
  position used, in the order of the indices;
* the body of `q₁` (`q₂`) has one fact per `atom1` (`atom2`) element, in the order of the
  element numbers;
* the bound is the number of `bnd` elements.

The decoded instance is read off the structure (`Spec.reads_decode`), so it has the same
answer as `problem` (`sound`), and every well-formed structure decodes (`total`). The
decoded instance has size polynomial in the structure: the names are below the universe
size, the lists are no longer than the number of positions, and the bound is at most the
universe size.

## Computability

The encoder `encRel` (with the views `ePos`, `eVar1`, …) and the decoder `decode` are
plain `def`s, and both have been run on small instances. Encoding an instance, presenting
it on `Fin |Univ x|` and decoding it gives the instance back up to renaming of names, with
its bound capped. Classical choice appears only in proofs and in the `Prop`-valued
`posIdx`, `Reads` and `problem`.

## The statement

```
def MainStatement : Prop :=
  ((Spec.wellFormed ⊓ Spec.problem) ∈ DescriptiveComplexity.SigmaP 2) ∧
  DescriptiveComplexity.DP.Hard (Spec.wellFormed ⊓ Spec.problem)
```

The first conjunct is the upper bound and the second the lower bound. In the library,
`SigmaP 2` is `Σ₂¹`-definability, and `DP.Hard` is hardness under the library's
first-order reductions. `MainStatement` is stated, not proved or assumed.
