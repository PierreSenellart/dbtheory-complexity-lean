# Notes on `Spec.lean`

`Spec.lean` states Theorem 4.6, item 1 of Comer–Tannen (`MA^PJ_bound` is NP-complete when the
EDB schema Σ contains a unary and a binary relation symbol) with the DescriptiveComplexity
library. The fixed part `q : Problem.Param` is the schema Σ, i.e. a list of arities in which
relation symbol `R` is the index `R`.

| Declaration | Content |
|---|---|
| `Spec.L q` | the relational vocabulary (below), with `(L q).IsRelational` |
| `Spec.problem q` | the semantics on structures, `Spec.Holds` |
| `Spec.wfSentence q`, `Spec.wellFormed q` | the well-formedness sentence and its decision problem |
| `Spec.encoding q`, `Spec.encoding_size q` | the encoding of `Problem.Instance`, with size `Problem.size` (by `rfl`) |
| `Spec.faithful q` | `IsYes q x ↔ (wellFormed q ⊓ problem q)` on the encoding of `x` |
| `Spec.decoding q` | the computable decoder `Spec.decode q`, with soundness and totality |
| `MainStatement` | membership in NP for every `q`, NP-hardness for some `q` (stated, not proved) |

All of these are proved without `sorry` and without new axioms. `MainStatement` is neither
proved nor assumed. The encoder (`Spec.encRel`) and the decoder (`Spec.decode`) are plain
computable definitions. They were also run on small inputs: the round trip renames variables
and constants, sets the error mark on an invalid input, and caps the bound.

## Vocabulary `L q`

For each relation symbol `R` of Σ, of arity `k` (`Spec.arity q R`):

* `atom R` (arity `k`): the query body contains the atom `R(x₁,…,xₖ)`. Its arguments are read
  as **variables**.
* `fact R` (arity `k`): the database contains the fact `R(c₁,…,cₖ)`. Its arguments are read as
  **constants**.

Plus three fixed symbols:

* `ans` (arity 2): `ans(x, c)` means the head variable `x` must be sent to the constant `c`.
  This pairs the head `x̄` with the tuple `a`, position by position.
* `bound` (arity 1): marked elements. Their number is the size bound `k`, written in unary.
* `err` (arity 1): marks a structure that encodes a syntactically invalid input (see below).

Symbols of arity 0 in Σ give nullary relations `atom R` and `fact R`. Two symbols with the same
arity are still distinct (they are different indices), as in `Problem.lean`.

Whether an element acts as a variable or a constant depends **only on where it occurs**: it is a
variable inside `atom` or as the first argument of `ans`, and a constant inside `fact` or as the
second argument of `ans`. The two roles are independent, so one element can be variable number
`j` and also constant number `j`. Variables and constants are separate namespaces in the paper
and in `Problem.lean`, so no "is a variable" predicate is needed. This also keeps such a
predicate out of the semantics and out of well-formedness.

## Semantics (`Spec.Holds`, `Spec.Repairable`)

`Repairable q B H I k` is the paper's Definition 3.1/3.2 stated over any variable type `V` and
any constant domain `D`. It says there exist:

* an assignment `g : V → D`;
* a finite set `Ins` of facts, each well-typed for Σ (`Spec.Typed`, the same as
  `Problem.WellTyped`) and not in `I`;
* a finite set `Del ⊆ I`;

such that `g` satisfies every head constraint `(x, c) ∈ H` (that is, `g x = c`), sends every
body atom into `(I ∪ Ins) \ Del`, and `|Ins| + |Del| ≤ k`. The sum `|Ins| + |Del|` equals
`|Ins ∪ Del|` because `Ins` avoids `I` and `Del ⊆ I`. The sum is used because it needs no
decidable equality on `D`.

On a structure `A`, `Holds q A` is `Repairable` applied to the following data:

* variables `V = A`;
* constants `D = A ⊕ ℕ`: the elements of `A` plus countably many fresh constants. Fresh
  constants are needed because inserted facts may use constants outside the active domain,
  which the paper allows explicitly and `Problem.lean` allows too;
* `B = Atoms`: the pairs `(R, [x₁,…,xₖ])` such that `atom R x̄` holds;
* `I = Facts`: the pairs `(R, [inl c₁,…,inl cₖ])` such that `fact R c̄` holds;
* `H = Ans`: the pairs `(x, inl c)` such that `ans x c` holds;
* `k`: the number of `bound`-marked elements (`Spec.boundCard`).

The PJ conditions are **not** part of `problem`. They belong to well-formedness, which matches
the paper, where `Q ∈ PJ` is a condition on the input. Isomorphism invariance is proved in
`Spec.holds_iso`.

`Spec.isYes_iff` shows that `Problem.IsYes q x` is exactly `Spec.Valid q x` (below) together with
`Repairable` over `V = D = ℕ`, read from `x`. The body, the database and the pairs of
`x.query.head.zip x.tuple` are each read as sets. Because `len(a) = len(x̄)`,
`head.map g = tuple` is the same as `g` satisfying every pair of the zip.

## Encoding (`Spec.encoding`, `Spec.encRel`)

**Universe.** The universe is `Fin (Problem.size x)`, one element per unit of the declared size.
So `Nat.card = size`, and both polynomial bounds hold with constant 1 and degree 1. This padding
is needed. `Problem.size` counts the binary length of every identifier (variables, constants,
relation indices) and every repeated list entry. Neither has a counterpart in a structure:
identifiers matter only up to equality, and repeated atoms or facts are the same set element.
Without padding, the no-compression bound `le_card` would fail. For example, a single constant
`2^1000` has size about 1000 but needs only one element.

**Names.** `Spec.vars x` lists the variables of the input without repetition: head variables
first, then the body variables in order. `Spec.consts x` does the same for the constants:
tuple first, then database facts. Element `j` is variable `vars x[j]` and also constant
`consts x[j]`. Both lists are strictly shorter than `size x`, so every variable and every
constant gets its own element. Elements past the end of a list are not variables (or not
constants).

**Relations.**

* `atom R y` holds iff every `y i` numbers a variable and `(R, [vars[y₁],…])` is in the body.
* `fact R c` holds iff every `c i` numbers a constant and `(R, [consts[c₁],…])` is in the
  database.
* `ans x c` holds iff `x` numbers a variable, `c` numbers a constant, and
  `(vars[x], consts[c]) ∈ head.zip tuple`.
* `bound a` holds iff `a < min(k, |body|)`.
* `err` holds on every element when `Spec.Valid q x` fails, and on none otherwise.

**The bound `k` (unary, capped).** `k` is written in binary in `Problem.size`, so a marked set
of `k` elements would break the no-padding bound `card_le`. The encoder therefore replaces `k`
with `min(k, |body|)`, where `|body|` is the length of the body list. This bound is polynomial
in the size (`|body| < size`), so the marked elements `0,…,min(k,|body|)-1` exist. The cap does
not change the answer: a valid input always has a repair of size at most `|body|`
(`Spec.repairable_length`), and `Spec.isYes_iff_cap` records this. All other numbers in the
input are identifiers, not quantities, so they become elements as described above.

**Invalid inputs (`err`).** `Spec.Valid q x` is the decidable syntactic part of `IsYes`:

* `Q` is PJ over Σ, meaning body atoms are well-typed and have no repeated variable, the head
  has no repeated variable, and every head variable occurs in the body;
* every fact of `I` is well-typed;
* `len(a) = len(x̄)`.

Some violations cannot be represented in the vocabulary at all: an atom or fact with an unknown
symbol or the wrong arity, a repeated head variable (the `ans` pairs collapse it), or a length
mismatch (the zip truncates). So the encoder runs this check and marks every element with
`err` when it fails. The well-formedness sentence forbids `err`. Invalid inputs therefore encode
to ill-formed structures, where `wellFormed ⊓ problem` is false, just as `IsYes` is. The check
is a simple polynomial-time syntax check, the structural analogue of a malformed input string.
It does not decide the answer.

## Well-formedness (`Spec.wfSentence`, `Spec.WF`)

The sentence is the conjunction of four first-order sentences. `Spec.realize_wfSentence` proves
it equivalent to the predicate `Spec.WF`:

1. `wfNoErr`: no element is marked `err`.
2. `wfAtomsDistinct`: no `atom R y` repeats an element (body atoms are selection-free).
3. `wfAnsFunctional`: `ans(x, c) ∧ ans(x, c') → c = c'`. Each head variable occurs once, which
   is how `x̄` having no duplicates shows up once the head is a set of pairs.
4. `wfAnsSafe`: every `x` with some `ans(x, c)` occurs in some `atom` (safety of the rule).

Nothing else is required. Typing and arities are enforced by the vocabulary. `len(a) = arity(Q)`
holds by construction, since head and tuple are read off the same pairs. Roles need no
condition (see above). The encoding of a valid input satisfies all four (`Spec.wf_enc`).

## Decoding (`Spec.decode`, `Spec.decoding`)

From a presentation `S` on `Fin S.card`, `Spec.decodeRaw` reads an input:

* element `j` becomes variable `j` and constant `j`;
* the body lists `(R, [y₁,…,yₖ])` for every tuple with `atom R y`. All `k`-tuples over
  `Fin S.card` are enumerated without recursion. The decoder runs through the numbers
  `m < S.card ^ k` (`List.finRange`) and reads each `m` as the tuple of its `k` digits in base
  `S.card` (`finFunctionFinEquiv.symm m`). Here `k = arity q R` is fixed by the schema, so
  `S.card ^ k` is a polynomial in the size of the structure;
* the database is read the same way from `fact`;
* the head and the tuple are the first and second components of the list of `ans` pairs
  (`Spec.decodePairs`);
* `k` is the number of marked elements.

`Spec.decode` returns this input when it is `Valid`, and `none` otherwise.

* **Soundness:** whenever the decoder returns an input, that input is valid, and then
  `IsYes ↔ problem` on the presented structure. This is proved by renaming variables (element
  `j` to `j`) and constants (element `j` to `inl j`, extended to a bijection `ℕ ≃ A ⊕ ℕ`).
* **Totality:** on a well-formed presentation, the decoded input is always valid, so the
  decoder returns `some`.

## Other choices

* The encoded structure forgets the names of variables and constants, repeated atoms or facts,
  and the value of `k` above `|body|`. None of these affects the answer.
* `MainStatement` is the definition required by the task, verbatim. Hardness "for some `q`"
  ranges over `Problem.Param`, which only contains schemas with a unary and a binary symbol.

## Changes from the previous statement

The linter rejected the previous statement for one reason only: the recursive enumeration of
tuples, `Spec.tuples`, in the decoder (the result of the recursive call was used under
`List.flatMap`). `Spec.tuples` has been removed. `Spec.decodeAtoms` and `Spec.decodeFacts` now
enumerate the `k`-tuples directly, as
`(List.finRange (S.card ^ arity q R)).map fun m => finFunctionFinEquiv.symm m`. The enumeration
is written inline in these two definitions rather than in a separate function, because the
linter checks the power `S.card ^ arity q R` with the actual arguments: `S.card` is a count and
`arity q R` is fixed. Inside a separate function of `N` and `k`, the power `N ^ k` would require
`N` to be fixed. The lemma `mem_tuples` now states that every tuple is
`finFunctionFinEquiv.symm m` for some `m`, and the proofs of `mem_decodeAtoms` and
`mem_decodeFacts` use it.

Nothing else changed. The vocabulary, the problem on structures, the well-formedness sentence,
the encoder (with its cap of `k` at `|body|`, written in unary as the number of `bound`
elements), the faithfulness proof, and the decoder's output are all the same as before. Neither
`Coding.Budget.fix` nor any `Spec.Bound` certificate is needed.
