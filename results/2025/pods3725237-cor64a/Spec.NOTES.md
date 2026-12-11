# Notes on `Spec.lean`

## What changed from the previous statement

The previous statement (`previous/`) was rejected by the lint of the decoder. The flag was on
`Spec.run`, the fold of the parser step `Spec.step`: on the token `disj`, the step read the
stack three times (`takeWhile` twice, `dropWhile` once) and passed what it read through
`List.filterMap`, so a value that grows along the fold was used more than once and under an
operation that the linter does not count as adding to its size.

Only the parser changed. The vocabulary (`lt` and the 14 unary `tok t`), the tokens, the
token string of an instance (`toks`, so the encoder), the problem on structures (`Spells`
and `IsYes q (parse l)`), and the well-formedness sentence are the same as before.

* The stack items `out z` and `atom x r y` are replaced by a single item `body os as`, the
  part of a disjunct read so far. `atom` and `out` add to the body on top of the stack (or
  start one), and `disj` closes the body into a CRPQ. Every case of the new `step` matches
  the top of the stack once and builds the new stack from the parts it matched with
  constructors only. No recursion other than this fold is used, so `Coding.Budget` and size
  certificates (`Spec.Bound`) are not needed.
* The helper functions `Item.isBody`, `Item.getOut?` and `Item.getAtom?` are gone.
* On encodings the parser returns the same result as before: `Spec.parse_toks`, with the
  same statement, is proved again with new lemmas (`run_atoms`, `run_outs`, `run_crpqToks`,
  `run_query`, using `NoBodyTop` and `pushBody`). On strings that are not encodings the new
  parser can return different instances than the old one: for example, output variables
  that come after atoms join the same disjunct. Every string still parses to some instance,
  and `problem q` is defined through this new `parse`.
* The lint flags nothing on the decoder. It still flags recursions of the encoder
  (`Spec.bitToks`, well-founded; `Spec.reToks` and `Problem.regexSize`, two calls). For a
  hardness statement only the decoder side is checked (`scripts/lint-sides` is `dec`), so
  the encoder was left as it was.

`Spec.lean` states Corollary 6.4, item 1, of *Minimizing Conjunctive Regular Path Queries*
(Figueira, Morvan, Romero): the CRPQ and UCRPQ minimization problems are ExpSpace-hard,
even when the input query has path-width at most 1. The concrete problems are
`Problem.IsYes q` for `q : Problem.Param` (see `Problem.NOTES.md`). `MainStatement` claims
`EXPSPACE.Hard (Spec.wellFormed q ⊓ Spec.problem q)` for both values of `q`. It is stated,
not proved.

## The encoding in one paragraph

An instance is written as a **token string**. The structure that encodes it has one element
per position of the string. A binary relation `lt` orders the positions, and one unary
relation `tok t` per token `t` marks the positions that hold `t`. In the string, letters and
variables are in binary. The alphabet comes in increasing order, and each disjunct of the
query lists its output variables and then its atoms. Regular expressions are in prefix
notation. The bound `k` is capped at the size of the instance and then written in unary, as
the number of positions marked `kUnit`. A total parser reads any token string back as an
instance. The problem holds on a structure when the structure spells a token string whose
parse is a yes-instance.

## Vocabulary (`Spec.Lang`, `Spec.L q`)

* `lt : 2`, the order of positions, and `tok t : 1` for each of the 14 tokens `t : Tok`.
* The vocabulary does not depend on `q`: `L q := Spec.Lang` for both problems. Only the
  problem `problem q` depends on `q`, through `Problem.IsYes q`.
* Tokens (`Spec.Tok`):
  * `d0`, `d1`: binary digits. `stop` closes a number.
  * `letter`: an alphabet letter follows.
  * `disj`: starts a disjunct.
  * `out`: an output variable follows.
  * `atom`: an atom follows.
  * `zero`, `eps`, `chr`, `plus`, `comp`, `star`: regular-expression constructors.
  * `kUnit`: one unit of the bound.

## The token string of an instance (`Spec.toks`)

`toks I = letters ++ disjuncts ++ kUnit^(min k (size I))`, where:

* **Numbers** (letters and variables), `numToks n`: the binary digits of `n`, least
  significant first, then `stop`. `0` is just `stop`. Exactly `natSize n = Nat.size n + 1`
  tokens.
* **Alphabet**: for each letter `a`, in increasing order (`Finset.sort`), the tokens
  `letter`, then `numToks a`. Sorting makes the encoding a function of the `Finset`.
* **Query**: for each disjunct `γ`, in list order:
  * `disj`;
  * for each output variable `z`, in order (repetitions kept): `out`, then `numToks z`;
  * for each atom `(x, r, y)`, in order: `atom`, then `numToks x`, then `reToks r`, then
    `numToks y`.
* **Regular expressions** (`reToks`), prefix notation:
  * `zero`, `eps`;
  * `chr` followed by `numToks a`;
  * `plus`/`comp` followed by the two operands;
  * `star` followed by the operand.

  The left and right operands are kept in order, so the expression is recorded exactly. A
  regular expression takes exactly `regexSize r` tokens.
* **Bound**: `cappedBound I = min k (Problem.size I)` copies of `kUnit`, at the end.

## Choices about numbers

* **The bound `k` is unary, after capping.** `Problem.size` counts `k` in binary, so writing
  `k` itself in unary would break `card_le`. It is first replaced by
  `min k (Problem.size I)`, which is linear in the size of the instance, and then written in
  unary as the size of the marked set of `kUnit` positions.
  * *The cap does not change the answer* (`Spec.isYes_capped`). Every disjunct `γ` of the
    input has at most `crpqSize γ ≤ Problem.size I` atoms. So if `k > size I`:
    * any candidate for the capped bound is also a candidate for `k`;
    * conversely, a yes-instance for `k` satisfies `InputOK`, so the input query itself
      (for the CRPQ problem, its single disjunct) is a candidate for the capped bound,
      equivalent to itself.
  * *Why cap at the size and not at the largest number of atoms.* `le_card` needs the size,
    which includes `natSize k`, to be polynomial in the number of positions. With the cap at
    `size I`:
    * if `k ≥ size I`, the `kUnit` positions alone number `size I`;
    * otherwise there are `k ≥ natSize k - 1` of them.
* **Letters and variables are binary.** `Problem.size` counts them in binary (`natSize`), so
  a unary encoding would blow up exponentially (`card_le`). Capping is not available for
  them: they are names, and changing a name can change the answer. They are kept exactly,
  with their numeric values. So the token string records the instance exactly, up to the cap
  of `k`, and no renaming of letters or variables happens anywhere in the encoding.

## Size bounds (`Encoding.card_le`, `Encoding.le_card`)

`Encoding.size` is `Problem.size` itself (`Spec.encoding_size` is `rfl`). The universe of the
encoding of `I` is `Fin (toks I).length`. The proved bounds are:

* `(toks I).length ≤ 3 · (size I + 1)`:
  * the alphabet and the query take between their size and twice their size, since every
    letter, output and atom adds one introducing token to its own size;
  * the bound takes `min k (size I) ≤ size I` positions.
* `size I ≤ (toks I).length + 1`.

## Reading a token string back (`Spec.parse`)

`parse` is total. It runs a stack machine (`Spec.step`) over the string from right to left
(`List.foldr`), as for prefix notation:

* `stop` pushes `0`. A digit `d` replaces the number `n` on top with `2n + d`.
* Regular-expression constructors pop their operands and push the expression. `chr` pops a
  number.
* `letter` pops a number and pushes the letter.
* The disjunct being read is kept on the stack as a *body* item (`Item.body os as`: the
  output variables and the atoms read so far). Reading from right to left, the atoms of a
  disjunct come first, then its output variables, then its `disj` token:
  * `atom` pops a number, an expression and a number, and puts the atom in front of the
    atoms of the body on top of the stack, or starts a new body if the top is not a body;
  * `out` pops a number and puts it in front of the outputs of the body on top of the stack,
    or starts a new body;
  * `disj` turns the body on top of the stack into the CRPQ with its outputs and atoms, in
    order, or pushes the CRPQ with no output and no atom if the top is not a body.
* `kUnit` is skipped.
* Any other token whose arguments are missing leaves the stack unchanged.

The parsed instance has:

* as alphabet, the set of letter items left on the stack;
* as query, the list of CRPQ items left on the stack, in order;
* as bound, the number of positions marked `kUnit`, wherever they are.

Any other items are ignored. So **every** token string reads as some instance: strings that
are not encodings are not rejected, they denote the instance the parser returns.
`Spec.parse_toks` states `parse (toks I) = { I with bound := cappedBound I }`.

## The problem (`Spec.problem`) and well-formedness (`Spec.wfSentence`)

* `Spells A l` (structure `A` spells token string `l`): there is a bijection from `A` onto
  the positions of `l` that carries `lt` to the order of positions, and under which an
  element is marked `tok t` exactly when its position holds `t`. A structure spells at most
  one string (`Spec.spells_unique`, using the uniqueness of order isomorphisms between
  `Fin n`s), and spelling is isomorphism-invariant.
* `problem q A := ∃ l, Spells A l ∧ Problem.IsYes q (parse l)`.
* `wfSentence q` is the first-order sentence (written with the library's `fo%` syntax)
  saying:
  * `lt` is irreflexive, transitive and total (`x < y ∨ x = y ∨ y < x`);
  * every element carries some token;
  * no element carries two different tokens.

  Its meaning is `Spec.WFProp` (`Spec.realize_wfSentence`). On a finite structure it holds
  exactly when the structure spells some token string. So `wellFormed q ⊓ problem q` holds
  on a finite structure exactly when the structure is a token string whose parse is a
  yes-instance.
* Well-formedness does not ask the string to be syntactically valid (e.g. balanced prefix
  notation). That is not needed, because the parser is total. It mirrors the library's
  binary subset-sum decoding, where junk decodes to a concrete instance rather than being
  excluded.
* The instance with empty alphabet, empty query and `k = 0` is encoded by the empty
  structure (no tokens). The decoder is only required to handle nonempty structures.

## Faithfulness (`Spec.faithful`)

* The encoding of `I` is well-formed and spells `toks I` (through the identity).
* Since a structure spells at most one string, `problem q` on it is
  `IsYes q (parse (toks I)) = IsYes q {I with bound := cappedBound I}`, which is equivalent
  to `IsYes q I`.

## Decoding (`Spec.decoding`)

The decoder `Spec.decode` is computable. On a presented structure `S`:

1. It decides `WFProp` by brute force over the finite universe (`Spec.wfB`). If that fails,
   it returns `none`.
2. Otherwise it computes the rank of each element (the number of elements below it in `lt`).
3. It reads the token at each rank (`Spec.readList`) and returns `parse` of that string.

On a well-formed structure the rank map is a bijection that carries `lt` to the order of
positions, so `S` spells `readList S` (`Spec.spells_readList`). Soundness then follows from
the uniqueness of the spelled string, and totality follows from `realize_wfSentence`. Both
the encoder (`Spec.encRel`, the `relBool` of `Spec.encoding`) and the decoder are plain
computable definitions. The new parser was run on a sample instance (two letters; three disjuncts, one of them
with no output and no atom), which round-trips with its bound capped.
`wfSentence` and `wellFormed` are `noncomputable`, as the library's formula builders
are, but neither the encoder nor the decoder uses them.
