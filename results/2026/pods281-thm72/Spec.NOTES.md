# Notes on `Spec.lean`

`Spec.lean` states Theorem 7.2 with the DescriptiveComplexity library. It does not prove the
theorem. Each instance `(D, Q, S, th)` of `Problem.Instance` is written as a **word** over a
seven-letter alphabet. The word is presented as a finite structure: its positions, in their
linear order, each marked with its letter. Everything except `MainStatement` is proved, with no
`sorry` and no new axioms. `scripts/check.sh` prints `CHECK PASSED`.

## Vocabulary (`Spec.L q`)

`L q` is the same vocabulary `wordLang` for every fixed part `q`. It has:

* a binary relation `lt`, the order of the positions;
* one unary relation `sym t` for each letter `t : Tok`, marking the positions that carry `t`.

The letters (`Spec.Tok`) are:

| letter | meaning |
|---|---|
| `b0`, `b1` | binary digits |
| `e1` | ends a number |
| `e2` | ends a list of numbers |
| `e3` | ends a section |
| `u` | unary mark: for `V_elem` and `V_{Q,D}`, the threshold is the number of positions carrying `u` |
| `p` | padding, carries no information |

The vocabulary has no function symbols, so it is relational (`(L q).IsRelational`).

## The word of an instance (`Spec.ser q I`)

The word has five **sections**, each followed by `e3`:

1. **The database.** One list `rel :: vals` per tuple `rel(vals)`, in the order of the list
   `I.db`.
2. **The head of the query.** A single list.
3. **The body of the query.** One list `rel :: vars` per atom `rel(vars)`, in order.
4. **The set `S`.** One list per tuple, in order.
5. **The threshold section** (see below).

Within a section, each list of numbers is followed by `e2`, and each number by `e1`.

A number is written in **binary**, most significant digit first, without leading zeros. `0` is
written as one digit `b0`. A number `n` therefore takes exactly `Problem.bits n` digits.

All lists are kept as lists: in order, with any duplicates. Positions in the query body matter
in `Problem.coverWeights` (atoms are indexed by `Fin q.body.length`). Keeping everything in
order means the word determines the instance exactly, apart from the threshold in the capped
case below.

### The threshold

The encoding depends on the kind of volume assignment, through `Spec.countCase q`.

**`V_elem` and `V_{Q,D}`: capped, then unary.**

* The threshold section is empty.
* After the five sections, the word has `cap I` letters `u`, followed by `pad I` letters `p`.
* `cap I = min (max ⌈th⌉ 0) (|head| + |db| + 1)`.
* `pad I = bits |num th| + bits (den th)`, the bit length of the threshold.

Capping does not change the answer (`Spec.isYes_capped`). In a yes-instance `S = ∅`, so only
`δ_V({t})` is ever compared with the threshold, and it is a natural number:

* for `V_elem` it is `|toFinset t| ≤ |t| = |head|`;
* for `V_{Q,D}` it is the number of facts of `β_{Q,D}(t)`, a set of facts of `D`, so it is at
  most `|db|` (`Spec.delta_singleton`).

For a natural number `n < |head| + |db| + 1`, `th ≤ n ↔ cap ≤ n` (`Spec.threshold_iff`). The
bound `|head| + |db| + 1` is at most `Problem.size I` (`Spec.cap_le`).

**Why the capped threshold is unary.** This follows the task's rule. `Problem.size` counts the
threshold by its bit length, so writing the raw value in unary would break the no-padding bound
`card_le`. After capping, the value is at most the size of the instance and can be written in
unary. It is then the size of a marked set: the positions carrying `u`.

**Why the padding.** Capping alone breaks the no-compression bound `le_card`. Consider the
instances with empty database, query and `S`, and threshold `-2^k`:

* `Problem.size` grows like `k`;
* the capped threshold is `0`, so without padding the word would have a constant 5 letters.

The `pad I` letters `p` restore `le_card`. The padding is exactly the length of what the capping
removed. Reading a word ignores it.

**`V^w_elem`: binary.**

* The threshold is compared with `Σ_{a ∈ t} w(a)`, for an arbitrary real weight function `w`.
* No cap preserves the answer for every `w`, so the threshold is written exactly.
* The threshold section is the single list `[sign, |num|, den]` of its reduced fraction, where
  `sign` is `1` for a negative threshold and `0` otherwise.
* The encoder cannot decide properties of `w`, since it must be computable. So it treats every
  `V^w_elem` the same way.

### Why the other numbers are binary

Relation names, data values and variables are natural numbers counted by their bit length in
`Problem.size`. Writing them in unary would break `card_le`. Capping them could change the
answer:

* **Relation names.** The answer depends on membership in the arbitrary set `Σ.rels` and on
  `Σ.arity`, so distinct names cannot be merged.
* **Data values.** The answer depends on which values are equal, and for `V^w_elem` on the weight
  `w(a)` of the actual value `a`.
* **Variables.** The answer depends on which variables are equal.

So they are written in binary, which keeps their identity exactly.

### Size bounds

Here `extra I` counts one `e1` per list entry, and `extra I ≤ size I` because every entry has at
least one bit. The length of the word is:

* `|ser q I| = size I + extra I + 9` for `V^w_elem` (`Spec.length_ser_bin`);
* `|ser q I| + 1 = size I + extra I + 5 + cap I` for `V_elem` and `V_{Q,D}`
  (`Spec.length_ser_count`).

Since `cap I ≤ size I`, both cases give `size I ≤ |ser q I| ≤ 9 · (size I + 1)`. These are the
`card_le` and `le_card` fields, both linear. `encoding_size` holds by `rfl`.

## Reading a word (`Spec.decodeWord q w`)

Reading a word is **total**: every word describes an instance. It works as follows:

* **Splitting.** It splits at `e3`, then `e2`, then `e1`. Whatever follows the last terminator of
  each level is dropped. This includes the `u` and `p` letters after the sections.
* **Missing or extra parts.** A missing section, list or entry reads as empty, or as `0`. Extra
  sections and entries are ignored.
* **Numbers.** Inside a number, `b1` is the digit 1 and any other letter is the digit 0. So
  leading zeros are allowed, and an empty number is `0`.
* **Tuples and atoms.** A list `l` of the database or body section gives the tuple or atom with
  relation name `l.headD 0` and arguments `l.tail`.
* **Threshold, `V_elem` and `V_{Q,D}`.** It is the number of letters `u` anywhere in the word.
* **Threshold, `V^w_elem`.** It is `±num/den`, read from the first list of the fifth section. A
  zero denominator gives `0`, as division in `ℚ` does.

Round trip (`Spec.decodeWord_ser`): `decodeWord q (ser q I)` is

* `I` itself for `V^w_elem`;
* `I` with its threshold replaced by `cap I`, for `V_elem` and `V_{Q,D}`.

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

`wfSentence q` is the first-order sentence `wordSentence`, which says the structure is a word
structure:

* `lt` is irreflexive, transitive and total;
* every element satisfies exactly one `sym t`.

The sentence is written with the library's `fo%` syntax. `Spec.realize_wordSentence` proves it
equivalent to `Spec.WordLike`.

This sentence cuts out exactly the structures that represent instances:

* a finite structure satisfies it if and only if it is isomorphic to the structure of a word.
  This is proved for presented structures by `Spec.readEquiv` and `Spec.wordLike_word`, and
  every finite structure is isomorphic to a presented one;
* every word describes an instance.

`wellFormed q` is `DecisionProblem.ofSentence (wfSentence q)`. It is `noncomputable`, as is the
sentence; the encoder and the decoder are computable.

## The problem (`Spec.problem q`)

`problem q` holds on `A` when `A` is isomorphic to the structure of some word `w` and
`Problem.IsYes q (decodeWord q w)`. It is isomorphism-invariant by composing isomorphisms.

Word structures are rigid (`Spec.word_rigid`): isomorphic word structures come from the same
word. So on the structure of a word `w`, the problem is exactly
`Problem.IsYes q (decodeWord q w)` (`Spec.problem_word`). On structures that are not word
structures it is false; `wellFormed q` excludes those anyway.

## Faithfulness (`Spec.faithful`)

The claim is `Problem.IsYes q I ↔ (wellFormed q ⊓ problem q)` on the encoded structure of `I`.

* The encoded structure of `I` *is* the structure of the word `ser q I`.
* It satisfies `wfSentence` (`Spec.wordLike_word`).
* By `problem_word`, `decodeWord_ser` and `isYes_capped`, the problem holds on it exactly when
  `I` is a yes-instance.

## Decoding (`Spec.decoding`)

The decoder `Spec.decode` takes a `FinPresentation` and works as follows:

1. It checks, by finite enumeration, that the presented structure is a word structure
   (`Spec.WordLikeB`, which is `WordLike`). If not, it returns `none`.
2. It reads the word by ranks: the rank of an element is the number of elements before it, and
   position `k` of the word is the letter of the element of rank `k` (`Spec.readWord`).
3. It returns `some (decodeWord q (readWord S))`.

The two proof fields:

* **`sound`.** The rank map is an isomorphism from the presented structure to the structure of
  the word read (`Spec.readEquiv`). Then `problem_word` applies.
* **`total`.** A well-formed presentation passes the check.

## Computability

The encoder (`Encoding.relBool`, via `Spec.wordRel`) and the decoder (`Decoding.dec`) are plain
computable definitions. `scripts/CheckSpec.lean` compiles both. They were also run with `#eval`
on small instances, which confirmed:

* the round trip through `wordPres (ser q I)`, for both kinds of threshold;
* that a negative fractional threshold decodes to `0` under `V_elem` and stays exact under
  `V^w_elem`;
* that `none` is returned on a non-word presentation.

## The statement

`MainStatement` is exactly the required definition:

    ∀ c, ∃ q, Problem.caseOf q = c ∧ NP.Hard (Spec.wellFormed q ⊓ Spec.problem q)

It is neither proved nor assumed.
