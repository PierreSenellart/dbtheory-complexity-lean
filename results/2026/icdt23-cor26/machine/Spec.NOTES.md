# Notes on `Spec.lean`

`Spec.lean` states Corollary 26 of Oriol, *Conjunctive Query Containment with Safe Negation and
TGD One-Boundedness* (ICDT 2026): "Deciding `CQ¬_HT` membership is EXPTIME-hard".

## The statement

```lean
def MainStatement : Prop :=
  Cslib.Complexity.PolyTimeHard @Cslib.Complexity.EXP Spec.enc {i | Problem.IsYes i}
```

`PolyTimeHard C encB B` (cslib-frontier, `Computability/Complexity/Reduction.lean`) says: for
every type `α : Type`, every encoding `encA : α ↪ List Bool` and every `A ∈ C encA`, there is a
map `f : α → Problem.Instance`, computable in polynomial time by a multi-tape Turing machine with
respect to `encA` and `Spec.enc`, such that `a ∈ A ↔ f a ∈ B`. Here `C` is `EXP`
(`Computability/Complexity/Classes/EXP.lean`): the problems decidable in time `O(2 ^ n ^ k)` for
some `k`, where `n` is the length of the encoded instance. `B` is the set of queries that belong to
`CQ¬_HT` (`Problem.IsYes`, see `Problem.NOTES.md`). This is EXPTIME-hardness under
polynomial-time many-one reductions, the standard reading of "EXPTIME-hard".

## What changed from the previous statement

The previous statement was rejected by the encoding lint (`scripts/EncodingLint.lean`). Its
encoder concatenates codes (`++` in `encAtom`, `encList` and `encQuery`) and defines `encNat` by
well-founded recursion. That lint accepts only encodings that write the instance down with no
concatenation, and the statement gave no decoder.

**The encoding is unchanged.** `Spec.enc` and all of its parts are exactly as before, bit for
bit. `enc_length_le` and `size_le_enc` are unchanged, and so is `MainStatement`. The change is a
decoder added to the statement file, `Spec.dec : List Bool → Option Problem.Instance`, with the
proof `Spec.dec_enc : ∀ i, Spec.dec (Spec.enc i) = some i`. `Spec.lean` now also imports
`Coding`, for `Coding.Budget`. Keeping the encoding was possible because the fault was that the
way back from a bit string to an instance had no checkable cost. The decoder supplies that way
back, and the hardness statement needs only the decoder to pass the running-time lint
(`scripts/lint-sides` is `dec`).

## The encoding `Spec.enc`

`Spec.enc` maps a query (`Problem.Instance`, which is `Problem.Query`) to a bit string. It is
built from four computable functions, each writing a self-delimiting code. Bits are written as
`true`/`false`.

| Function | Encodes | Code |
|---|---|---|
| `encNat n` | a natural number | binary, least significant bit first. Each bit `b` is written as the pair `true, b`. The number ends with one `false`. Zero is `[false]`. Length: `2 * Nat.size n + 1`. |
| `encList f l` | a list, with element code `f` | each element `x` is written as `true` followed by `f x`. The list ends with one `false`. |
| `encTerm t` | a term | `true` then `encNat v` for the variable `var v`; `false` then `encNat c` for the constant `const c`. |
| `encAtom a` | an atom | `encNat a.pred` followed by `encList encTerm a.args`. |
| `encQuery q` | a query | `encList encAtom q.pos` followed by `encList encAtom q.neg`. |

`Spec.enc` is `encQuery`, packaged with its injectivity proof as a `Function.Embedding`.

Example: the query with positive atom `5(var 0, const 2)` and negated atom `5(var 0, var 0)`
encodes as the 36 bits `1 11 10 11 0 1 1 0 1 0 10 11 0 0 0 | 1 11 10 11 0 1 1 0 1 1 0 0 0`
(`1` = `true`, `0` = `false`; spaces and the bar only for readability). This was checked with
`#eval`.

### Choices

1. **Self-delimiting codes.** Every code is prefix-free, so the codes can be concatenated with no
   separators. The Lean proof of injectivity rests on this. `Spec.PrefixFree f` says that
   `f a ++ r = f b ++ s` implies `a = b` and `r = s`. It is proved for `encNat`, `encTerm` and
   `encAtom`, and it is preserved by `encList`. Injectivity of `encQuery` follows.
2. **Numbers in binary.** Predicate names, variable names and constant names are written in
   binary, as in `Problem.size`. A unary code would make the encoding exponentially longer than
   the size. Each bit is doubled (`true, b`) so that the end of a number can be marked by a
   single `false`. This only changes lengths by a constant factor.
3. **Bit order.** Least significant bit first. `encNat` is defined by well-founded recursion on
   `n / 2`, and this order makes that recursion direct. The order has no effect on lengths.
4. **Lists.** Each element carries a continuation bit (`true`), and the list ends with `false`.
   The length of the list is not written separately. Lists are encoded in order, repetitions
   included, so different lists denote different instances even when they denote the same
   conjunction. This matches `Problem.Instance`, which is the list-based syntax. Order and
   repetitions do not change `Problem.IsYes`, so the problem is unaffected.
5. **Arity.** The arity of an atom is not written. It is the length of the argument list, as in
   `Problem.Atom`.
6. **Term kinds.** One bit says whether a term is a variable or a constant. Variables and
   constants with the same number are different terms (see `Problem.NOTES.md`, choice 4).
   Queries have no labelled nulls (choice 5 there), so the encoding has no code for them.
7. **No validity conditions.** Every query has a code, including unsafe queries. Unsafe queries
   are no-instances by `Problem.IsYes`. Bit strings that are not the code of any query are not
   instances at all. `PolyTimeHard` only uses `Spec.enc` on actual instances, as the output
   encoding of the reductions. The decoder `Spec.dec` (below) reads an instance back from its
   code.

## The decoder `Spec.dec`

`Spec.dec` is a recursive-descent parser. Each of its parts reads the code of one kind of value
at the front of a word, and returns the value with the rest of the word, or `none`.

| Function | Reads | How |
|---|---|---|
| `parseNat` | `encNat n` | Structural recursion on the word. `false` gives `0`. `true, b` followed by the code of `m` gives `2 * m + b.toNat`. Anything else gives `none`. |
| `parseListB p` | `encList f l`, elements read by `p` | A recursion on a budget (`Coding.Budget.fix`). `false` ends the list. `true` is followed by one element, read by `p`, and then the rest of the list (the recursive call). The empty word fails. |
| `parseList p w` | the same | `parseListB p w`, started with `Coding.Budget.run` and the budget `w.length + 1`. |
| `parseTerm` | `encTerm t` | The kind bit, then a number. |
| `parseAtom` | `encAtom a` | A number (the predicate name), then a list of terms. |
| `dec` | `encQuery q` | A list of atoms (positive), then a list of atoms (negated). After that the word must be empty, otherwise `none`. |

### Choices for the decoder

1. **Exact inverse on codes, `none` on leftovers.** `dec` returns `none` when the word has bits
   left after the two lists of atoms, so `dec` does not accept a code with junk appended. On
   words that are not codes, `dec` may return an instance or `none`. For example, `parseNat`
   accepts a number written with leading zero bits (a most significant pair `true, false`).
   Only `dec_enc` is required.
2. **Budget.** Each call of the list recursion reads at least one bit: an element is preceded by
   `true`, and the list ends with `false`. So the length of the word plus one bounds the number
   of calls. `parseListB_raw` proves that on `encList f l ++ r` the recursion makes exactly
   `l.length + 1` calls, provided that the budget and the depth bound are both at least that
   number. `length_encList_ge` shows that `l.length + 1 ≤ (encList f l).length`, so the budget
   `w.length + 1` is always enough on codes.
3. **Numbers by structural recursion.** `parseNat` recurses on the tail `r` of `true :: b :: r`,
   which Lean accepts as structural recursion. The lint accepts it on its own (`RECOK`), so no
   budget is needed for it.

### Proofs

* `parseNat_encNat`: `parseNat (encNat n ++ r) = some (n, r)`, by strong induction on `n`.
* `parseTerm_encTerm`: `parseTerm (encTerm t ++ r) = some (t, r)`.
* `parseListB_raw`, `parseList_encList`: if `p (f a ++ s) = some (a, s)` for all `a` and `s`,
  then `parseList p (encList f l ++ r) = some (l, r)`.
* `parseAtom_encAtom`: `parseAtom (encAtom a ++ r) = some (a, r)`.
* `dec_enc`: `dec (enc i) = some i`.

A sanity run with `#eval` (not part of the files) returns the query of the example above when
`dec` is applied to its code. It returns `none` for the empty word, and for the code with one
extra bit appended.

### Running-time lint

`scripts/EncodingTimeLint.lean` reports, for the decoder, no flag. `Spec.parseNat` is an
accepted structural recursion (`RECOK`) and `Spec.parseListB` is a recursion on a budget
(`BUDGET`). No `Spec.Bound` theorem is needed: the budgets `w.length + 1` and `r.length + 1` are
counts as they stand.

On the encoder side, which the hardness statement does not need, the lint reports a single
flag: `Spec.encNat` is defined by well-founded recursion on `n / 2`. That definition is kept
as it was, so that the encoding stays the one of the previous statement. Each call halves the
number, so the number of calls is its bit length plus one.

## Size bounds

`Problem.size` counts `max 1 (Nat.size n)` for each number, plus one for each term, one for each
atom, and one for the query. The proved bounds are linear:

* `encTerm_length_le`, `size_le_encTerm_length`: `t.size ≤ (encTerm t).length ≤ 2 * t.size`.
* `encAtom_length_le`, `size_le_encAtom_length`: `a.size ≤ (encAtom a).length ≤ 3 * a.size`.
* `encQuery_length_le`, `size_le_encQuery_length`:
  `Problem.size q ≤ (encQuery q).length ≤ 4 * Problem.size q`.

The required statements follow with exponent `d = 1`:

* `Spec.enc_length_le`, with `c = 4`: `(enc i).length ≤ 4 * (Problem.size i + 1)`.
* `Spec.size_le_enc`, with `c = 1`: `Problem.size i ≤ (enc i).length + 1`.

So the length of the encoding and `Problem.size` are within constant factors of each other.
Polynomial time measured in either one is the same.

## Checks

* `scripts/check.sh` prints `CHECK PASSED`. It builds the project and checks the types of the
  required declarations. It compiles definitions that call `Spec.enc` and `Spec.dec`, so both
  are computable. It finds only the standard axioms `propext`, `Classical.choice` and
  `Quot.sound`, including for `Spec.dec_enc`. The encoding lint still flags the encoder, as
  before. So the check also runs the decoder check and the running-time lint on the decoder,
  and both pass.
* `MainStatement` is stated only. It is not proved and not assumed anywhere.
