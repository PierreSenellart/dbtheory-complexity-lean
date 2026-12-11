# Notes on `Spec.lean`

`Spec.lean` states Lemma 6, second sentence, of Artale, Gnatenko, Ryzhikov, Zakharyaschev
("If M halts, (π_M, G) is in AC⁰. Otherwise, it is NL-hard"). The statement covers the
non-halting case, for every value `q : Problem.Param`, i.e. every 2-counter machine with
non-negative counters along its computation that does not halt:

```lean
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.LogSpaceHard @Cslib.Complexity.NL Spec.enc {i | Problem.IsYes q i}
```

## The complexity notions

* **Class.** `Cslib.Complexity.NL` is nondeterministic logarithmic space: one nondeterministic
  multi-tape machine with a binary alphabet and finitely many states, every branch halting,
  using `c * (log₂ n + 1)` work-tape cells on an input of length `n`.
* **Hardness.** `Cslib.Complexity.LogSpaceHard` is hardness under logspace many-one
  reductions. Every problem in `NL`, for any type of instances and any bit-string encoding of
  them, reduces to `{i | Problem.IsYes q i}` (instances encoded by `Spec.enc`) through a map
  computable in logarithmic space. The paper does not name the kind of reduction behind
  "NL-hard". Logspace many-one reductions are the standard choice for NL-hardness. The
  definition is fixed by the task.
* **Data complexity.** The machine `M` (and so the program `π_M` and the goal `G`) is the
  fixed part `q`. Only the database, the object and the timestamp are input and encoded. This
  is the data-complexity reading of the paper.

## The encoding `Spec.enc`

`Spec.enc` is `instCode` together with a proof that it is injective. It is a
self-delimiting binary code, built from these pieces:

| Lean | Code |
|---|---|
| `natCode k` | `k` in binary, least significant bit first. Each bit `b` is written as the pair `true, b`, and the end is marked by `false`. So `0 ↦ [false]`, and `k > 0 ↦ true :: (k mod 2 = 1) :: natCode (k / 2)`. Length `2·Nat.size k + 1`. |
| `intCode z` | A sign bit (`true` iff `z < 0`), then `natCode |z|`. |
| `relCode` | Two bits per relation symbol: `T ↦ 00`, `U₁ ↦ 10`, `U₂ ↦ 11`. |
| `factCode` | `relCode R ++ natCode d₁ ++ natCode d₂` for `R(d₁, d₂)`. |
| `listCode c` | Each element's code preceded by `true`, and the list ended by `false`. |
| `sliceCode` | `listCode factCode`, for a slice (a list of atoms). |
| `instCode` | `intCode start ++ listCode sliceCode slices ++ natCode obj ++ intCode time`. |

Choices:

1. **Binary numbers.** Objects and timestamps are written in binary, matching the
   `natBits`/`intBits` terms of `Problem.size`. A unary code would break the polynomial upper
   bound `enc_length_le`, since an object can be exponentially larger than its binary length.
2. **Self-delimitation by markers.** Bits are doubled with a `true` marker and ended by
   `false`, and list elements are introduced by `true` and the list ended by `false`. This
   makes every code uniquely decodable from the left, with no length headers.
3. **Lists are encoded as given.** The order and any repetitions of atoms in a slice are
   kept. Different lists that denote the same set of atoms are different `Problem.Instance`
   values, so they get different codes. This matches `Problem.Instance`, whose slices are
   lists.
4. **Every instance is encoded,** including inputs that `Problem.IsYes` rejects (fewer than
   two slices, a queried object outside `Δ_D`, a timestamp outside `tem(D)`). The encoding
   does not filter instances.
5. **Signs.** The sign bit of `0` is `false`, so every integer has exactly one code.

## The decoder `Spec.dec`

The encoding is unchanged from the rejected statement. The lint of scripts/EncodingLint.lean
flags it: concatenation (`++`) in `factCode`, `listCode`, `instCode`, the test `decide` in
`intCode`, `Int.natAbs`, and well-founded recursion in `natCode`. Changing the encoding was not
needed to remove the fault. So the statement keeps the encoding and adds a decoder
`Spec.dec : List Bool → Option Problem.Instance` with
`Spec.dec_enc : ∀ i, Spec.dec (Spec.enc i) = some i`. Hardness is the side that the statement
needs (`scripts/lint-sides` is `dec`), so the decoder is the side that the time lint
(scripts/EncodingTimeLint.lean) reads. It flags nothing in the decoder. The one flag it reports
is the well-founded recursion of the encoder (`Spec.natCode`), and that side is not checked
for this statement.

The decoder is a left-to-right parser in the monad `Coding.Budget`. Each parser takes a word
and returns the decoded value together with the rest of the word:

| Lean | Reads |
|---|---|
| `decNatF`, `decNat` | `natCode`. `false` gives `0`. `true, b` followed by the code of `k` gives `2k + b`. Written as `Budget.fix decNatF`. |
| `decInt` | `intCode`. A sign bit `s`, then `decNat`, then `-k` if `s` and `k` otherwise. |
| `decRel` | `relCode` (an `Option`, lifted with `Budget.ofOption`). |
| `decFact` | `factCode`. Reads the relation, then two numbers. |
| `decListF`, `decList p` | `listCode c`, given a parser `p` of `c`. `false` ends the list, and `true` is followed by an element. Written as `Budget.fix (decListF p)`. |
| `decSlice` | `sliceCode` = `decList decFact`. |
| `decInst` | `instCode`. Reads `start`, the slices, `obj`, `time`. |
| `dec` | Runs `decInst w` with `Coding.Budget.run` and the budget `w.length`, and returns the instance only if the rest of the word is empty. Otherwise it returns `none`. |

Choices:

1. **Budget.** The only recursions, `decNat` and `decList`, use `Coding.Budget.fix`. Every
   call of either reads at least one bit of the word, so the total number of calls on a code
   is at most its length. The budget is therefore the length of the input word, which is a
   count for the linter. No `Spec.Bound` theorem is needed.
2. **Whole word.** `dec` rejects a word that has bits left after an instance. Words that are
   not codes give `none`, either because the parser fails or because the budget runs out.
3. **Step functions.** The steps `decNatF` and `decListF` are separate definitions. The proofs
   can then refer to `Budget.fixAux decNatF k` and `Budget.fixAux (decListF p) k`.

**Proof of `dec_enc`.** `Parses p c cost` says two things. First, `cost x ≤ (c x).length`.
Second, `(p (c x ++ r)).raw (n + cost x) = some ((x, r), n)` for every rest `r` and every
remaining budget `n`, so the budget spent is exactly `cost x`. This is proved for `decNat`
(cost `Nat.size k + 1`, by strong induction on `k` through `Budget.fixAux`), for `decInt`, and
for `decFact` (`factCost`). It is preserved by `decList` (`listCost`, by induction on the list).
For `decList`, the recursion depth `l.length + 1` is below `listCost`, so the depth bound of
`fixAux` is never reached. The property gives `Parses decInst instCode instCost`. With `r = []`
and `n = (instCode i).length - instCost i`, the run with budget `(enc i).length` returns
`(i, [])`.

## Proved properties

* **Injectivity** (`instCode_injective`). Every component code satisfies `UniqPrefix`:
  `c a ++ r = c b ++ r' → a = b ∧ r = r'`. For `natCode` this is proved by strong induction,
  and it is preserved by concatenation and by `listCode`. Applying it with `r = r' = []`
  gives injectivity.
* **Length bounds.** Both bounds are linear:
  * `(enc i).length ≤ 5 * Problem.size i + 1` (`enc_length_le_size`), so `enc_length_le`
    holds with `c = 5`, `d = 1`;
  * `Problem.size i ≤ (enc i).length` (`size_le_enc_length`), so `size_le_enc` holds with
    `c = 1`, `d = 1`.

  These follow from the per-component bounds `natBits k ≤ |natCode k| ≤ 3·natBits k`, the same
  for `intCode`/`intBits` and for `factCode`/`factSize`, and summing over the lists.
* **Computability.** `natCode` uses well-founded recursion on `k` (which compiles), and the
  other codes are structural. `Spec.enc` is a computable definition.
  `#eval Spec.enc ⟨-1, [[⟨.T, 2, 3⟩], []], 2, 0⟩` evaluates.

* **Decoding** (`dec_enc`): see above. `Spec.dec` is computable. `#eval` on a sample instance
  returns `some` of that instance. On the same code with one extra bit, or on `[true, false]`,
  it returns `none`.

## Changes from the rejected statement

* The encoding (`natCode`, `intCode`, `relCode`, `factCode`, `listCode`, `sliceCode`,
  `instCode`, `enc`) and the length bounds are unchanged.
* Added: `import Coding`, the decoder (`decNatF`, `decNat`, `decInt`, `decRel`, `decFact`,
  `decListF`, `decList`, `decSlice`, `decInst`, `dec`), and the proof of `dec_enc` with its
  auxiliary definitions `Parses`, `factCost`, `listCost`, `instCost`. The module docstring
  now mentions the decoder.

## Status

`scripts/check.sh` prints `CHECK PASSED`. `MainStatement` is stated, not proved and not
assumed. All other declarations, including `dec_enc`, are proved without `sorry`. They use
only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
