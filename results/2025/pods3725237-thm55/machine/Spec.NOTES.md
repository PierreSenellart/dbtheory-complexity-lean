# Notes on `Spec.lean`

`Spec.lean` states Theorem 5.5 of Figueira, Morvan, Romero, *Minimizing Conjunctive Regular
Path Queries*: "The minimization problem for UCRPQ(SRE) is Π^p_2-complete". By footnote 12, this
is the minimization problem for UCRPQs, restricted to inputs that are UCRPQ(SRE). The problem is
the one in `Problem.lean`. The statement is

```lean
def MainStatement : Prop := Cslib.Complexity.PiPComplete 2 Spec.enc {i | Problem.IsYes i}
```

`Cslib.Complexity.PiPComplete k encB B` (from
`CslibFrontier.Computability.Complexity.Classes.PH.Reduction`) means that `B`, with instances
encoded by `encB`, is in `Πₖ`, and that every problem in `Πₖ`, under any encoding, reduces to
`B` by polynomial-time many-one reductions. This is the paper's notion of Π^p_2-completeness.
Membership and hardness both use `Spec.enc` as the encoding.

## The encoding `Spec.enc`

`Spec.enc : Problem.Instance ↪ List Bool` is `Spec.encInstance` packaged with a proof of
injectivity. It is built from the prefix-free codes below. "Prefix-free" here means that
`e a ++ r = e b ++ s` implies `a = b` and `r = s` (`Spec.PrefixFree`). Then concatenating codes
gives a code that can be decoded uniquely.

| Data | Code |
|---|---|
| natural number `n` (`encNat`) | binary, least significant bit first (`Nat.bits n`); each bit `b` is written as the pair `true, b`, and the number ends with `false` (`encDigits`). So `0 ↦ [false]` and `6 ↦ [true,false, true,true, true,true, false]`. |
| list `[x₁,…,xₘ]` (`encList e`) | `true, e x₁, true, e x₂, …, true, e xₘ, false` |
| SRE factor `a⁺` (`encFactor`) | `false` followed by `encNat a` |
| SRE factor `a₁ + ⋯ + aₘ` (`encFactor`) | `true` followed by `encList encNat [a₁,…,aₘ]` |
| SRE (`encSRE`) | `encList encFactor` of its list of factors |
| atom `(x, s, y)` (`encAtom`) | `encNat x ++ encSRE s ++ encNat y` |
| CRPQ (`encCRPQ`) | `encList encNat outputs ++ encList encAtom atoms` |
| alphabet `A : Finset ℕ` (`encAlphabet`) | `encList encNat` of the elements of `A` in increasing order (`Finset.sort`) |
| instance (`encInstance`) | `encAlphabet alphabet ++ encNat arity ++ encList encCRPQ disjuncts ++ encNat k` |

### Choices

1. **Binary numbers.** Letters, variables, the arity and `k` are written in binary. `Problem.size`
   counts each of them as `bits n = ⌊log₂ n⌋ + 1`, so a unary code would not be polynomially
   bounded by the size. Footnote 1 of the paper says that unary or binary `k` makes no
   difference; binary matches `Problem.size`.
2. **Self-delimiting codes with marker bits.** Every bit of a number and every element of a list
   is preceded by a `true` marker, and a `false` ends the number or the list. This makes every
   code prefix-free with a constant-factor overhead and no separator symbols. Injectivity is
   then proved compositionally (`prefixFree_encNat`, `prefixFree_encList`,
   `prefixFree_append`, …).
3. **Constructor tags.** One bit distinguishes the two kinds of SRE factor.
4. **The alphabet is a sorted list.** A `Finset` has no canonical order as data, so it is
   encoded through `Finset.sort (· ≤ ·)`. Sorting is computable, and `Finset.sort_toFinset`
   gives injectivity.
5. **Instances are encoded as given.** The encoding keeps the raw data, including inputs that
   are not well formed: disjuncts of the wrong arity, letters outside `A`, empty SREs, empty
   sums, or repeated atoms, disjuncts or letters in a sum. By `Problem.IsYes`, an ill-formed
   input is a no-instance. Whether an input is well formed is a property of the instance, not
   of its code.
6. **Every bit string need not be a code.** `enc` is only required to be an injective map into
   `List Bool`, as `PiPComplete` requires. Strings outside its range are not instances.
7. **Computability.** `encNat n` is `encDigits (Nat.bits n)`, where `encDigits` is a structural
   recursion on the list of binary digits. `encList` is a structural recursion on the list. The
   other codes use `List`/`Finset` operations. All of them are computable, and
   `#eval Spec.enc …` runs.

## What changed from the previous statement

The previous statement was rejected by the lint of the encoding (`scripts/EncodingLint.lean`).
Its encoding concatenates codes (`++` in `encAtom`, `encCRPQ`, `encInstance`, `encList`), and
`encNat` was defined by well-founded recursion. The statement had no decoder. The fault was
fixed without changing the encoding. **`Spec.enc` maps every instance to the same bit string as
before.** The changes are:

1. **`encNat` is restated, not changed.** It used to be a well-founded recursion on `n`. It is
   now `encDigits (Nat.bits n)`, where `encDigits` writes each digit `b` as `true, b` and ends
   with `false`, by structural recursion on the digit list. The lint of running time accepts
   this recursion; it does not accept the well-founded one. The two definitions give the same
   function. The equations of the old definition are proved as `encNat_zero`
   (`encNat 0 = [false]`) and `encNat_pos` (`encNat n = true :: (n % 2 == 1) :: encNat (n / 2)`
   for `n ≠ 0`), via `bits_of_ne_zero`. The proofs that use them are unchanged.
2. **A decoder was added.** `Spec.dec : List Bool → Option Problem.Instance` is computable, and
   `Spec.dec_enc : ∀ i, Spec.dec (Spec.enc i) = some i` is proved. The time lint
   (`scripts/EncodingTimeLint.lean`) checks both the encoder and the decoder. It flags neither:
   it accepts `encDigits`, `encList` and `decNat` as structural recursions, and `decList` as a
   recursion on a budget.
3. `Spec.lean` now imports `Coding` (for `Coding.Budget`).

Nothing else changed. The statement `MainStatement`, the encoding, the size bounds and their
proofs are as before.

## The decoder `Spec.dec`

Each code has a decoder `List Bool → Option (α × List Bool)`. It reads a code at the start of
the word and returns the decoded value together with the rest of the word. It returns `none`
when the word does not start with a code. `Reads p e` means `p (e x ++ r) = some (x, r)` for
all `x` and `r`. Each decoder is proved to read its code:

| Decoder | Reads | How |
|---|---|---|
| `decNat` | `encNat` | structural recursion on the word: `false` is `0`; `true, b` followed by the code of `m` is `2m + b`. |
| `decList p` | `encList e`, when `p` reads `e` | `Coding.Budget.fix (listStep p)` started with `Coding.Budget.run _ (w.length + 1)`. `listStep` returns `[]` on `false`. On `true`, it reads an element with `p` and the rest of the list with a recursive call. |
| `decFactor` | `encFactor` | tag `false`: `decNat`, giving `a⁺`; tag `true`: `decList decNat`, giving `a₁ + ⋯ + aₘ`. |
| `decSRE` | `encSRE` | `decList decFactor`. |
| `decAtom` | `encAtom` | `decNat`, `decSRE`, `decNat` in turn. |
| `decCRPQ` | `encCRPQ` | `decList decNat` (outputs), then `decList decAtom` (atoms). |
| `decAlphabet` | `encAlphabet` | `decList decNat`, then `List.toFinset`. On a code, the list is `A.sort (· ≤ ·)`, and `Finset.sort_toFinset` gives back `A`. |
| `decInstance` | `encInstance` | alphabet, arity, `decList decCRPQ`, `k`, in turn. |

`dec w` is `some i` when `decInstance w = some (i, [])`, that is, when the whole word is the code
of `i`. Otherwise it is `none`. A word that is a code followed by extra bits is rejected.

### Choices in the decoder

1. **Budget of the list decoder.** `decList p w` makes one recursive call per element and one for
   the end of the list. Every element code and the end marker take at least one bit, so a list
   code at the start of `w` has fewer than `w.length + 1` entries. The budget is therefore
   `w.length + 1`, a count for the linter (the length of the input word). `fixAux_listStep`
   proves that this budget suffices: from a budget `m ≥ l.length + 1` (and depth bound
   `k ≥ l.length + 1`), the computation on `encList e l ++ r` returns `(l, r)` with
   `m - (l.length + 1)` left over.
2. **The element decoder is a parameter.** `decList` takes the element decoder `p` as an
   argument. Nested lists (letters of a sum, factors of an SRE, atoms, outputs, disjuncts) each
   start their own budget, of the length of the rest of the word at that point. This happens
   inside `p`, not on a recursive call.
3. **Results are passed on, not copied.** In `listStep` and in the other decoders, every
   decoded value and every rest of the word is used once. The time lint asks for this.
4. **Ill-formed words.** Words that are not codes decode to `none`. The decoder does not check
   well-formedness of the instance (arity, letters in `A`, non-empty SREs). Like the encoder, it
   only handles the raw data, and `Problem.IsYes` decides the rest.

## Size bounds

The encoded length is within constant factors of `Problem.size`. Both bounds are linear
(`d = 1`):

* `Spec.enc_length_le`: `(enc i).length ≤ 6 * (Problem.size i + 1)`;
* `Spec.size_le_enc`: `Problem.size i ≤ 1 * ((enc i).length + 1)`.

These come from per-component bounds:

* `bits n ≤ |encNat n| ≤ 3 · bits n`;
* `size f ≤ |encFactor f| ≤ 3 · size f`;
* `size s ≤ |encSRE s| ≤ 4 · size s`;
* `atomSize t ≤ |encAtom t| ≤ 4 · atomSize t`, where `atomSize (x, s, y) = bits x + size s + bits y`
  is the summand of `Problem.CRPQ.size`;
* `size γ ≤ |encCRPQ γ| ≤ 5 · size γ`;
* `size i ≤ |encInstance i| ≤ 6 · (size i + 1)`.

For list codes, `encList_length` gives `|encList e l| = Σ |e x| + |l| + 1`. Each component
size is at least 1, so the `|l|` markers are absorbed by the sum of sizes.
`Problem.size` sums `bits` over the alphabet `Finset`. `sum_alphabet` rewrites this sum over
the sorted list, and `Finset.length_sort` gives its length.

## Axioms and checks

`MainStatement` is a definition only. It is neither proved nor assumed. `enc_length_le`,
`size_le_enc`, `dec_enc` and the injectivity of `enc` are fully proved. They use only
`propext`, `Classical.choice` and `Quot.sound`. `scripts/check.sh` prints `CHECK PASSED`. The
time lint reports `RECOK` for `encDigits`, `encList` and `decNat`, `BUDGET` for `decList`, and
no flag.
