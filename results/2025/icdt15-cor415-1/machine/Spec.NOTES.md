# Notes on `Spec.lean`

`Spec.lean` states Corollary 4.15, item 1 of ten Cate, Kolaitis, Lutz, *Query Repairs*
(ICDT 2025): "⪯^cod-specialization-existence is ExpTime-complete". It gives an encoding
`Spec.enc` of `Problem.Instance` as bit strings and proves that the encoding length and
`Problem.size` bound each other linearly. It then defines

```lean
def MainStatement : Prop :=
  Cslib.Complexity.PolyTimeComplete @Cslib.Complexity.EXP Spec.enc {i | Problem.IsYes i}
```

`MainStatement` is neither proved nor assumed.

## Library notions used

- `Cslib.Complexity.EXP enc`: the union over `k` of `DTIME enc (fun n => 2 ^ n ^ k)`
  (multi-tape Turing machines, `n` the length of the encoded input), i.e. ExpTime.
- `Cslib.Complexity.PolyTimeComplete C enc B`: `B ∈ C enc`, and every problem in `C`
  reduces to `B` by a polynomial-time many-one reduction. This is the paper's
  "ExpTime-complete". The paper does not name its reductions; polynomial-time many-one
  reductions are the standard choice for ExpTime.
- The problem is `{i | Problem.IsYes i}` from `Problem.lean`. Ill-formed inputs are
  no-instances there (see `Problem.NOTES.md`).

## The encoding

The encoding uses only the library's own encodings (`Turing.MultiTapeTM`):

- `encNat n` is the binary digits of `n`, least significant first (`Nat.bits n`, empty for
  `0`).
- `frame w` writes each bit `b` of `w` as `1 b` and ends with `0`. So `|frame w| = 2|w| + 1`
  and the word is self-delimiting.
- `encPair e₁ e₂ (a, b)` is `frame (e₁ a) ++ e₂ b`.
- `encList e [a₁, …, aₘ]` is `frame (e a₁) ++ … ++ frame (e aₘ)`.
- `encOfEquiv φ e` is `e ∘ φ`, for an equivalence `φ`.

Each structure of `Problem.lean` is identified with the tuple of its fields, in declaration
order, by an equivalence whose forward map only reads the fields:

| Object | Equivalence | Code |
|---|---|---|
| `Atom` (`encAtom`) | `atomEquiv : Atom ≃ ℕ × List ℕ`, `a ↦ (rel, args)` | `encPair encNat (encList encNat)` |
| `CQ` (`encCQ`) | `cqEquiv : CQ ≃ List ℕ × List Atom`, `q ↦ (head, body)` | `encPair (encList encNat) (encList encAtom)` |
| `DataExample` (`encDataExample`) | `dataExampleEquiv : DataExample ≃ List Atom × List ℕ`, `e ↦ (facts, tuple)` | `encPair (encList encAtom) (encList encNat)` |
| `Instance` (`enc`) | `instanceEquiv : Instance ≃ CQ × List DataExample × List DataExample`, `x ↦ (query, pos, neg)` | `encPair encCQ (encPair (encList encDataExample) (encList encDataExample))` |

Lists keep their order and their duplicates, so each Lean value has exactly one code.
`Problem.lean` models a database instance as a list, so two permuted fact lists are
different `Instance`s and get different codes. Injectivity comes from the library: the
embeddings are composed from its embeddings. `enc` is a computable definition. On the
empty instance it evaluates to `[true, false, false, false]`.

### Choices

- **Binary numbers.** Relation symbols, variables and values are written in binary, which
  matches `Problem.size` (`bitLen n = Nat.log 2 n + 1` per number). A unary code would be
  exponentially longer.
- **Nesting of the triple.** `Instance` has three fields. It is coded as the pair
  `(query, (pos, neg))`, the right-nested form of the library's `encPair`.
- **Field order.** The order of the fields in `Problem.lean` is used throughout.

## Size bounds

Both bounds are linear.

- `enc_length_le`, with `c = 93, d = 1`: `|enc x| ≤ 93 · size x`. The steps are
  `|encNat n| ≤ bitLen n` (via `Nat.size_eq_bits_len` and `Nat.lt_pow_succ_log_self`),
  `|encAtom α| ≤ 3·α.size`, `|encCQ q| ≤ 7·q.size`, `|encDataExample e| ≤ 15·e.size`,
  and `|enc x| ≤ 93·size x`. Each framing at most doubles a length and adds a delimiter,
  and each size in `Problem.size` is at least 1, so it absorbs the delimiters.
- `size_le_enc`, with `c = 1, d = 1`: `size x ≤ |enc x|`. We have
  `bitLen n ≤ |encNat n| + 1`. The `+1` that `Problem.size` adds for `0` (whose code is
  empty) and for each atom, query and example is matched by the delimiter bit of the frame
  that surrounds that component.

## Changes from the previous statement

The previous statement (`previous/Spec.lean`) was rejected by the encoding linter
(`scripts/EncodingLint.lean`). It used its own concatenations (`++`), `Nat.digits` and
`BEq.beq` in a hand-written code, and gave no decoder. Those faults are in the code itself,
so they could not be removed without changing it. The fix replaces the hand-written code
with the library's encodings:

- Numbers: the previous code `encBits ∘ Nat.digits 2` (each digit written `1 d`, then `0`)
  is replaced by `Turing.MultiTapeTM.encNat` (bare `Nat.bits`). Every number now sits
  inside a library `frame`, which adds the same kind of `1 b … 0` delimitation.
- Lists: the previous code (`1` before each element, `0` at the end) is replaced by
  `encList`, which frames each element.
- Structures: concatenating the field codes is replaced by `encOfEquiv` with the tuple of
  the fields, coded by `encPair`.

What stays the same: binary numbers, the order of the fields, lists kept with order and
duplicates, and linear bounds in both directions (the constants changed). `MainStatement`
is unchanged. The new encoding passes the encoding linter with no flag, so the statement
needs no decoder (`Spec.dec`). `scripts/check.sh` prints `CHECK PASSED`.

## Scope of the statement

The statement covers annotated CQs of every arity, as `Problem.lean` defines the problem,
in line with the published Corollary 4.15. The full version (Corollary 4.16 and its
footnote 2) restricts the result to Boolean queries. This difference comes from
`Problem.lean`, not from the encoding.
