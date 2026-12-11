# Notes on `Spec.lean`

`Spec.lean` encodes the instances of the decision variant of `DiversityExplicit[δ]`
(`Problem.Instance`) as bit strings, proves that the encoding length and `Problem.size` are
polynomially related, and states Theorem 5.7 of the paper as

```lean
def MainStatement : Prop :=
  ∃ q, Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes q i}
```

`Cslib.Complexity.NPHard encB B` (cslib-frontier,
`CslibFrontier/Computability/Complexity/Reduction.lean`) says that every problem in `NP`, with
any encoding of its instances, reduces to `B` by a many-one reduction computable in
polynomial time by a multitape Turing machine, relative to the encodings. Here
`B = {i | Problem.IsYes q i}` and `encB = Spec.enc`. The existential over
`q : Problem.Param` is "for some δ": `Param` already restricts δ to diversity functions that
extend an ultrametric `u`, are monotone (Definition 5.6), and are efficiently computable
(`Problem.IsEfficientlyComputable`). `MainStatement` is stated but not proved or assumed.

## The encoding `Spec.enc`

An instance `i = (S, k, thNum, thDen)` is encoded by the library's `enc_structure` command:

```lean
enc_structure enc : Problem.Instance where
  S : encFinsetNat, k : encNat, thNum : encNat, thDen : encNat
```

That is, `enc i = encPair encFinsetNat (encPair encNat (encPair encNat encNat))
(i.S, i.k, i.thNum, i.thDen)`. The four fields appear in declaration order, and every field
but the last is framed. The library's `frame w` writes each bit `b` of `w` as `true, b` and
appends a final `false`, so `|frame w| = 2|w| + 1` and a framed word can be split off
unambiguously from what follows it.

* **Numbers `k`, `thNum`, `thDen`**: `encNat`, the library's binary encoding
  (`Nat.bits`, least significant digit first, no leading zeros; `0` is the empty word).
* **The set `S`**: `Spec.encFinsetNat S = encList encNat (S.sort (· ≤ ·))`. The elements are
  listed in increasing order, each written in binary with `encNat` and framed (`encList`
  concatenates the framed elements).

Exact length (theorem `Spec.length_enc`):

```
|enc i| = 2 · Σ_{e ∈ S} (2·size(e) + 1) + 1 + (2·size(k) + 1) + (2·size(thNum) + 1) + size(thDen)
```

where `size = Nat.size` is the number of binary digits.

### Choices and reasons

1. **Library encodings.** The encoding uses the library's encodings (`encNat`, `encList`,
   `encPair`, and `enc_structure`) rather than a new format. The library's manual recommends
   this, and `enc_structure` also generates the `fun_prop`/`polytime` rules for the field
   projections and the constructor (scoped to the namespace `Spec`). The encoding of each
   field is the library's standard one for its type.
2. **Binary numbers.** Every number is in binary, as `Problem.size` measures it (Problem.NOTES.md,
   item 9). In particular `k` is binary, not unary.
3. **Canonical order for `S`.** A `Finset` has no order of its own, so it has to be written
   down in a fixed order to get a function. The increasing order is the canonical one: it
   makes `encFinsetNat` injective (the sorted list determines the set,
   `Finset.sort_toFinset`) and computable (`Finset.sort` is computable). It is the order
   `Problem.setWord` also uses for the input of the machine that computes δ.
4. **The threshold.** The threshold is encoded as its two fields `thNum` and `thDen`, as they
   appear in `Problem.Instance`. It is not reduced to lowest terms and `thDen = 0` is not
   excluded, because the encoding must be injective on all of `Problem.Instance`. Those
   instances are no-instances by the definition of `Problem.IsYes`.
5. **No well-formedness conditions in the encoding.** Instances with `k ≤ 1` or `thDen = 0`
   are encoded like any other instance. Every value of `Problem.Instance` has an encoding,
   and `IsYes` decides membership. Bit strings that do not encode any instance are outside the
   image of `enc`. `NPHard` only concerns maps into `Problem.Instance`, so they play no role.
6. **Field order.** The fields are in the declaration order of `Problem.Instance`
   (`S, k, thNum, thDen`), which is what `enc_structure` requires.

## Size bounds

* `Spec.enc_length_le` with `c = 4`, `d = 1`: `|enc i| ≤ 4 · (size i + 1)`, because each term
  `2·size(e)+1` is at most `2·(size(e)+1)`, and so on for the other fields.
* `Spec.size_le_enc` with `c = 1`, `d = 1`: `size i ≤ |enc i| + 1`, because each
  `size(e) + 1` is at most `2·size(e) + 1`, and so on.

So the encoding length and `Problem.size` are linearly related. Polynomial time with respect
to `enc` is therefore the same as polynomial time in the paper's binary size of the instance.

## Other declarations

* `Spec.encFinsetNat`, `Spec.encFinsetNat_apply`, `Spec.length_encFinsetNat`: the set encoding
  and its length, `Σ_{e ∈ S} (2·size(e) + 1)`.
* `Spec.length_enc`: the exact length of `enc i`.
* The declarations that `enc_structure` generates (`Spec.enc_apply`, `Spec.encFields`, and the
  field and constructor rules).

All of these are proved without `sorry` and use only the axioms `propext`, `Classical.choice`
and `Quot.sound`. `Spec.enc` is computable: `scripts/CheckSpec.lean` compiles a definition that
uses it. Evaluating it on `S = {0, 2}, k = 3, thNum = 1, thDen = 2` gives a 23-bit word, which
matches the formula above.
