# Notes on Spec.lean

`Spec.lean` states Proposition 17 (first sentence) of the published paper as

    def MainStatement : Prop := Cslib.Complexity.NPComplete Spec.enc {i | Problem.IsYes i}

`Cslib.Complexity.NPComplete` is the library's NP-completeness under polynomial-time
many-one reductions (`Cslib.Complexity.PolyTimeComplete @NP`): the set of yes-instances is in
`NP` for the encoding `Spec.enc`, and every problem in `NP`, under any encoding, reduces to it
by a function computable in polynomial time on multi-tape Turing machines. The only choice left
to this file is the encoding `Spec.enc` of instances as bit strings. It is described below.

## The encoding `Spec.enc`

`Spec.enc : Problem.Instance ↪ List Bool` is declared with the library's `enc_structure`
command. It encodes an instance as the tuple of its six fields, in the declaration order of
`Problem.Instance`:

| Field | Encoding | Words |
|---|---|---|
| `numAttrs` (q) | `encNat` | binary digits of q, least significant first (`Nat.bits`) |
| `numPoints` (n) | `encNat` | binary digits of n |
| `dist` (distance matrix) | `encList (encList encRat)` | list of rows, each a list of rationals |
| `constraint` (Γ) | `encList (encList (encList encNat))` | per point, the list of its profiles, each a list of binary naturals |
| `cells` (D) | `encList (encPair encNat encNat)` | list of (attribute index, point) pairs |
| `threshold` (τ) | `encRat` | a rational |

The library's combinators work as follows:

* **Framing.** `frame w` writes each bit `b` of `w` as `true b` and ends with `false`, so its
  length is `2|w| + 1`. A framed word can be read off the front of a longer word.
* **Tuples.** The tuple is `encPair e₁ (encPair e₂ (… (encPair e₅ e₆)))`. `encPair e e' (a, b)`
  is `frame (e a) ++ e' b`, so the encoding is
  `frame(numAttrs) ++ frame(numPoints) ++ frame(dist) ++ frame(constraint) ++ frame(cells) ++
  encRat(threshold)`.
* **Lists.** `encList e [a₁, …, aₖ]` is `frame (e a₁) ++ … ++ frame (e aₖ)`. The empty list is
  the empty word. Nested lists are nested framings.
* **Naturals.** `encNat n` is `n.bits`, the binary digits of `n` with the least significant
  first. It has `Nat.size n` bits, and `0` is the empty word.
* **Rationals.** `encRat q` is `encPair encIntBin encNat (q.num, q.den)`: the framed numerator in
  sign-magnitude binary (a sign bit, then the binary magnitude), then the binary denominator.
  Mathlib's `ℚ` is always in lowest terms with a positive denominator, so each rational has
  exactly one code.

Example: the instance with `q = n = 0`, empty matrix, constraint and database, and `τ = 0` is
encoded as `[false, false, false, false, false, true, false, false, true]`. That is five framed
empty words, then `encRat 0 = frame [false] ++ [true]`.

## Choices

1. **Library encodings only.** Every component uses an encoding that the library already
   provides: `encNat`, `encRat`, `encList`, `encPair`, and `enc_structure` for the record. These
   are the encodings that come with the library's polynomial-time certificates (`fun_prop` rules
   for fields and constructors, list and pair capabilities). No custom bit layout is introduced.
2. **Binary numbers.** All naturals (q, n, profile entries, labels, values) and the numerator
   and denominator of rationals are written in binary. This matches `Problem.size`, which
   counts the binary length of every number (Problem.NOTES.md, choice 8). The paper gives no
   number in unary.
3. **Field order.** The fields are encoded in the declaration order of `Problem.Instance`, as
   `enc_structure` requires. The order affects only the layout, not the lengths.
4. **The whole type is encoded.** `Spec.enc` is total and injective on `Problem.Instance`,
   including ill-formed inputs: a matrix of the wrong shape, out-of-range labels or values, a
   matrix that is not a metric, `τ ≤ 0`, or a consistent database. The encoding does not
   validate anything. Such inputs are no-instances by the definition of `Problem.IsYes`
   (Problem.NOTES.md, choice 6), so they belong to the problem's domain.
5. **Computable, nothing else attached.** The encoder is a plain computable definition built
   from list operations. No attribute (`implemented_by`, `extern`) replaces its compiled code.
   `scripts/check.sh` compiles it, and checks that compiled code is not replaced in this way.
6. **Polynomial equivalence with `Problem.size`.** Both bounds are linear (`d = 1`):
   * `Spec.enc_length_le`: `(enc i).length ≤ 64 * (size i + 1)`;
   * `Spec.size_le_enc`: `size i ≤ 8 * ((enc i).length + 1)`.

   Each level of list nesting and each framing multiplies lengths by at most a constant. The
   pair nesting is to the right, so every field is framed exactly once. Both bounds are proved
   level by level from two general lemmas on `encList`: `length_encList_le` and
   `sum_le_length_encList`. They rest on the exact lengths of `encNat` (`Nat.size`), `encRat`
   (`2·size|num| + size den + 3`), and `frame` (`2|w| + 1`).

## Other declarations in Spec.lean

`Spec.length_encList`, `Spec.length_encList_le`, `Spec.sum_le_length_encList`,
`Spec.length_encNat`, `Spec.length_encNat_le_natSize`, `Spec.natSize_le_length_encNat`,
`Spec.length_encRat_le_ratSize`, `Spec.ratSize_le_length_encRat` and `Spec.length_enc` are the
length lemmas used for the two bounds. `enc_structure` also generates `Spec.encFields`,
`Spec.enc_apply`, and the field and constructor rules for `fun_prop`.
