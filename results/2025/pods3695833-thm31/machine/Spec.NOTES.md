# Notes on `Spec.lean`

`Spec.lean` states Theorem 3.1 of the paper ("The DiversityComputation[δ_W] problem of the
Weitzman diversity function δ_W is NP-hard") for the decision problem of `Problem.lean`:

```lean
def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}
```

`Cslib.Complexity.NPHard encB B` (cslib-frontier,
`CslibFrontier/Computability/Complexity/Reduction.lean`) says that every problem in `NP`, under
any encoding of its instances, reduces to `B` by a function computable in polynomial time on a
multi-tape Turing machine, with respect to the given encodings. So the statement depends on the
encoding `Spec.enc` of the instances as bit strings, which is described below. `MainStatement` is
stated, not proved and not assumed.

## The encoding `Spec.enc`

`Spec.enc : Problem.Instance ↪ List Bool` is the encoding `Spec.encInstance`, declared with the
library command `enc_structure`. It is assembled only from the library's standard encodings
(namespace `Turing.MultiTapeTM`):

| Part of the instance | Encoding | Words |
| --- | --- | --- |
| a natural number `n` (numerators and denominators of distances, `thDen`) | `encNat` | `n.bits`: binary digits, least significant first; `0` is the empty word |
| the integer `thNum` | `encIntBin` | sign bit `decide (z < 0)` followed by `encNat z.natAbs`; `0` is `[false]` only |
| a table entry `(p, q)` | `encPair encNat encNat` | `frame (encNat p) ++ encNat q` |
| a row (list of entries) | `encList (encPair encNat encNat)` | concatenation of the framed codes of the entries |
| the table (list of rows) | `encList (encList …)` | concatenation of the framed codes of the rows |
| the instance | `enc_structure` on the fields `table`, `thNum`, `thDen` | `frame (table code) ++ frame (encIntBin thNum) ++ encNat thDen` |

Here `frame w` writes every bit `b` of `w` as the two bits `true, b`, then ends with `false`;
it has length `2·|w| + 1`, and a framed word can be read unambiguously from the front of a
longer word. This makes every step injective, so `enc` is an embedding. `enc_structure` also
declares `Spec.encInstanceFields` (the encoding of the field tuple
`(table, thNum, thDen)`), the unfolding lemma `Spec.encInstance_apply`, and the library's
standard `fun_prop` rules for this record encoding.

`enc` is a computable definition: it is a composition of `Nat.bits`, list operations and
framing, and `scripts/CheckSpec.lean` compiles it.

### Exact length

Write `|n|` for `Nat.size n`, the number of binary digits of `n`. For an instance with rows
`r_1, …, r_m`:

- an entry `(p, q)` is encoded in `2|p| + |q| + 1` bits;
- a row `r` is encoded in `R(r) = Σ_{(p,q) ∈ r} (4|p| + 2|q| + 3)` bits;
- the table is encoded in `T = Σ_k (2·R(r_k) + 1)` bits;
- the instance is encoded in `2T + 2·|thNum.natAbs| + |thDen| + 4` bits.

## Size bounds

Both required bounds hold with linear polynomials. Both are proved in full in `Spec.lean`, with
no `sorry` and only the standard axioms.

- `Spec.enc_length_le` with `c = 16`, `d = 1`: `(enc i).length ≤ 16 · (Problem.size i + 1)`.
  An entry costs `4|p| + 2|q| + 3` bits in its row code. That is at most four times its weight
  `|p| + |q| + 2` in `Problem.size`. Framing the rows and then the table doubles this twice,
  giving the factor 16. The framing bit of each row is counted by the term `n` of
  `Problem.size`.
- `Spec.size_le_enc` with `c = 1`, `d = 1`: `Problem.size i ≤ (enc i).length + 1`. In fact
  `Problem.size i ≤ (enc i).length`: every entry, row and threshold component costs at least as
  many bits as it adds to `Problem.size`.

The private helpers `entryWeight`, `rowWeight`, `size_eq`, `length_entry`, `row_bounds`,
`table_bounds` and `length_enc` exist only for these two proofs. `size_eq` restates
`Problem.size` through `rowWeight`. The others compute or bound the encoded lengths.

## Choices

1. **Standard library encodings.** The encoding uses only the library's own encodings of
   naturals, integers, pairs, lists and records (`encNat`, `encIntBin`, `encPair`, `encList`,
   `enc_structure`), with no new bit-level format. This is the representation the library uses
   for problems with numeric data, so `NPHard` is used here with the same conventions as for the
   library's other problems.
2. **Binary numbers.** All numbers are in binary, as `Problem.size` assumes (Problem.NOTES.md,
   choice 3). Distances and the threshold are not given in unary, so the encoded length tracks
   the bit size of the numbers, not their values.
3. **Raw fields, no normalization.** The encoding writes the fields of `Problem.Instance`
   exactly as they are:
   - a distance `(p, q)` is not reduced to lowest terms;
   - `q = 0` and `thDen = 0` are allowed;
   - rows of any length are allowed;
   - nothing is checked to be a metric.

   So every value of `Problem.Instance` has a code, and distinct values have distinct codes,
   including malformed ones. Well-formedness and the metric conditions belong to
   `Problem.IsYes` (Problem.NOTES.md, choice 4), not to the encoding. Words that are not codes
   of any instance play no role in `NPHard`, which only uses `enc` on instances.
4. **Sign-magnitude threshold numerator.** `thNum : ℤ` uses `encIntBin`, so a zero numerator has
   one code, and the length is `|thNum.natAbs| + 1`. This matches the term
   `Nat.size I.thNum.natAbs` of `Problem.size`.
5. **Field order.** The fields are encoded in their declaration order in `Problem.Instance`
   (`table`, `thNum`, `thDen`), as `enc_structure` requires. The last field, `thDen`, is not
   framed, because nothing follows it.
6. **No padding or explicit length header.** The number `n` of elements of `S` is not written
   separately: it is the number of rows, which can be read from the framed list. Each row adds
   one framing bit, which matches the term `n` of `Problem.size`.
7. **`Spec.enc` as an alias.** `Spec.enc` is a plain definition equal to `Spec.encInstance`.
   It carries the name required by the statement. The record encoding keeps the name that
   `enc_structure` gives to its generated declarations.
