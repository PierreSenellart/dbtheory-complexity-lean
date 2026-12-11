# Notes on `Spec.lean`

Paper: Figueira, Morvan, Romero, *Minimizing Conjunctive Regular Path Queries*.
Target: Theorem 6.2, first sentence: "The minimization problem for CRPQs is ExpSpace-hard".

## The statement

```lean
def MainStatement : Prop :=
  Cslib.Complexity.PolyTimeHard @Cslib.Complexity.EXPSPACE Spec.enc {i | Problem.IsYes i}
```

`PolyTimeHard C encB B` means that every problem in `C`, for every type of instances and every
encoding of them, many-one reduces to `B` via a function computable in polynomial time on a
multitape Turing machine, with respect to the input encoding and `encB`. The paper says (full
version, line 1139) that "All hardness results are under polynomial-time reductions", so
polynomial-time many-one reductions are the matching notion. `EXPSPACE enc` is
`⋃ k, DSPACE enc (2 ^ n ^ k)`. The problem is `{i | Problem.IsYes i}` from `Problem.lean`,
with instances encoded by `Spec.enc`.

## The encoding `Spec.enc`

`Spec.enc` is `Spec.encInstance`. It is built only from the library's standard encodings
(`Turing.MultiTapeTM.encUnary`, `encNat`, `encPair`, `encList`), and the records use the
library's `enc_structure` command. Each record is encoded as the right-nested framed tuple of
its fields, in declaration order: every field except the last is framed (`frame w` doubles
each bit and adds a terminator), and the last field is appended unframed. Injectivity comes
from these combinators, so the encoder is computable.

| Type | Encoding | Fields |
|---|---|---|
| `Problem.NFA` | `Spec.encNFA` | `numStates` in unary (`encUnary`), `initial` and `final` as `encList encNat`, `trans` as `encList (encPair encNat (encPair encNat encNat))` |
| `Problem.Atom` | `Spec.encAtom` | `src` in binary (`encNat`), `lang` via `encNFA`, `tgt` in binary |
| `Problem.CRPQ` | `Spec.encCRPQ` | `outputs` as `encList encNat`, `atoms` as `encList encAtom` |
| `Problem.Instance` | `Spec.encInstance` | `numLetters` in unary, `query` via `encCRPQ`, `k` in binary |

`encNat` is the little-endian binary representation (`Nat.bits`, so `0` is the empty word).
`encUnary n` is `n` copies of `true`. `encList` concatenates the framed encodings of the
elements.

### Choices

1. **Unary vs. binary numbers.** These follow `Problem.size`. It counts the alphabet as
   `numLetters` and an NFA's states as `numStates`, i.e. in unary: the alphabet is an
   explicitly given finite set, and an NFA lists its states. Both counts are therefore encoded
   in unary. A binary encoding would make `Problem.size` exponential in the encoded length,
   and `size_le_enc` would fail. Every other number is measured by its binary length
   (`binLen`) in `Problem.size`, so it is encoded in binary. This covers variables, states in
   the initial and final lists, the components of transitions, and the bound `k`. The paper
   notes (footnote 1, full version line 102) that unary or binary `k` makes no difference to
   the input size.
2. **Field order and framing.** The order is the declaration order of the structures in
   `Problem.lean`, which `enc_structure` fixes. The fields are self-delimiting through
   framing, so no separators or lengths are added.
3. **Data only, no well-formedness.** The encoding covers every value of `Problem.Instance`,
   including ill-formed ones: states `≥ numStates`, letters `≥ numLetters`. These are
   no-instances by `Problem.IsYes`, as `Problem.NOTES.md` (choice 3) describes.
4. **Library encodings, not a new one.** The library's manual recommends reusing `encNat`,
   `encUnary`, `encPair` and `encList`, and `enc_structure` for records. As a side effect, the
   generated `fun_prop` rules (scoped to the namespace `Spec`) let polynomial-time
   certificates build and take apart these records.

## Size bounds (proved in `Spec.lean`)

Write `|enc i|` for the encoded length. The bounds are linear (`d = 1`):

* `Spec.enc_length_le`: `|enc i| ≤ 90 * (Problem.size i + 1)`.
* `Spec.size_le_enc`: `Problem.size i ≤ |enc i| + 1`.

Both rely on `Nat.size n ≤ binLen n ≤ Nat.size n + 1`, where `Nat.size n` is the length of
`encNat n` and `binLen n = Nat.log 2 n + 1`. The proof goes up the records one level at a time:

* `encNFA_length_le`: `|encNFA M| ≤ 9 * M.size + 3`.
* `size_le_encNFA_length`: `M.size ≤ |encNFA M|`.
* `encAtom_length_le` and `size_le_encAtom_length`: the same comparison for an atom framed
  inside a list.
* `encCRPQ_length_le`: `|encCRPQ q| ≤ 44 * q.size`.
* `size_le_encCRPQ_length`: `q.size ≤ |encCRPQ q| + 1`.

The helper lemmas `sum_map_le` and `sum_map_le_mul` compare sums of mapped lists pointwise.

## Checks

`scripts/check.sh` prints `CHECK PASSED`. `MainStatement`, `Spec.enc_length_le` and
`Spec.size_le_enc` depend only on `propext`, `Classical.choice` and `Quot.sound`. There is no
`sorry`, and `MainStatement` is neither proved nor assumed.
