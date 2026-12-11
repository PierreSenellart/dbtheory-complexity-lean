# Notes on `Spec.lean`

`Spec.lean` fixes a bit-string encoding `Spec.enc` of `Problem.Instance` and states Theorem 3.21
of the conference version (Corollary 4.12 of the full version) as

```lean
def MainStatement : Prop := Cslib.Complexity.PSPACEComplete Spec.enc {i | Problem.IsYes i}
```

`Cslib.Complexity.PSPACEComplete` is from cslib-frontier
(`CslibFrontier/Computability/Complexity/Classes/Space.lean`). It means two things:
- the problem is in `PSPACE`: one deterministic multi-tape Turing machine with a binary
  alphabet decides it on `enc i`, using space polynomial in `(enc i).length`;
- every `PSPACE` problem, under any encoding, reduces to it by a polynomial-time many-one
  reduction.

The statement is neither proved nor assumed.

## The encoding

The code is prefix free and built from two primitives.

- **Natural numbers** (`Spec.encNat`). Take the binary digits of `n`, least significant digit
  first (`Nat.digits 2 n`, which is empty for `n = 0`). Write each digit `b` as the two bits
  `[true, b]`, then end with the single bit `false`. So `0 ↦ 0`, `1 ↦ 11 0`, `6 ↦ 10 11 11 0`.
  The length is `2·(number of binary digits) + 1`.
- **Lists** (`Spec.encList f`). Write each element `a` as the bit `true` followed by `f a`,
  then end the list with the bit `false`. Natural numbers are this list code applied to their
  digit list, with each digit coded as a single bit.

The syntax is encoded field by field, in the order of the declarations of `Problem.lean`. Where
an inductive type has two constructors, a leading tag bit tells them apart:

| Value | Code |
|---|---|
| `Term.var x` / `Term.lit a` | `false ++ encNat x` / `true ++ encNat a` |
| `Atom.eq x α` | `false ++ encNat x ++ encList encTerm α` |
| `Atom.rel S ys` | `true ++ encNat S ++ encList encNat ys` |
| `Rule` | `encNat head ++ encList encNat headArgs ++ encList encAtom body` |
| `Program` | `encNat univ ++ encList encNat arities ++ encNat ans ++ encList encRule rules` |
| `Instance` | `encNat sigma ++ encProgram program ++ encList encNat word` |

`Spec.enc` is `encInstance`, packaged as an embedding. It is an ordinary computable definition
and can be evaluated with `#eval`.

### Injectivity

`Spec.PrefixFree f` says that `f a ++ r = f b ++ s` implies `a = b` and `r = s`. This property
is proved in turn for:
- single bits;
- the list code (by induction, given an element code with the property);
- natural numbers, using injectivity of the digit map, proved through `Nat.ofDigits_digits`;
- terms, atoms, rules, programs and instances.

For the last group the proof peels off one field at a time. Injectivity of `enc` is the case
`r = s = []`.

### Length bounds

Both bounds are linear, and both are proved in full:
- `encInstance_length_le`: `(enc i).length ≤ 4 · size i`. This gives `enc_length_le` with
  `c = 4`, `d = 1`.
- `le_encInstance_length`: `size i ≤ (enc i).length`. This gives `size_le_enc` with `c = 1`,
  `d = 1`.

The bounds hold because `Problem.size` counts each number as `1 + bitLen n`, which is within a
constant factor of the `2·bitLen n + 1` bits of its code. A number's code has at least
`bitLen n` bits, because the number of binary digits is `bitLen n` for `n > 0` and is `0` for
`n = 0`, while `bitLen 0 = 1`. The overhead of each structure (tag bits, list flags and
terminators) is paid for by the `1 +` terms of the corresponding `size` functions.

## Choices made

1. **Binary numbers.** Every natural number in an instance is written in binary: the alphabet
   size `sigma`, the letters, variables, relation symbols and arities. This matches
   `Problem.size`, which counts each number by its binary length. The paper does not give any
   number in unary for this problem.
2. **Self-delimiting digit pairs** rather than a separate length prefix. Each digit takes two
   bits, so a number costs about twice its binary length. This keeps the code prefix free and
   the injectivity proof structural. The constant factor does not affect polynomial-time
   reductions or polynomial-space bounds.
3. **The digit order is least significant first**, as in Mathlib's `Nat.digits`. The digits
   carry no leading zeros, so each number has exactly one code.
4. **Lists use continuation flags** (`true` before each element, `false` at the end) rather
   than a length prefix. The list length is therefore implicit and costs one bit per element.
5. **Field order follows the declarations** of `Problem.Instance`, `Problem.Program` and
   `Problem.Rule`, except that each structure's fields are nested to the right
   (`a ++ (b ++ c)`), which gives the same bit string. Tag bits: `false` stands for the first
   constructor (`var`, `eq`), `true` for the second (`lit`, `rel`).
6. **Every bit string decodes to at most one instance, but not every bit string is a code.**
   The set of yes-instances is a set of instances, so `PSPACEComplete` only looks at strings in
   the image of `enc`.
7. **Promise conditions stay in the problem.** The encoding adds no conditions. An instance
   whose program is not a well-formed Boolean DOLLA program is a valid instance, and a
   no-instance, exactly as `Problem.IsYes` specifies (see `Problem.NOTES.md`, item 1).
8. **Hardness and completeness use the library's notion.** Hardness is
   `Cslib.Complexity.PSPACEHard`: polynomial-time many-one reductions from every `PSPACE`
   problem under any encoding. This is the standard notion the paper uses.

## What changed from the previous statement

The previous statement (in `previous/`) was rejected because the linter of
`scripts/EncodingLint.lean` flags its encoding: it is hand-written with `++` and uses
`Nat.digits`, and the statement had no decoder. **The encoding is unchanged**: `encNat`,
`encList`, `encTerm`, `encAtom`, `encRule`, `encProgram`, `encInstance`, `Spec.enc`, the
length bounds and their proofs are word for word those of the previous statement. On its own,
the encoder passes the running-time lint (`scripts/EncodingTimeLint.lean`): `encList` is an
accepted structural recursion, and `Nat.digits` in base `2` is a known function. The change is
to take the second route of the check. `Spec.lean` now also imports `Coding` and adds:

- a computable decoder `Spec.dec : List Bool → Option Problem.Instance`;
- the theorem `Spec.dec_enc : ∀ i, Spec.dec (Spec.enc i) = some i`, proved in full.

### The decoder

The decoder is built from *readers* of type `List Bool → Coding.Budget (α × List Bool)`. A
reader reads the code of a value at the start of a bit string, and returns the value and the
rest of the string. There is one reader per code:

| Reader | Reads | How |
|---|---|---|
| `decNat` | `encNat` | `Budget.fix natStep`. `[true, b]` followed by a number `n` gives `2·n + b`; `false` gives `0`; anything else fails. |
| `decList elem` | `encList e`, given that `elem` reads `e` | `Budget.fix (listStep elem)`. `true` is followed by an element and the rest of the list; `false` gives `[]`. |
| `decTerm`, `decAtom` | `encTerm`, `encAtom` | Case analysis on the tag bit, then the readers of the fields. |
| `decRule`, `decProgram`, `decInstance` | `encRule`, `encProgram`, `encInstance` | The readers of the fields, in order. |

`Spec.dec w` runs `decInstance w` with the budget `w.length`. It returns the instance only if
the run succeeds and leaves nothing unread. Otherwise it returns `none`.

Only the two recursive readers, `decNat` and `decList`, are written with `Coding.Budget.fix`.
Each call of either reader consumes at least one bit that no other call consumes. So a budget
of `w.length` is always enough for a bit string `w` that is a code. The running-time lint
reports both as recursions on a budget (`BUDGET`). It raises no flag on either side, so no
`Spec.Bound` theorem is needed.

### Correctness proof

`Spec.Reads p e` says three things about a reader `p` and a code `e`. For every value `a`,
rest `r` and budget `n ≥ (e a).length`, running `p` on `e a ++ r` with budget `n`:
- returns `(a, r)`;
- leaves a budget `m` with `n - (e a).length ≤ m ≤ n`.

The proof establishes `Reads` for each reader in turn:
- `decNat` and `decList`: by induction on the digit list or the list. The induction is on
  `Budget.fixAux` with a depth at least the budget. For numbers, the value read back is
  identified with `Nat.ofDigits 2 (Nat.digits 2 n) = n`.
- The other readers: by chaining these facts.

`dec_enc` is the case `r = []`, `n = (enc i).length`.

### Choices made for the decoder

9. **The decoder rejects every bit string that is not exactly a code.** This covers a run
   that fails and leftover bits. It also covers running out of budget, which cannot happen on
   a code. The decoder does not check that digit lists have no trailing zero digit. Such
   non-canonical strings are not codes, but they decode to some instance. Only
   `dec (enc i) = some i` is required, and that holds.
10. **Readers on a budget.** A reader returns the unread rest of the string, so the
    recursion of `decList` is on a value that `elem` computes. That recursion is not
    structural, so it is written with `Coding.Budget.fix` as the check asks. `decNat` is also
    written with `Budget.fix`, for uniformity. Its recursion is on a suffix of its input.
