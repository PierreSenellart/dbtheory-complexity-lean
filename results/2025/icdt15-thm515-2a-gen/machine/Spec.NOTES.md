# Notes on `Spec.lean`

## The statement

```lean
def MainStatement : Prop :=
  Cslib.Complexity.PolyTimeComplete (fun enc => {A | Aᶜ ∈ Cslib.Complexity.NEXP enc})
    Spec.enc {i | Problem.IsYes i}
```

The class is coNEXP: for every instance type and encoding, the problems whose
complement lies in `Cslib.Complexity.NEXP` (nondeterministic time `2 ^ n ^ k`).
`PolyTimeComplete` asks for two things:

- the set of yes-instances of ⪯^edit-dist-generalization-existence, encoded by
  `Spec.enc`, is in that class;
- every problem in the class (any instance type in `Type`, any encoding) reduces to it
  by a polynomial-time many-one reduction.

This is the paper's claim "⪯^edit-dist-generalization-existence is coNExpTime-complete"
(Theorem 5.15, item 2, first sentence, transferred to generalizations by the closing
sentence of the theorem). The definition is the one fixed by the task. It is neither
proved nor assumed.

## The encoding `Spec.enc`

The encoding only combines the library's standard self-delimiting encodings, from
`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings`:

| Component | Encoding |
|---|---|
| natural number (relation symbol, variable, value) | `encNat`: binary digits, least significant first (`Nat.bits`; `0` is the empty word) |
| list | `encList e`: the concatenation of `frame (e x)` over the elements `x` |
| pair `(a, b)` | `encPair e₁ e₂`: `frame (e₁ a) ++ e₂ b` |

Here `frame w` doubles each bit of `w` as `[true, b]` and appends `false`, so
`|frame w| = 2|w| + 1`.

The structures of `Problem.lean` are encoded as nested pairs, with fields in their
declaration order:

| Type | Encoded as | Lean |
|---|---|---|
| `Atom` | `(rel, args)` : `ℕ × List ℕ` | `Spec.encAtom` |
| `CQ` | `(head, body)` : `List ℕ × List Atom` | `Spec.encCQ` |
| `DataExample` | `(facts, tuple)` : `List Atom × List ℕ` | `Spec.encExample` |
| `Instance` | `(query, (pos, neg))` : `CQ × (List DataExample × List DataExample)` | `Spec.enc` |

### Choices

- **Library encodings.** These encodings, rather than ad hoc ones, are used so that
  `MainStatement` is stated in the same form as the library's other completeness
  results. The library supplies the pair/list projection capabilities
  (`PairEncoding`, `ListEncoding`) for them.
- **Binary numbers.** Numbers are written in binary, matching `Problem.size`, which
  counts `bitLen n = ⌊log₂ n⌋ + 1` for each number. A unary encoding would not be
  polynomially related to `Problem.size`.
- **Lists are kept as lists.** Bodies, fact sets and example lists are encoded
  exactly as given, including order and duplicates. This makes the encoding injective
  on `Problem.Instance` itself. No canonical form is computed: two instances that
  differ only in order or duplicates are different instances, even though they denote
  the same annotated CQ.
- **No well-formedness filtering.** Every `Problem.Instance` has an encoding,
  including ill-formed ones. Ill-formed instances are no-instances of
  `Problem.IsYes`. Bit strings that encode no instance are outside the image of
  `Spec.enc`; the library's classes and reductions handle such strings according to
  their own definitions.
- **Injectivity.** Injectivity follows from the injectivity of `encPair`, and from
  structure eta (each structure is determined by its fields).
- **Computability.** `Spec.enc` is an ordinary computable definition. The check script
  compiles it, and `#eval` on sample instances produces bit strings.

## Size bounds

Both bounds are linear (`d = 1`) and are proved in full.

- `Spec.enc_length_le`, with `c = 100`:
  - `|encNat n| ≤ bitLen n`;
  - an atom's encoding has length at most `3 · Atom.size`;
  - a CQ's encoding has length at most `7 · CQ.size`;
  - a data example's encoding has length at most `15 · DataExample.size`;
  - so `|enc x| ≤ 100 · size x`.

  Each list level multiplies the constant by about two, because of framing. The
  nesting depth is fixed, so the bound stays linear.
- `Spec.size_le_enc`, with `c = 1`:
  - `bitLen n ≤ |encNat n| + 1`;
  - each frame contributes at least one bit, which pays for the `+1` terms of
    `Problem.size`;
  - so `size x ≤ |enc x| + 1`.

The proofs only use `propext`, `Classical.choice` and `Quot.sound`.
