# Notes on `Spec.lean`

`Spec.lean` states the lower bound of Theorem 7.2 of Figueira, Morvan, Romero, *Minimizing
Conjunctive Regular Path Queries*: "Both problems are ExpSpace-hard". It covers the
variable-minimization problem for CRPQs and the one for UCRPQs.

```lean
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.PolyTimeHard @Cslib.Complexity.EXPSPACE Spec.enc {i | Problem.IsYes q i}
```

For each class of queries `q` (`Problem.Param.crpq` or `Problem.Param.ucrpq`), every problem in
`EXPSPACE` (`⋃ k, DSPACE (2 ^ n ^ k)` in cslib-frontier), with any encoding of its instances,
reduces to the yes-instances of `q`. The reduction is a polynomial-time many-one reduction, and
the instances of `q` are encoded by `Spec.enc`. The upper bounds of Theorem 7.2 (4ExpSpace and
2ExpSpace) are not part of this statement.

## The encoding `Spec.enc`

The encoding uses only the library's primitive encodings from
`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings`:

* `encNat`: a natural number as its binary digits, least significant first. It has
  `Nat.size n` bits, so `0` is the empty word.
* `encUnary`: `n` as `n` ones.
* `encPair e₁ e₂`: `frame (e₁ a) ++ e₂ b`. Here `frame w` doubles each bit behind a `true`
  marker and ends with `false`, so it has length `2|w| + 1` and is self-delimiting.
* `encList e`: the concatenation of the framed encodings of the elements.

Structures are encoded with the library's `enc_structure` command. A structure becomes the
right-nested `encPair` tuple of its fields in declaration order, so every field except the
last is framed. The command also generates the projection and constructor rules for
`fun_prop`/`polytime`. Each layer is as follows.

| Lean | Encoding |
|---|---|
| `Spec.encTransition` (a transition `(p, a, q) : ℕ × ℕ × ℕ`) | `encPair encNat (encPair encNat encNat)`: all three numbers in binary |
| `Spec.encNFA` (`Problem.NFAData`) | fields `transitions : encList encTransition`, `initial : encList encNat`, `final : encList encNat` |
| `Spec.encAtom` (`Problem.Atom`) | fields `src : encNat`, `lang : encNFA`, `tgt : encNat` |
| `Spec.encCRPQ` (`Problem.CRPQ`) | fields `output : encList encNat`, `atoms : encList encAtom` |
| `Spec.encUCRPQ` (`Problem.UCRPQ`) | fields `arity : encNat`, `disjuncts : encList encCRPQ` |
| `Spec.encInstance` (`Problem.Instance`) | fields `alphabetSize : encUnary`, `query : encUCRPQ`, `bound : encNat` |
| `Spec.enc` | `Spec.encInstance` |

Injectivity comes from the library's combinators, so `Spec.enc` is an embedding by
construction. All its parts are computable definitions.

## Choices

1. **Field-by-field encoding with no extra information.** Every field of every structure in
   `Problem.lean` is encoded exactly once, in declaration order. Nothing is added: there is no
   tag for the class of queries (that is the fixed part `q`, not part of the instance), no
   explicit state set for the NFAs, and no separate variable set. The lists are kept as
   lists, so their order and repetitions are encoded, matching the instance type, which
   distinguishes them.
2. **Numbers in binary**, except the alphabet size. Variables, NFA states, letters, the
   arity and the bound `k` use `encNat`. This matches `Problem.size`, which counts each of
   them by `bitLen`, and footnote 1 of the paper, which allows `k` in binary.
3. **Alphabet size in unary.** `Problem.size` counts the alphabet for its number of letters
   `alphabetSize`, because the alphabet is a listed finite set (Problem.NOTES.md, item 10).
   A binary encoding of `alphabetSize` would make the encoding exponentially shorter than
   `Problem.size` on instances with a large alphabet, and `size_le_enc` would fail. The unary
   encoding makes the encoding linear in `Problem.size` in both directions.
4. **Library framing (`frame`, factor 2 + 1) at each nesting level.** The nesting depth of
   the instance type is constant, so this costs only a constant factor.

## Proved size bounds

The following per-type bounds are proved in `Spec.lean`, where `L` is the length of the
encoding and `s` the corresponding size from `Problem.lean`:

| Type | Upper bound | Lower bound |
|---|---|---|
| `ℕ` (binary) | `L + 1 = bitLen n` | same |
| transition | `L + 1 ≤ 2 s` | `s ≤ L + 1` |
| `NFAData` | `L + 1 ≤ 8 s` | `s ≤ L + 1` |
| `Atom` | `L + 1 ≤ 16 s` | `s ≤ L + 1` |
| `CRPQ` | `L + 1 ≤ 32 s` | `s ≤ L + 1` |
| `UCRPQ` | `L + 1 ≤ 64 s` | `s ≤ L + 1` |
| `Instance` | `L ≤ 128 s` | `s ≤ L + 1` |

Here the size `s` of a transition `(p, a, q)` is `bitLen p + bitLen a + bitLen q`, the
summand used in `Problem.NFAData.size`. The two list lemmas `encList_length_add_one_le` and
`sum_le_encList_length` carry the per-element bounds through `encList`.

So `Spec.enc_length_le` holds with `c = 128, d = 1`, and `Spec.size_le_enc` holds with
`c = 1, d = 1`. The encoding is linear in `Problem.size` in both directions.

## Statement form

`MainStatement` is the required definition, written verbatim at top level. It is neither
proved nor assumed anywhere.
