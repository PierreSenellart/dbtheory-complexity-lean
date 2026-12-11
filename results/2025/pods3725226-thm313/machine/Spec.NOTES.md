# Notes on `Spec.lean`: statement of Theorem 3.13 (NP-hardness of D-3GMOP)

## The statement

```lean
def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}
```

`Cslib.Complexity.NPHard encB B` (in `CslibFrontier.Computability.Complexity.Reduction`) means:
every problem in `NP`, with any encoding of its instances, reduces to `B` by a many-one
reduction that a multitape Turing machine computes in polynomial time with respect to the
encodings. The target encoding is `Spec.enc`. The problem is the set of yes-instances of
D-3GMOP from `Problem.lean`. Invalid data, for example data that is not a bipartite graph of
maximum degree 3 with weights in `(0, 1]`, is a no-instance (see `Problem.NOTES.md`).

## The encoding `Spec.enc`

`Spec.enc` is `Spec.encInstance`. That encoding is declared with the library's
`enc_structure` command, so an instance is encoded as the tuple of its fields in declaration
order:

| Field | Meaning | Encoding |
|---|---|---|
| `n₁` | number of nodes in `V₁(G)` | unary, `encUnary` (`n₁` copies of `true`) |
| `n₂` | number of nodes in `V₂(G)` | unary, `encUnary` |
| `edges` | edge entries `(i, j, a)` | `encList encEdge`: the framed entries, concatenated |
| `den` | common denominator of the weights | binary, `encNat` (little-endian `Nat.bits`) |
| `qNum` | numerator of `q` | binary, `encNat` |
| `qDen` | denominator of `q` | binary, `encNat` |

`encEdge = encPair encNat (encPair encNat encNat)` encodes an entry `(i, j, a)` as the binary
numbers `i`, `j` and `a`.

Tuples use the library's `encPair`, which writes the first component framed and then the
second component. `frame w` replaces each bit `b` of `w` with `true, b` and adds a final
`false`, so a framed word of length `ℓ` takes `2ℓ + 1` bits. So the word of an instance is

```
frame(1^n₁) ++ frame(1^n₂) ++ frame(edges word) ++ frame(bits den) ++ frame(bits qNum) ++ bits qDen
```

The edges word is the concatenation, over the entries in list order, of
`frame(frame(bits i) ++ frame(bits j) ++ bits a)`.

`Spec.length_enc` and `Spec.length_encList_encEdge` give the exact length.

## Choices and why

1. **Library encodings.** The encoding is built only from the library's standard component
   encodings (`encUnary`, `encNat`, `encList`, `encPair`) through `enc_structure`. These come
   with polynomial-time certificates for the field projections and the constructor, so
   `Spec.enc` is the encoding the library's `fun_prop`/`polytime` workflow expects. It is
   computable: it is a composition of list operations.
2. **Node counts in unary.** `Problem.size` counts one unit per node (`n₁ + n₂`), as for listing
   the vertex set (see `Problem.NOTES.md`, item 6). If `n₁` and `n₂` were in binary, an instance
   with no edges and a huge `n₁` would have a word that is exponentially shorter than its size,
   and `size_le_enc` would fail. With unary node counts, the word length and `Problem.size`
   are linearly related.
3. **All other numbers in binary.** As in Section 3.3 of the paper, the edge endpoints, the
   weight numerators, the common denominator and both parts of `q` are in binary. This matches
   the binary lengths that `Problem.size` uses. `encNat 0` is the empty word, while
   `bitLength 0 = 1`. This differs by at most one bit per number, and the framing bits absorb
   that difference.
4. **Edges as given.** The edge list is encoded literally, in its order and with any
   duplicates or out-of-range entries. The encoding is injective on all of
   `Problem.Instance`, including invalid data, which `Problem.IsYes` rejects.
5. **No separate representation of `G` or `w`.** The encoding follows the fields of
   `Problem.Instance`, which already follow the paper's representation: one common denominator
   for all weights, and `q` as a pair (numerator, denominator).

## Size bounds

* `Spec.enc_length_le`: `(enc I).length ≤ 24 * (Problem.size I + 1)`. Each edge entry takes at
  most `9 * (bitLength i + bitLength j + bitLength a)` bits, each unary count takes
  `2 n + 1` bits, and each other number takes at most `2 * bitLength + 1` bits.
* `Spec.size_le_enc`: `Problem.size I ≤ (enc I).length + 1`. Each `bitLength n` is at most
  `Nat.size n + 1`. Every number except the last (`qDen`) is framed, and its frame provides
  that extra bit. The final `+ 1` covers `qDen`.

Both bounds are linear (`d = 1`). They use only `propext` and `Quot.sound`.
