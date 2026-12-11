# Notes on `Spec.lean`

`Spec.lean` states Corollary 5.4 of the paper ("Testing whether a UCRPQ is equivalent
to a UCRPQ of at most k atoms is ExpSpace-complete") as

    def MainStatement : Prop :=
      Cslib.Complexity.PolyTimeComplete @Cslib.Complexity.EXPSPACE Spec.enc {i | Problem.IsYes i}

that is: the set of yes-instances of `Problem` (with instances encoded by `Spec.enc`) lies
in `EXPSPACE` (the union over `k` of `DSPACE (2 ^ n ^ k)`, where `n` is the length of the
encoding). Also, every problem in `EXPSPACE`, under any encoding of its instances,
reduces to it by a polynomial-time many-one reduction. `MainStatement` is stated but
not proved and not assumed.

## The encoding `Spec.enc`

The encoding uses only the library's standard encoding combinators from
`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings`:

* `encNat n = n.bits`: binary, least significant bit first, with no delimiter
  (`0` is the empty word);
* `frame w`: every bit `b` of `w` becomes `true, b`, followed by a final `false`
  (length `2|w| + 1`); this makes a word self-delimiting;
* `encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b`;
* `encList e [x₁, …, xₘ] = frame (e x₁) ++ … ++ frame (e xₘ)`.

Each structure of `Problem` is first mapped injectively to the tuple of its fields, in
declaration order (`nfaTuple`, `atomTuple`, `crpqTuple`, `ucrpqTuple`, `instanceTuple`). That
tuple is then encoded with nested `encPair`s (right-nested: `(a, b, c) = (a, (b, c))`):

| Object | Tuple | Encoding |
|---|---|---|
| transition `(p, a, q)` | `ℕ × ℕ × ℕ` | `encTrans = encPair encNat (encPair encNat encNat)` |
| `NFA` | `(numStates, initial, final, trans)` | `encNat`, `encList encNat`, `encList encNat`, `encList encTrans` |
| `Atom` | `(src, lang, tgt)` | `encNat`, `encNFA`, `encNat` |
| `CRPQ` | `(outputs, atoms)` | `encList encNat`, `encList encAtom` |
| `UCRPQ` | `(arity, disjuncts)` | `encNat`, `encList encCRPQ` |
| `Instance` | `(alphabet, query, k)` | `encList encNat`, `encUCRPQ`, `encNat` |

Injectivity follows from the injectivity of the library combinators (which the library
proves) and of the tuple maps. `enc` is an ordinary computable definition. For example,
`Spec.enc ⟨∅, ⟨0, []⟩, 0⟩ = [false, true, false, false]`.

## Choices

1. **Library combinators.** We use the library's `encNat`/`encPair`/`encList` instead of
   a custom format. They are the encodings for which the library supplies
   machine-level capabilities (pair projections, list traversal, and so on), and they
   are injective by construction.
2. **Numbers in binary.** Every natural number (letters, variables, states, the number
   of states, the arity, and `k`) is written in binary, matching `Problem.size`. That
   size counts every number by its binary length `binLen`. Inside a pair or a list the
   number is framed, so its length is about twice its bit length.
3. **The alphabet.** `Instance.alphabet` is a `Finset ℕ`, which has no canonical order as
   data. It is encoded as the list `alphabet.sort (· ≤ ·)` of its letters in increasing
   order. This list is computable (`Finset.sort` is computable), has no duplicates, and
   determines the set (`Finset.sort_toFinset`), so the map is injective. Its length is
   the sum of the framed letter lengths, matching the alphabet term
   `∑ a ∈ alphabet, binLen a` of `Problem.size`.
4. **Field order.** Fields are encoded in their declaration order in `Problem.lean`. No
   field is omitted, so every instance, well formed or not, has its own code. Instances
   that are not well formed (letters outside the alphabet, states out of range, wrong
   arities) are encoded like any other instance. `Problem.IsYes` makes them
   no-instances.
5. **Bit strings that encode no instance** are just words outside the image of `enc`.
   `PolyTimeComplete` and `EXPSPACE` are stated in the library relative to the encoding,
   so these words need no special treatment here.

## Size bounds

The encoding length and `Problem.size` are linearly related. Both bounds are proved
in full:

* `Spec.length_enc_le : (enc I).length ≤ 167 * Problem.size I`, hence
  `enc_length_le` with `c = 167`, `d = 1`;
* `Spec.size_le_length_enc : Problem.size I ≤ 2 * (enc I).length + 1`, hence
  `size_le_enc` with `c = 2`, `d = 1`.

The proofs go level by level (`encTrans`, `encNFA`, `encAtom`, `encCRPQ`, `encUCRPQ`,
`enc`). At each level the encoding length is at most a constant times the size
counted by `Problem` for that object (`NFA.size`, `CRPQ.size`, `UCRPQ.size`, and the
summands of these for transitions and atoms). Conversely, that size is at most
`2 · length + 1`. Two facts make this work:

* every object counts at least `1` in `Problem.size` (`binLen n ≥ 1`, and `CRPQ.size`
  has a leading `1`), which covers the constant overhead of frames and empty lists;
* `binLen n ≤ 2 · |n.bits| + 1`, which covers the number `0`, whose `encNat` code is
  empty.

The constants are not tight.
