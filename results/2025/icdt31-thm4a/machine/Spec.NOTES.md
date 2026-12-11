# Notes on Spec.lean

`Spec.lean` states Theorem 4, first claim, for queries that need not be linear, in data
complexity, as `MainStatement`:

* membership: for every well-formed query `q : Problem.Param`, the yes-instances
  `{i | Problem.IsYes q i}` are in `Cslib.Complexity.PSPACE Spec.enc`;
* hardness: for some query `q`, the same set is `Cslib.Complexity.PSPACEHard Spec.enc`, i.e.
  every problem in `PSPACE`, under any encoding of its instances, reduces to it by a
  polynomial-time reduction (the library's `PolyTimeHard`).

The query `(π, G)` is the fixed part and is not encoded. Only the measured input
`Problem.Instance` is encoded.

## The encoding `Spec.enc`

`Spec.enc` is built only from the library's primitive encodings in
`Turing.MultiTapeTM` (namespace of `CslibFrontier.Computability.Machines.Turing.MultiTape`):

| Component | Encoding |
|---|---|
| natural number (relation symbol, object) | `encNat`: binary digits `Nat.bits`, least significant first (`0` is the empty word) |
| integer (`l = start`, `ℓ = time`) | `encIntBin`: a sign bit (`true` for negative), then the binary digits of the absolute value |
| list | `encList e`: the concatenation of the framed codes `frame (e x)` of its elements |
| pair | `encPair e₁ e₂`: `frame (e₁ x) ++ e₂ y` |

`frame w` is the library's self-delimiting frame of a word: each bit is preceded by a `true`
marker and the word is closed by a `false`, so `|frame w| = 2|w| + 1`.

The encoding has two levels:

* `Spec.encAtom`: a ground atom `R(d₁, …, dₘ)` is the pair `(R, [d₁, …, dₘ])`, encoded with
  `encPair encNat (encList encNat)`.
* `Spec.enc`: an input `I` is the right-nested tuple
  `(I.start, (I.slices, (I.tuple, I.time)))` (`Spec.toTuple`), encoded with
  `Spec.encTuple = encPair encIntBin (encPair (encList (encList encAtom)) (encPair (encList encNat) encIntBin))`.
  So the timestamp `l` comes first, then the list of slices `D_l, …, D_r`, each slice being
  the list of its ground atoms, then the tuple `d̄`, then the timestamp `ℓ`.

Choices made:

1. **Binary numbers.** Relation symbols, objects and timestamps are in binary, matching
   `Problem.size`, which counts their binary lengths. Timestamps are signed, as in
   `Problem.Instance` (`start` and `time` are integers).
2. **Lists as given.** Slices and the program are not normalised. A slice is encoded as the
   list given in the instance, with its order and repetitions. Two instances that differ
   only in the order or repetition of atoms in a slice are different instances and get
   different codes. `Problem.IsYes` reads slices as sets, so such instances have the same
   answer. `Problem.size` also counts repeated atoms, so the two measures agree.
3. **The timeline is explicit.** The slices are listed in order, and empty slices are kept,
   each with its own frame. So `|tem(D)|` is counted in the encoding length, as in
   `Problem.size`.
4. **No validity filtering.** Every value of `Problem.Instance` has a code, including inputs
   that `Problem.IsYes` rejects: atoms outside `EDB(π)` or with the wrong arity, `ℓ` outside
   `tem(D)`, a database with fewer than two slices, or a tuple of the wrong length or with
   objects outside `Δ_D`. These are no-instances by the definition of `Problem.IsYes`.
   Bit strings that are not codes of any instance are not in the domain of the problem.
   `PSPACE enc` and `PSPACEHard enc` are about sets of instances, read through `enc`.
5. **Injectivity.** `enc` is an embedding (`Problem.Instance ↪ List Bool`). Injectivity
   follows from the injectivity of `encPair`, `encList`, `encNat` and `encIntBin`, and from
   the structure extensionality of `GroundAtom` and `Instance`.
6. **Computability.** `enc` is a computable definition, made only of `Nat.bits`, framing,
   list concatenation and `flatMap`. `scripts/CheckSpec.lean` compiles a definition that
   calls it.

## Size bounds

Both bounds are linear (`d = 1`), and both are proved in `Spec.lean`:

* `Spec.enc_length_le` holds with `c = 23`, `d = 1`. Each binary number of `n` bits
  contributes at most `2n + 1` bits after framing. Each nesting level of lists and pairs at
  most doubles the length and adds one bit per element. The size `Problem.size` counts at
  least one unit per number, per atom and per slice, and `intBits` is at least the length of
  `encIntBin`.
* `Spec.size_le_enc` holds with `c = 2`, `d = 1`. `natBits n ≤ |encNat n| + 1`, and
  `intBits z ≤ |encIntBin z| + 1`. Each delimiter unit counted by `Problem.size` is matched
  by a framing bit of the encoding.

So `|enc I|` and `Problem.size I` are polynomially (in fact linearly) related. Polynomial
space and polynomial-time reductions measured in either one are therefore the same notions.

## Library notions used

* `Cslib.Complexity.PSPACE enc`: decided by a deterministic multi-tape Turing machine over a
  binary alphabet. The machine halts on every `enc a` with output `[true]` or `[false]`, and
  uses a number of work-tape cells polynomial in `|enc a|`.
* `Cslib.Complexity.PSPACEHard enc B` (`PolyTimeHard @PSPACE enc B`): every problem in
  `PSPACE`, over any type of instances and any encoding of them, reduces to `B` by a function
  computable in polynomial time between the encodings.
