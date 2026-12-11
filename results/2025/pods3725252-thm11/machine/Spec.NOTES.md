# Notes on Spec.lean

`Spec.lean` states Theorem 1.1 of Buzzega, Conte, Kobayashi, Kurita, Punzi
("Another MCS is NP-complete, even for instances where |Z| = O(n)") as

    def MainStatement : Prop := Cslib.Complexity.NPComplete Spec.enc {i | Problem.IsYes i}

`Cslib.Complexity.NPComplete` (in `CslibFrontier.Computability.Complexity.Reduction`) means
that the set is in `NP Spec.enc` (it has a polynomial-time verifier on the encoded instances) and
that every problem in NP, under any encoding of its instances, reduces to it by a map computable in
polynomial time with respect to `Spec.enc`. The problem itself (instances, the promise on Z, the
restriction |Z| ≤ 1 · n, the yes-instances) is exactly as in `Problem.lean`; `Spec.lean` adds
only the encoding. The only import besides `Problem` is
`CslibFrontier.Computability.Complexity.Reduction`.

## The encoding `Spec.enc : Problem.Instance ↪ List Bool`

The encoding is built from the library's standard encodings in `Turing.MultiTapeTM`, in four
layers:

1. **Symbols** (`ℕ`): `encNat`, the binary digits of the number, least significant first
   (`Nat.bits`). The symbol `a` takes `Nat.size a` bits (so `0` is the empty word).
2. **Strings** (`Problem.Str = List ℕ`): `Spec.encStr = encList encNat`, the concatenation of
   the *framed* symbol encodings. `frame w` writes every bit `b` of `w` as `true, b` and ends
   with `false`, so its length is `2|w| + 1`. A string `w` therefore takes
   `Σ_{a ∈ w} (2 · Nat.size a + 1)` bits.
3. **Finite sets of strings** (`Finset Str`): `Spec.encSet`. A `Finset` has no order of its own,
   so to get a single canonical word its elements are first listed in increasing order by
   `Spec.sortedList s = s.sort (· ≤ ·)`, using Mathlib's lexicographic linear order on
   `List ℕ` (`List.instLinearOrder`). That list is then encoded with `encList encStr`: the
   string encodings, each framed and concatenated. This is injective because
   `(s.sort (· ≤ ·)).toFinset = s` (`Spec.sortedList_injective`).
4. **Instances** (`⟨S, Z⟩`): `Spec.enc = toPair.trans (encPair encSet encSet)`. The instance is
   first sent to the pair `(S, Z)` (`Spec.toPair`, injective because the structure is determined
   by its fields). Then `encPair` writes the framed encoding of `S` followed by the plain
   encoding of `Z`.

Example (computed with `#eval`): `Spec.sortedList {[1,0],[0,5,5],[2]} = [[0,5,5],[1,0],[2]]`.

### Why these choices

* **Library encodings.** `encNat`, `encList`, `frame` and `encPair` are what the library's
  polynomial-time machinery (`ComputableInPolyTime`, `fun_prop`/`polytime`) is set up for. In
  particular `NP` is defined using `encPair enc encBits`, so the pairing used inside `Spec.enc`
  is the same one the library uses everywhere else.
* **Binary symbols.** The alphabet is unbounded (the paper's reduction uses 2v symbols), so
  symbols are written in binary, as `Problem.size` also counts them (`1 + Nat.size a` per
  symbol). Writing them in unary would make the encoding exponentially longer than
  `Problem.size`.
* **Sorting for sets.** `Finset.sort` is computable, so `Spec.enc` is a computable function,
  as required (`scripts/CheckSpec.lean` compiles a definition that calls it). Lexicographic
  order is just a fixed total order. Any other computable canonical order would give an
  encoding of exactly the same length.
* **Framing.** Each layer frames its components, so the code is uniquely decodable (this is
  where injectivity comes from) and every field can be found by a left-to-right scan. Framing
  doubles lengths at each level, which is only a constant factor here because there are three
  levels.
* **No validity information in the encoding.** The promise "every string of Z is an MCS of S"
  and the bound |Z| ≤ n are not encoded or enforced by the encoding. As `Problem.NOTES.md`
  explains, they are conjuncts of `Problem.IsYes`. Every `Problem.Instance` has an encoding, and
  the encoding is injective but not surjective: words that do not decode to an instance belong
  to no instance.

## Size bounds (proved in full)

With `‖s‖ = Σ_{w ∈ s} Problem.strSize w`, where `strSize w = 1 + Σ_{a ∈ w} (1 + Nat.size a)`:

* `Spec.length_encStr`: `|encStr w| = Σ_{a ∈ w} (2 · Nat.size a + 1)`.
* `Spec.length_encSet`: `|encSet s| = Σ_{w ∈ s} (2 · |encStr w| + 1)`.
* `Spec.length_enc`: `|enc i| = 2 · |encSet S| + 1 + |encSet Z|`.
* `strSize w ≤ 2 · |encStr w| + 1 ≤ 4 · strSize w` (`Spec.strSize_le`, `Spec.encStr_le`), so
  `‖s‖ ≤ |encSet s| ≤ 4 · ‖s‖`.

So the encoding length and `Problem.size` (`= 1 + ‖S‖ + ‖Z‖`) are linearly related:

* `Spec.enc_length_le` holds with `c = 8`, `d = 1`: `|enc i| ≤ 8 · (size i + 1)`;
* `Spec.size_le_enc` holds with `c = 1`, `d = 1`: `size i ≤ |enc i| + 1`.

`#print axioms` shows that `MainStatement`, `Spec.enc_length_le` and `Spec.size_le_enc` use only
`propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and there are no new axioms.
`MainStatement` is stated, not proved or assumed.
