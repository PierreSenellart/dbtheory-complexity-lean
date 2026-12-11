# Notes on `Spec.lean`

## The statement

`MainStatement` is the definition required by the task, verbatim. For every fixed part
`q : Problem.Param` (an AggCQ `A = α ∘ τ^i_id ∘ Q` with `α ∈ {Min, Max, Avg, Qnt_q}`, `Q`
without self-joins and not all-hierarchical, together with its schema), it states that
`Problem.count q` is hard for `#P` under polynomial-time oracle (Turing) reductions:

- `Cslib.Complexity.HardUnder R @SharpP (Problem.count q)` means: for every type `α`, every
  encoding `e : α ↪ List Bool` and every `f ∈ SharpP e`, the relation `R e f (Problem.count q)`
  holds.
- Here `R e f g` is `ComputableInPolyTimeWithOracle (bitGraph Spec.enc g) f e encNat`. So `f`
  is computable in polynomial time, with input encoded by `e` and output in binary (`encNat`),
  by an oracle machine. Its oracle is the bit graph of `g`: the words
  `encPair Spec.enc encNat (I, j)` such that bit `j` of `g I` is `1`.

This is the `FP^#P`-hardness half of "`FP^#P`-complete" in Corollary 7.2. The value
`Problem.count q I` is the natural number fixed by `Problem.lean` (`encodeRat` of the Shapley
value on valid instances, `0` otherwise). `Problem.NOTES.md` gives the polynomial-time maps
between that number and the rational value, in both directions.

The only choice made in `Spec.lean` is the encoding `Spec.enc` of instances. It enters the
statement through the oracle language `bitGraph Spec.enc (Problem.count q)`: oracle queries
name an instance by its code under `Spec.enc`.

## The encoding `Spec.enc`

It is built only from the library's standard encodings in `Turing.MultiTapeTM`:

- `encNat`: a natural number as its binary digits, least significant first (`Nat.bits`).
- `encIntBin`: an integer as a sign bit followed by the binary digits of its absolute value.
- `encRat`: a rational `v`, in lowest terms `p/q` with `q > 0`, as
  `encPair encIntBin encNat (p, q)`. Its length is `2·|bin |p|| + |bin q| + 3`.
- `encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b`, where `frame` doubles each bit and adds a
  terminator. Its length is `2·|e₁ a| + 1 + |e₂ b|`.
- `encList e [a₁, …, a_n] = frame (e a₁) ++ … ++ frame (e a_n)`. Its length is
  `Σ (2·|e a_j| + 1)`.

From these:

- **Constants** (`Problem.Const = ℚ`) are encoded by `encRat`.
- **Facts** (`Spec.encFact`): `R(a₁, …, a_k)` is encoded as
  `encPair encNat (encList encRat) (R, [a₁, …, a_k])`. This is the relation name in binary,
  framed, followed by the list of its constants. The arity is not written separately: it is
  the length of the list.
- **Instances** (`Spec.enc`): `(Dⁿ, Dˣ, f)` is encoded as
  `encPair (encList encFact) (encPair (encList encFact) encFact) (Dⁿ, (Dˣ, f))`.

The lists `endo` and `exo` are encoded as given, in order and with any repetitions. This
matches `Problem.Instance`, which carries lists, and `Problem.size`, which counts every listed
fact. `Spec.enc` is injective because each component encoding is. It is a computable
definition: `scripts/CheckSpec.lean` compiles it.

The encoding is a standard composition of framed binary codes, so decoding it is
straightforward. The library provides `Decoder`s for `encNat`, for framed pairs and for lists.
I found no packaged `Decoder` for `encIntBin` or `encRat`, and none is used or claimed in
`Spec.lean`. Their codes are a sign bit followed by binary digits, and a framed pair of
these. All numbers are written in binary, as in `Problem.size`: no number is written in unary.

## Size bounds (proved in `Spec.lean`)

With `ratSize v = 1 + |bin |p|| + |bin q|` and
`factSize F = 1 + |bin R| + Σ ratSize(a_j)`, as in `Problem.lean`:

- `ratSize v ≤ |encRat v| ≤ 3·ratSize v` (`length_encRat_bounds`);
- `factSize F ≤ |encFact F| ≤ 7·factSize F` (`length_encFact_bounds`);
- for a list `l` of facts, `Σ factSize ≤ |encList encFact l| ≤ 15·Σ factSize`
  (`length_encList_encFact_bounds`);
- hence `size I ≤ |enc I|` and `|enc I| ≤ 32·(size I + 1)`.

These give `size_le_enc` with `c = 1, d = 1` and `enc_length_le` with `c = 32, d = 1`. The
encoding length and `Problem.size` are therefore linearly related, so "polynomial in the size
of the input" means the same thing for both measures.

## Auxiliary declarations

`Spec.encFact`, `Spec.ratCost` (the bits spent on one framed constant inside a fact's code),
and the lemmas `length_encRat_bounds`, `length_encFact`, `length_encFact_bounds`,
`length_encList_encFact_bounds`, `length_enc`, `sum_map_le` and `sum_map_mul` are helpers for
the two size bounds.
