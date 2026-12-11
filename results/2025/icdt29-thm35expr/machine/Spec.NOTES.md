# Notes on Spec.lean

`Spec.lean` encodes the instances of `Problem` (FC-Datalog programs) as bit strings, proves
that the encoding length and `Problem.size` are polynomially related, and states
`MainStatement`. `MainStatement` is the expression-complexity part of Theorem 3.5 (Theorem 3.12
of the full version). It has two parts:

- **membership:** for every fixed part `q` (an alphabet size and a word over it), the set of
  yes-instances `{P | Problem.IsYes q P}` is in `Cslib.Complexity.PSPACE Spec.enc`;
- **hardness:** for some `q`, that set is `Cslib.Complexity.PSPACEHard` with respect to
  `Spec.enc`. That is, every `PSPACE` problem, under any encoding, reduces to it by a
  polynomial-time reduction.

`MainStatement` is stated but not proved.

## The encoding `Spec.enc`

The encoding is built only from the library's standard bit-string combinators in
`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings`:

| Combinator | Encodes | As |
|---|---|---|
| `encNat` | `ℕ` | its binary digits, least significant first (`Nat.bits`; `0` is the empty word) |
| `encPair e₁ e₂` | `α × β` | `frame (e₁ a) ++ e₂ b` |
| `encList e` | `List α` | the concatenation of `frame (e a)` over the elements |
| `encSum e₁ e₂` | `α ⊕ β` | a tag bit (`false` for the left summand, `true` for the right), then the payload |

Here `frame w` writes every bit `b` of `w` as `true, b` and ends with `false`. So
`|frame w| = 2|w| + 1`, and the frame can be split off unambiguously.

Each type of `Problem` is first sent injectively to a type built from `ℕ`, `×`, `List` and `⊕`.
These maps are structural:

| Type | Mapped to | Map |
|---|---|---|
| `Sym` | `ℕ ⊕ ℕ` | `term a ↦ inl a`, `var x ↦ inr x` (`symToSum`) |
| `Atom` | `(ℕ × List Sym) ⊕ (ℕ × List ℕ)` | `eq x α ↦ inl (x, α)`, `rel R ys ↦ inr (R, ys)` (`atomToSum`) |
| `Rule` | `ℕ × (List ℕ × List Atom)` | `(headRel, headArgs, body)` (`ruleToTuple`) |
| `Program` | `ℕ × (List (ℕ × ℕ) × (ℕ × List Rule))` | `(univVar, relations, ans, rules)` (`programToTuple`) |

Then:

- `encSym = encSum encNat encNat`;
- `encAtom = encSum (encPair encNat (encList encSym)) (encPair encNat (encList encNat))`;
- `encRule = encPair encNat (encPair (encList encNat) (encList encAtom))`;
- `enc = encPair encNat (encPair (encList (encPair encNat encNat)) (encPair encNat (encList encRule)))`.

Each of these is the composition (`Function.Embedding.trans`) of the structural injection and
the combinator encoding, so it is an embedding. All of these are computable definitions, and
`scripts/CheckSpec.lean` compiles the encoder.

### Choices

1. **Library combinators only.** These combinators are the library's standard instance
   encodings. They come with machine-level decoding capabilities (`PairEncoding`,
   `ListEncoding`), so the encoding is a "reasonable" one in the usual sense. No ad hoc bit
   layout was introduced.
2. **Binary numbers.** Variables, relation symbols, arities and terminal letters are written
   in binary (`encNat`). This matches `Problem.size`, which counts `numSize n = max 1 (Nat.size n)`
   for each of them, and Problem.NOTES.md §8 (the paper gives no number in unary in a program).
3. **Field order.** Fields are encoded in their declaration order in `Problem`.
4. **Raw data.** The encoding covers every `Problem.Instance`, including those that are not
   well-formed Boolean or linear programs. As Problem.NOTES.md §4 describes, well-formedness is
   part of `IsYes`. The encoding does not use the fixed part `q`, in particular not the alphabet
   size. A terminal letter is encoded as the natural number it is, even if it lies outside the
   alphabet.
5. **Lists keep order and multiplicity.** Rules, body atoms, declared relations, head arguments
   and pattern symbols are encoded as the lists given in the instance. Different orderings are
   different instances, as in `Problem`.

## Size bounds

`Spec.enc_length` proves the linear bounds `Problem.size P ≤ |enc P| ≤ 15 · Problem.size P`.
The intermediate bounds are:

- `|encSym s| ≤ s.size ≤ |encSym s| + 1`;
- `|encAtom φ| ≤ 3 · φ.size`;
- `|encRule ρ| ≤ 7 · ρ.size`;
- the size of an atom or rule is at most the length of its encoding.

The proofs use the facts that `|n.bits| = Nat.size n ≤ numSize n ≤ |n.bits| + 1` and that each
frame adds at least one bit. These bounds give:

- `enc_length_le` with `c = 15`, `d = 1`;
- `size_le_enc` with `c = 1`, `d = 1`.

Both are proved in full and use only the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## The statement

`MainStatement` is exactly the definition that the task prescribes:

- `PSPACE` is `Cslib.Complexity.PSPACE`: a Boolean decider computable by a deterministic
  multi-tape Turing machine within space polynomial in `|enc P|`;
- `PSPACEHard` is `Cslib.Complexity.PSPACEHard`: hardness under polynomial-time many-one
  reductions (`PolyTimeReducible`) from every `PSPACE` problem with any encoding.

The fixed part `q : Problem.Param` is not encoded. It is a parameter of the problem: there is one
set of instances per `q`, and membership is claimed for each of them. Hardness is claimed for
some `q`.
