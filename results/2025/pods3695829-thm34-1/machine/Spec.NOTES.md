# Notes on `Spec.lean`

`Spec.lean` states Theorem 3.4, item 1, of Calautti, Livshits, Pieris, Schneider, *Below and
Above Why-Provenance for Datalog Queries* (PODS 2024): for each `PT ∈ {ALL, NR, UN}`,
`WhyMinimal_PT[Dat]` is PTIME-complete in data complexity. It fixes an encoding
`Spec.enc : Problem.Instance ↪ List Bool` of the measured part `(D, t̄, D')`, proves that its
length and `Problem.size` are polynomially (in fact linearly) related, and defines
`MainStatement` with the library's `Cslib.Complexity.P` and `Cslib.Complexity.LogSpaceHard`.

## The statement

`MainStatement` is the conjunction of
- **membership**: for every value `q` of the fixed part (the class `PT` and the Datalog query
  `Q = (Σ, R)`), the set of yes-instances `{i | Problem.IsYes q i}` is in `P Spec.enc`;
- **hardness**: for every case `c ∈ {ALL, NR, UN}` there is a value `q` of the fixed part with
  `Problem.caseOf q = c` (i.e. `q.pt = c`) whose yes-instances are `P`-hard under logspace
  many-one reductions (`LogSpaceHard P Spec.enc`), i.e. every problem in `P`, under any
  encoding of its instances, reduces to it by a function computable in logarithmic space.

"Data complexity" corresponds to the fixed part `q` being a parameter outside the encoded
input: only `(D, t̄, D')` is encoded and measured.

## The encoding

All components are built from the library's encodings
(`Turing.MultiTapeTM.encNat`, `encList`, `encBits`, `encPair`, whose framing is
`frame w = w.flatMap (fun b => [true, b]) ++ [false]`).

| Object | Encoding |
|---|---|
| natural number `n` (relation name, arity, constant) | `encNat n = n.bits`, binary, least significant bit first (`0` is the empty word) |
| list of naturals `[c₁,…,cₙ]` (the tuple `t̄`, the arguments of a fact) | `encList encNat`: the concatenation of the framed binary codes |
| fact `R(c₁,…,cₙ)`, `R = ⟨r, m⟩` (`Spec.encFact`) | `encPair encNat (encPair encNat (encList encNat)) (r, m, [c₁,…,cₙ])`: `frame(bin r) ++ frame(bin m) ++ encList encNat [c₁,…,cₙ]` |
| finite set of facts `S` (`Spec.encFactSet`) | `encList encBits (Spec.factWords S)`: the codes `encFact f` of the facts `f ∈ S`, sorted in increasing lexicographic order of bit strings (Mathlib's order on `List Bool`, with `false < true` and a proper prefix smaller), each framed and concatenated |
| instance `(D, t̄, D')` (`Spec.enc`) | `encPair encFactSet (encPair (encList encNat) encFactSet) (D, t̄, D')`: `frame(code D) ++ frame(code t̄) ++ code D'` |

### Choices

- **Binary numbers.** Relation names, arities and constants are written in binary, matching
  `Problem.size`, which charges `bitLength n = ⌊log₂ n⌋ + 1` per number. A unary code would
  not satisfy `enc_length_le`.
- **The arity is written explicitly** in every fact, as in `Problem.Fact` and
  `Problem.factSize`: `Pred` is a pair (name, arity), so it is part of the fact's identity.
- **Canonical listing of finite sets.** `Finset`s are unordered, so a set is encoded through a
  canonical list: the codes of its facts in increasing lexicographic order. Each set has
  exactly one code. This is what makes `enc` a function on `Problem.Instance`, and it is
  computable (Mathlib's `Finset.sort`, i.e. merge sort on the underlying multiset). Sorting
  the codes, not the facts, avoids defining an order on `Problem.Fact`. Every fact of a set
  is listed once, since a `Finset` has no duplicates.
- **Framing / self-delimitation.** The library's `frame` doubles each bit and adds a
  terminator. It is used at every level (pairs, list elements), so the code can be parsed
  unambiguously from left to right. Injectivity of `enc` follows from the injectivity of the
  library encodings, the injectivity of field projections into tuples (`factFields`,
  `instFields`), and the fact that the sorted list determines the set (`Finset.sort_toFinset`).
  Nesting is of fixed depth, so framing costs only a constant factor.
- **Field order.** Instances are encoded in the order of the fields of `Problem.Instance`
  (`db`, `tuple`, `sub`), facts as (name, arity, arguments), right-nested as `encPair` does.
- **No validity conditions in the encoding.** Every `Problem.Instance` value is encoded,
  including those violating the input conditions of the paper (facts outside `edb(Σ)`, wrong
  arities, `t̄ ∉ dom(D)^{ar(R)}`, `D' ⊄ D`). As in `Problem.lean`, such inputs are
  no-instances by `Problem.IsYes`. Bit strings outside the image of `enc` are not instances.
- **Computability.** `enc` is an ordinary computable Lean definition, checked by the
  compiled `checkEncoderComputable` in `scripts/CheckSpec.lean`.

## Size bounds

Write `L(n) = (encNat n).length`. Then `L(n) ≤ bitLength n ≤ L(n) + 1` (the `+1` accounts for
`0`, whose code is empty). From this:

- `(encFact f).length ≤ 3 · factSize f` and `factSize f ≤ (encFact f).length + 1`;
- `(encFactSet S).length = Σ_{f∈S} (2·(encFact f).length + 1)`, which lies between
  `Σ_{f∈S} factSize f` and `7 · Σ_{f∈S} factSize f`;
- the tuple code length is at most `2 · Σ (1 + bitLength cᵢ)`, and `Σ (1 + bitLength cᵢ)` is
  at most twice the tuple code length;
- `(enc i).length = 2·|code D| + 1 + 2·|code t̄| + 1 + |code D'|`.

Hence `Spec.enc_length_le` holds with `c = 14, d = 1` and `Spec.size_le_enc` with
`c = 1, d = 1`: the encoded length and `Problem.size` are within constant factors of each
other, so "polynomial in the size of the instance" means the same thing for both.

## Library notions used

- `Cslib.Complexity.P enc`: problems whose characteristic Boolean function is computable in
  polynomial time by a multi-tape Turing machine, with inputs encoded by `enc`.
- `Cslib.Complexity.LogSpaceHard P enc B`: every `A ∈ P encA` (for every type and encoding)
  satisfies `LogSpaceReducible encA enc A B`, i.e. some `f` computable in logarithmic space with
  respect to `encA` and `enc` has `a ∈ A ↔ f a ∈ B`. The reduction must output the canonical
  code of its result `f a`, including the sorted listing of the sets of facts.
