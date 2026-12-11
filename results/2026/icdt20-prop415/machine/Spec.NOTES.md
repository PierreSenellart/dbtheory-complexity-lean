# Notes on `Spec.lean`

`Spec.lean` encodes the instances of `SVC^pdr_{q_{R¬ST}}` (`Problem.Instance`) as bit strings
and states Proposition 4.15 of Bienvenu, Figueira, Lafourcade (ICDT 2026) as
`MainStatement`.

## The statement

`MainStatement` is `HardUnder R @SharpP Problem.count`, with
`R enc f g := ComputableInPolyTimeWithOracle (bitGraph Spec.enc g) f enc encNat`. It says:
for every type `α`, every encoding `enc : α ↪ List Bool` and every `f ∈ SharpP enc`, the
function `f` (output in binary, `encNat`) can be computed in deterministic polynomial time
with oracle access to the language `bitGraph Spec.enc Problem.count`. That language is the set
of words `encPair Spec.enc encNat (I, i)` such that bit `i` of `Problem.count I` is `1`. This
is `#P`-hardness of `Problem.count` under polynomial-time Turing reductions, with instances
encoded by `Spec.enc`.

`Problem.count I` is the natural number `|D|! · Sh(D, ξ^pdr_q, α)`. It determines the
rational Shapley value and is determined by it. `Problem.NOTES.md` gives the conversion, which
runs in polynomial time.

## The encoding `Spec.enc`

It is built only from the library's combinators (`Turing.MultiTapeTM.encNat`, `encSum`,
`encPair`, `encList`, `frame`). `frame w` replaces each bit `b` of `w` by `true, b` and
appends `false`, so its length is `2|w| + 1`.

1. **Constants.** A constant `c : ℕ` is `encNat c = c.bits`, its binary digits with the
   least significant first. `0` is the empty word. Its length is `Nat.size c`.
2. **Facts** (`Spec.encFact`). A fact is first mapped injectively to `ℕ ⊕ (ℕ × ℕ) ⊕ ℕ`
   (`Spec.factSum`: `R(a) ↦ inl a`, `S(a, b) ↦ inr (inl (a, b))`, `T(a) ↦ inr (inr a)`).
   It is then encoded with `encSum encNat (encSum (encPair encNat encNat) encNat)`:
   * `R(a)`    ↦ `false :: encNat a`
   * `S(a, b)` ↦ `true :: false :: frame (encNat a) ++ encNat b`
   * `T(a)`    ↦ `true :: true :: encNat a`

   The tag bits name the relation symbol. Framing the first argument of `S` separates the
   two constants.
3. **Database.** `D` is a `Finset`, so it has no intrinsic order. To make the encoding a
   function of the set, which is required for it to be computable and well defined,
   `Spec.dbList D` lists `D` in increasing order (`Finset.sort`) for `Spec.factOrder`. That
   order is the lexicographic order on `List Bool` (with `false < true`), pulled back along
   the injective map `encFact` (`LinearOrder.lift'`). It is a local instance and only
   determines the order in which the facts are written. The sorted list is encoded with
   `encList encFact`, which is the concatenation of `frame (encFact f)` over the list.
4. **Instance.** `enc (D, α) = encPair (encList encFact) encFact (dbList D, α)`, which is
   `frame (encList encFact (dbList D)) ++ encFact α`.
5. **Injectivity.** `encPair`, `encList`, `encSum` and `encNat` are embeddings in the
   library. `dbList` is injective because `(dbList D).toFinset = D`.
6. **Instances with `α ∉ D`** are encoded like any other instance. `Problem.count` is `0`
   on them, as `Problem.NOTES.md` specifies. The encoding does not restrict to `α ∈ D`.
7. **Computability.** `enc` is an ordinary computable definition. `Finset.sort` is merge sort
   on the underlying multiset, and the order is decidable through the lexicographic order on
   `List Bool`. `scripts/CheckSpec.lean` compiles a definition that uses it.

## Size bounds

`Problem.size` charges each fact one unit plus `bitLength c = max 1 (Nat.size c)` per
constant. It charges `D` and `α` in the same way.

* `Spec.length_encFact` gives the exact lengths: `1 + size a` for `R(a)`,
  `3 + 2·size a + size b` for `S(a, b)`, and `2 + size a` for `T(a)`.
* `Spec.length_encFact_le`: `|encFact f| ≤ 3 · f.size`.
  `Spec.factSize_le`: `f.size ≤ 3 · |encFact f| + 3`.
* `Spec.length_enc`: `|enc I| = 2 · Σ_{f ∈ D} (2|encFact f| + 1) + 1 + |encFact α|`.
* `Spec.enc_length_le` uses `c = 15, d = 1`: `|enc I| ≤ 15 · (size I + 1)`. It uses
  `f.size ≥ 2`.
* `Spec.size_le_enc` uses `c = 6, d = 1`: `size I ≤ 6 · (|enc I| + 1)`.

So the encoding length and `Problem.size` are linearly related.

## Choices made

* Constants are written in binary, matching `Problem.size`. Binary is also the standard
  succinct representation.
* The database is written in a canonical sorted order, so each `Finset` has a single
  encoding. Any polynomial-time computable canonical order would do. The one used here comes
  from the encodings themselves.
* The tagged-sum layout for facts and the frame/pair layout for lists come from the
  library's standard combinators. This keeps the encoding compatible with the library's
  existing decoders and pair encodings, for example `encPair Spec.enc encNat` in `bitGraph`.
* The output encoding of `#P` functions and of the reduction is `encNat`, binary, as fixed
  by the prescribed `MainStatement`.
