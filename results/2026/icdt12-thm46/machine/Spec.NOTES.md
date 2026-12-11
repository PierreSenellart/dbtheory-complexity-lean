# Notes on `Spec.lean`

`Spec.lean` fixes a bit-string encoding `Spec.enc` of the inputs `⟨Q, I, a, k⟩` of `MA^PJ_bound`
(`Problem.Instance`). It proves that the encoding's length and `Problem.size` are polynomially,
and in fact linearly, related. It then states Theorem 4.6, item 1 of Comer and Tannen as
`MainStatement`. That statement is neither proved nor assumed.

## The encoding

The encoding uses only the library's standard encodings from
`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings`:

| Lean | Value encoded | Bit string |
|---|---|---|
| `encNat` | a natural number (relation symbol index, variable, constant, bound `k`) | its binary digits, least significant first (`Nat.bits`); `0` is the empty word |
| `frame w` | a delimited word | each bit `b` of `w` written as `true, b`, then a closing `false` |
| `encList e` | a list `[x₁, …, xₙ]` | `frame (e x₁) ++ … ++ frame (e xₙ)` |
| `encPair e₁ e₂` | a pair `(x, y)` | `frame (e₁ x) ++ e₂ y` |
| `Spec.encFact` | a fact or atom `(R, [t₁, …, tₖ])` | `encPair encNat (encList encNat)` |
| `Spec.encQuery` | a query `⟨head, body⟩` | `frame (encList encNat head) ++ encList encFact body` |
| `Spec.encInstance` = `Spec.enc` | an input `⟨Q, I, a, k⟩` | `frame (encQuery Q) ++ frame (encList encFact I) ++ frame (encList encNat a) ++ encNat k` |

`Spec.encQuery` and `Spec.encInstance` are declared with the library's `enc_structure` command.
It encodes a structure as the right-nested `encPair` tuple of its fields, in declaration order.
For example, `encInstanceFields = encPair encQuery (encPair (encList encFact) (encPair (encList
encNat) encNat))`. The command also generates the unfolding lemmas (`encInstance_apply`,
`encQuery_apply`) and the field-projection and constructor rules that the library's `fun_prop`
automation uses.

Injectivity comes from the library: `frame` is uniquely decodable, so `encList` and `encPair` are
injective whenever their components are. The encoder is a computable definition and can be run
with `#eval`.

## Choices

1. **Numbers in binary.** All numbers are written in binary, including the bound `k`. This is
   what `Problem.size` measures (`bitLength`), and the paper states that `k` is represented in
   binary. Unary would make the encoding exponentially longer than `Problem.size`.
2. **Standard library encodings.** No custom bit format is used. Lists, pairs and structures use
   `encList`, `encPair` and `enc_structure`, so the encoding matches the conventions used
   elsewhere in the library (for example, by the NP-complete problems in
   `CslibFrontier.Computability.Complexity.Problems`) and works with its polynomial-time
   automation.
3. **Facts and atoms share one encoding.** Both have type `ℕ × List ℕ` (`Problem.Fact` and
   `Problem.Atom` are the same abbreviation), and both use `Spec.encFact`.
4. **Field order.** The fields appear in their order in `Problem.Query` (head, body) and
   `Problem.Instance` (query, database, tuple, bound). The last field of each tuple is not framed,
   as `encPair` specifies.
5. **The schema `Σ` is not encoded.** `Σ` is the fixed part of the problem (`Problem.Param`), so
   it is a parameter of the language `{i | Problem.IsYes q i}`, not part of the input. This
   matches `Problem.size`, which does not count `Σ`.
6. **Ill-formed inputs are encoded too.** Every value of `Problem.Instance` has an encoding,
   including ill-typed facts, non-PJ queries and wrong tuple lengths. By `Problem.IsYes` these are
   no-instances. Not every bit string is the encoding of an instance. This is allowed, because
   `NP` and `NPHard` only refer to encodings of instances.

## Size bounds

`Spec.enc_length_le` and `Spec.size_le_enc` are proved with degree `d = 1`:

* `(enc i).length ≤ 10 * (Problem.size i + 1)`;
* `Problem.size i ≤ 4 * ((enc i).length + 1)`.

The proof compares the two measures level by level (`natList_le`, `fact_le`, `factList_le`,
`query_le`). It uses `(encNat n).length = Nat.size n` and
`Nat.size n ≤ Problem.bitLength n ≤ Nat.size n + 1`. The only difference between the two
measures is that `encNat 0` is empty, while `bitLength 0 = 1`. Each frame costs one bit per
element, which matches the one unit per entry and per list that `Problem.size` charges for
delimiters. So the two measures agree up to constant factors.

## The statement

`MainStatement` is the required definition, verbatim. It says that for every schema `q` (every
`Σ` with a unary and a binary relation symbol), `{i | Problem.IsYes q i}` is in `NP Spec.enc`, and
that for some such `q` this set is `NPHard Spec.enc`. `NP` and `NPHard` are
`Cslib.Complexity.NP`, which uses polynomial-time verifiers over the multi-tape Turing machine
model, and `Cslib.Complexity.NPHard`, which uses polynomial-time many-one reductions from every
NP problem under every encoding.
