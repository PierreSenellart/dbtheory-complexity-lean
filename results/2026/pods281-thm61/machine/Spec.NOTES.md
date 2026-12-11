# Notes on `Spec.lean` (Theorem 6.1)

`Spec.lean` defines the encoding `Spec.enc : Problem.Instance ↪ List Bool`. It proves that
the encoding is polynomially related to `Problem.size` (`Spec.enc_length_le`,
`Spec.size_le_enc`), and it states `MainStatement`. `MainStatement` is neither proved nor
assumed.

## The statement

```lean
def MainStatement : Prop :=
  ∀ c, ∃ q, Problem.caseOf q = c ∧
    Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes q i}
```

For each of the five cases (`V_elem`, `V_pos`, `V^w_elem`, `V^w_pos`, `V_{Q,D}`), some value
of the fixed part (schema `Σ`, a volume assignment `V` of that kind together with its weights
in the weighted cases, and a CQ `Q` over `Σ`) makes the decision variant of
`CQEval[Σ, V, Q]` NP-hard. `Cslib.Complexity.NPHard` is the library's NP-hardness under
polynomial-time many-one reductions, computable by multitape Turing machines, with respect to
the instance encoding `Spec.enc`. This matches the paper's reading of Theorem 6.1: the
problem is NP-hard for *some* fixed `Σ`, `V` and `Q` of each kind, not for every one. For
example, a query with an empty head has at most one answer, which makes the problem trivial.

## The encoding

Everything is built from the library's standard combinators in
`CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/`. `frame w` writes each bit
`b` of `w` as `true, b` and then ends with `false`, so its length is `2·|w| + 1`.

| Object | Code | Lean |
|---|---|---|
| natural number `n` | binary, least significant bit first (`Nat.bits n`); `0` is the empty word | `encNat` |
| tuple `R(a₁,…,a_k)` | `frame(encNat R) ++ frame(encNat a₁) ++ … ++ frame(encNat a_k)` | `Spec.encTuple = encPair encNat (encList encNat)` |
| database `D` | `frame(w₁) ++ … ++ frame(w_m)`, where `w₁ < … < w_m` are the codes of the tuples of `D` in increasing lexicographic order of `List Bool` | `Spec.dbWords`, `Spec.encDb` |
| threshold `th` | `encRat th`: the framed sign-magnitude binary code of the numerator, then the binary code of the denominator, with `th` in lowest terms (Mathlib's normal form of `ℚ`) | `encRat` (library) |
| instance `(D, k, th)` | `frame(encDb D) ++ frame(encNat k) ++ encRat th` | `Spec.encFields = encPair encDb (encPair encNat encRat)`, `Spec.enc` |

Choices made:

1. **Binary numbers.** Relation names, data values, `k`, and the numerator and denominator of
   `th` are all written in binary. This agrees with `Problem.size`, which charges the binary
   length (`bitLen`) for each of them. No number is written in unary.
2. **Canonical order of the database.** A `Finset` has no order of its own. To get a
   computable injective encoding, the tuple codes are sorted with Mathlib's lexicographic
   linear order on `List Bool` (`List.instLinearOrder`), via `Finset.sort`. Injectivity
   follows: the sorted list determines the set of codes (`Finset.sort_toFinset`), and that
   set determines `D` because `encTuple` is injective.
3. **Self-delimiting fields.** Every component except the last of a pair is framed. So the
   relation name, each value, each tuple, the database, and `k` can all be read back without
   ambiguity. The arity of a tuple is implicit in the number of framed values that follow the
   name.
4. **Threshold.** The library's `encRat` is reused unchanged. It encodes the reduced fraction
   `num/den` (`den ≥ 1`), with a sign bit for the numerator.
5. **Field order.** The order is database, `k`, threshold, which is the declaration order of
   `Problem.Instance`.
6. **Computability.** `Spec.enc` is a computable definition: `Finset.sort` and `Finset.image`
   are executable. For example, `#eval (Spec.enc ⟨{(1, [2, 3]), (0, [])}, 2, -3/4⟩).length`
   evaluates to `76`.

## Size bounds

With `s(n) = Nat.size n` (the binary length, `0` for `n = 0`), `Problem.bitLen n = max 1 s(n)`
(`Spec.bitLen_eq`). The exact lengths are:

* `|encTuple R(ā)| = 2·s(R) + 1 + Σᵢ (2·s(aᵢ) + 1)` (`Spec.length_encTuple`);
* `|encDb D| = Σ_{t ∈ D} (2·|encTuple t| + 1)` (`Spec.length_encDb`);
* `|encRat th| = 2·s(|num|) + s(den) + 3` (library `length_encRat`);
* `|enc i| = 2·|encDb D| + 1 + 2·s(k) + 1 + |encRat th|` (`Spec.length_enc`).

From these:

* `|encTuple t| ≤ 3·tupleSize t` and `tupleSize t ≤ |encTuple t| + 1`;
* `|encDb D| ≤ 7·Σ_t tupleSize t` and `Σ_t tupleSize t ≤ |encDb D|`;
* `enc_length_le`: `|enc i| ≤ 14·(size i + 1)` (`c = 14`, `d = 1`);
* `size_le_enc`: `size i ≤ |enc i| + 1` (`c = 1`, `d = 1`).

So the code length and `Problem.size` are linearly related.

## Checking

`scripts/check.sh` prints `CHECK PASSED`. The only axioms used are `propext`,
`Classical.choice` and `Quot.sound`, and nothing uses `sorry`.
