# Notes on `Spec.lean`

`Spec.lean` gives a bit-string encoding `Spec.enc` of the instances of
`k-Minimal Sufficient Reason({0,1}, D_H)` (as defined in `Problem.lean`). It proves that the
encoding length and `Problem.size` are polynomially related, and it states Theorem 7.4 (the
k-Minimal Sufficient Reason part) as `MainStatement`:

```lean
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes q i}
```

`Cslib.Complexity.NPHard encB B` is cslib-frontier's NP-hardness under polynomial-time
many-one reductions (`CslibFrontier.Computability.Complexity.Reduction`). Every NP problem,
with any encoding of its instances, reduces to `B` by a function computable in polynomial time
by a multi-tape Turing machine with respect to the two encodings. The statement quantifies
over every `q : Problem.Param`, that is, every odd integer `k ≥ 3`, as the paper does.

## The encoding

An instance `I = (S⁺, S⁻, x̄, X)` is first turned into a canonical tuple (`Spec.toTuple`):

```
(sort S⁺, sort S⁻, x̄, sort X) : List (List Bool) × List (List Bool) × List Bool × List ℕ
```

Then the tuple is encoded with the library's standard combinators (`Spec.encTuple`):

```
encPair (encList encBits) (encPair (encList encBits) (encPair encBits (encList encNat)))
```

`Spec.enc I = encTuple (toTuple I)`. In detail:

- **Vectors** (`List Bool`) are encoded as themselves (`encBits`), one bit per component
  with `true` = 1.
- **Indices** of `X` are encoded in little-endian binary (`encNat n = n.bits`), which has
  `Nat.size n` bits. This matches the per-index cost in `Problem.size`.
- **Lists** are encoded by `encList`: the concatenation of the framed encodings of the
  elements. `frame w` writes every bit `b` of `w` as `1 b` and ends with `0`, so it has length
  `2|w| + 1` and is self-delimiting.
- **Tuples** are encoded by nested `encPair`: each component except the last is framed,
  and the last is appended as is.

These are the library's own combinators (`Turing.MultiTapeTM.encPair`, `encList`, `encBits`,
`encNat`), which come with Turing-machine capabilities (`PairEncoding`, `ListEncoding`).

## Choices

1. **Canonical order for sets.** `Finset`s have no computable canonical listing apart from
   sorting. So `S⁺` and `S⁻` are listed in increasing order of the lexicographic order on
   `List Bool` (Mathlib's linear order on lists, with `false < true`), and `X` is listed in
   increasing numerical order. Both use `Finset.sort`, which is computable. Sorting makes the
   encoding a function of the set alone. It is injective because `(s.sort).toFinset = s`.
2. **No duplicates, no padding.** Each element of a set appears exactly once. Nothing is added
   beyond the framing.
3. **The dimension `n` is not encoded separately.** Following `Problem.lean`, `n` is the
   length of `x̄`. Vectors of the wrong length are not ruled out by the encoding. Such
   instances are encodable and are no-instances through `Problem.WellFormed`.
4. **The parameter `k` is not encoded.** It is the fixed part of the input. There is one
   problem for each `q : Problem.Param`, and all of them use the same encoding `Spec.enc` of
   the measured part.
5. **Field order.** The fields are encoded in the order `S⁺, S⁻, x̄, X`, which is the order of
   the fields of `Problem.Instance` and of the paper's INPUT.
6. **Computability.** `Spec.enc` is a computable definition. `scripts/CheckSpec.lean` compiles a
   function that uses it, and it can be evaluated with `#eval`.

## Length bounds

`Spec.length_enc` computes the length exactly:

```
|enc I| = 2·Σ_{v∈S⁺}(2|v|+1) + 1 + 2·Σ_{v∈S⁻}(2|v|+1) + 1 + 2|x̄| + 1 + Σ_{i∈X}(2·size(i)+1)
```

Compare `Problem.size I = Σ_{S⁺}(|v|+1) + Σ_{S⁻}(|v|+1) + (|x̄|+1) + Σ_X(size(i)+1) + 1`.
The two are linearly related:

- `enc_length_le`: `|enc I| ≤ 4 · (size I + 1)` (constants `c = 4`, `d = 1`);
- `size_le_enc`: `size I ≤ |enc I| + 1` (constants `c = 1`, `d = 1`).

So "polynomial in the length of the encoding" and "polynomial in `Problem.size`" mean the same
thing for this encoding.
