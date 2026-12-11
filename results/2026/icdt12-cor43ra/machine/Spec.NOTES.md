# Notes on `Spec.lean`: the statement of Corollary 4.3, item 3

Source: J. Comer and V. Tannen, *The Complexity of Finding Missing Answer Repairs*,
Corollary 4.3 item 3: "MA^RA_dec is undecidable". The problem `Problem.IsYes` on inputs
`Problem.Instance` is documented in `Problem.NOTES.md`.

## The statement

```lean
def MainStatement : Prop := ¬ @ComputablePred Problem.Instance Spec.primcodable Problem.IsYes
```

`ComputablePred p` (Mathlib) means that there is a total computable (partial recursive)
function `Problem.Instance → Bool` that decides `p`. Computability is relative to a
`Primcodable` structure, which codes the inputs as natural numbers. The library states
undecidability results in the same form, for example
`not_computablePred_solvable_bool` for PCP and `not_computablePred_finSat` for Trakhtenbrot's
theorem. `MainStatement` says that no algorithm decides, from the code of `⟨Σ, Q, I, a⟩`,
whether a repair exists. Undecidability is a statement about all inputs, including ill-formed
ones; ill-formed inputs are no-instances, as `Problem.NOTES.md` (choice 4) explains.

## The coding `Spec.primcodable`

`Spec.primcodable` is `Primcodable.ofDenumerable` applied to a bijection
`Spec.denumerable : Denumerable Problem.Instance` between inputs and `ℕ`. Every natural number
decodes to an input, and decoding then encoding gives the number back. Both directions are
compiled definitions; `scripts/CheckSpec.lean` checks that they are computable. The
`Primcodable` condition (that `n ↦ encode (decode n)` is primitive recursive) holds trivially for
a bijection, because that function is `n ↦ n + 1`. A bijection alone could still be unnatural,
so the coding is assembled only from Mathlib's standard codings and one explicit structural
coding of queries:

| Component | Type | Coding |
|---|---|---|
| natural numbers (constants, symbols, positions, arities) | `ℕ` | the number itself |
| pairs | `α × β` | `Nat.pair (code a) (code b)` (Mathlib's `Denumerable` for products) |
| lists (schema `Σ`, tuple `a`, projection positions) | `List ℕ` | Mathlib's `Denumerable (List α)`: `[] ↦ 0`, `x :: l ↦ Nat.pair (code x) (code l) + 1` |
| facts `R(t)` | `ℕ × List ℕ` | `Nat.pair R (code t)` |
| database instance `I` | `Finset (ℕ × List ℕ)` | Mathlib's `Denumerable (Finset α)` (`Denumerable.finset`): the element codes, sorted increasingly as `c₀ < c₁ < … < cₖ`, are stored as the list `[c₀, c₁ − c₀ − 1, …, cₖ − cₖ₋₁ − 1]` and coded as a list |
| query `Q` | `Problem.RAExpr` | `Spec.RAExpr.toNat`, below |
| input `⟨Σ, Q, I, a⟩` | `Problem.Instance` | the code of the nested tuple `(Σ, (Q, (I, a)))` (`Spec.instanceEquiv`) |

### Queries

`Spec.RAExpr.toNat` codes the constructor with index `t ∈ {0, …, 7}`, in the order of
declaration, and its arguments paired into `p`, as `8 * p + t`:

| Expression | Code |
|---|---|
| `rel R` | `8 * R` |
| `const c` | `8 * c + 1` |
| `selEq i j q` | `8 * ⟪i, ⟪j, code q⟫⟫ + 2` |
| `selConst i c q` | `8 * ⟪i, ⟪c, code q⟫⟫ + 3` |
| `proj is q` | `8 * ⟪code is, code q⟫ + 4` (`code is` is the list coding) |
| `prod q₁ q₂` | `8 * ⟪code q₁, code q₂⟫ + 5` |
| `union q₁ q₂` | `8 * ⟪code q₁, code q₂⟫ + 6` |
| `diff q₁ q₂` | `8 * ⟪code q₁, code q₂⟫ + 7` |

Here `⟪x, y⟫ = Nat.pair x y`. The inverse `Spec.RAExpr.ofNat` reads the constructor from
`n % 8` and the arguments from `Nat.unpair (n / 8)`, and recurses on smaller numbers. Its
termination is proved. `ofNat_toNat` and `toNat_ofNat` prove that the two maps are mutually
inverse, so they form `Spec.RAExpr.equivNat` and the instance
`Spec.RAExpr.denumerable : Denumerable Problem.RAExpr`. The library codes its first-order
`RawFormula` the same way, as `4 * p + i`.

### Checks that the coding is standard

The following are proved in `Spec.lean`:

- `Spec.RAExpr.primrec_rel`, `primrec_const`, `primrec_selEq`, `primrec_selConst`,
  `primrec_proj`, `primrec_prod`, `primrec_union` and `primrec_diff`: every query constructor
  is primitive recursive for this coding.
- `Spec.primrec_instanceEquiv` and `Spec.primrec_instanceEquiv_symm`: assembling an input from
  `(Σ, (Q, (I, a)))` and taking it apart are primitive recursive. Here the components carry
  Mathlib's instances: `Primcodable` on products and lists, and `Primcodable.ofDenumerable` on
  `Finset` and `RAExpr`.
- `Spec.encode_eq`: the code of an input is, by definition, the code of its tuple of
  components.

These equivalences are not proved in Lean. A structural coding of the same data, such as another
pairing function, another order of components or constructors, or finite sets coded as sorted
lists of element codes, converts to and from this one by primitive recursive maps: structural
recursion, sorting, and taking differences or prefix sums. Such codings therefore have the same
computable predicates, so `MainStatement` does not depend on these choices.

## Choices

1. **A bijective coding.** I chose a `Denumerable` structure rather than an injective coding
   with a partial decoder. Every number then names an input, so no decoder has to reject
   invalid codes. The `Primcodable` condition is immediate, and `Spec.primcodable` is
   Mathlib's `Primcodable.ofDenumerable`.
2. **Finite sets use Mathlib's `Denumerable (Finset α)`, not `Finset.encodable`.** Mathlib has
   two codings of finite sets. `Finset.encodable` is injective but not surjective, and
   `Denumerable.finset` is a bijection. Mathlib's own docstring warns that they differ. I use the
   bijective one, which is also the one that Mathlib's `Primcodable` machinery finds for
   `Finset (ℕ × List ℕ)` (`Primcodable.ofDenumerable`). For this reason the statement of
   `Spec.encode_eq` names the `Primcodable` structure on the tuple type explicitly.
3. **Order of the components.** The input is coded as `(Σ, (Q, (I, a)))`, in the order of the
   fields of `Problem.Instance`. Any other order is primitive recursively equivalent.
4. **Constructor tags.** Queries use the tag `n % 8` and the payload `n / 8`, with constructors
   numbered in declaration order. `rel R` and `const c` carry their number directly, so the
   coding stays a bijection.
5. **No global instance on `Problem.Instance`.** `Spec.primcodable` and `Spec.denumerable` are
   definitions marked `@[instance_reducible]`, not instances, and are passed explicitly, as in
   `MainStatement`. The query coding `Spec.RAExpr.denumerable` is a global instance, because
   Mathlib has no other coding of `Problem.RAExpr` that it could conflict with.
6. **Size is not used.** `Problem.size` plays no role in a computability statement. The code
   of an input can be much larger than `2 ^ Problem.size x`, because each nested `Nat.pair`
   roughly doubles the bit length. This does not matter for decidability.
