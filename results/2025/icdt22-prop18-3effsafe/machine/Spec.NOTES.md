# Notes on `Spec.lean`

`Spec.lean` states Proposition 18, item 3, for effective safety (Guagliardo et al., *Queries
with External Predicates*). It says that the set of yes-instances `Problem.IsYes` is not a
computable predicate:

    def MainStatement : Prop := ¬ @ComputablePred Problem.Instance Spec.primcodable Problem.IsYes

`ComputablePred` is Mathlib's notion of decidability, the one the library uses for its own
undecidability results (e.g. Post correspondence, Wang tiles, Trakhtenbrot). A predicate is
computable when its `Bool`-valued decision function is `Computable` with respect to the
`Primcodable` coding of its domain. `MainStatement` is stated only. It is neither proved nor
assumed.

## The coding `Spec.primcodable`

The coding is a **bijection** `Problem.Instance ≃ ℕ`, packaged as a `Denumerable` instance.
`Spec.primcodable` is `Primcodable.ofDenumerable`, the standard `Primcodable` structure of a
denumerable type. Because the coding is a bijection, decoding followed by encoding is the
identity on `ℕ`. Every natural number codes exactly one instance, and no number is invalid.

This follows the library's coding of raw first-order formulas,
`Cslib.Logic.FO.RawFormula.toNat` / `ofNat` (`CslibFrontier/Logics/FirstOrder/Raw/Basic.lean`).

The coding is built in layers, using Mathlib's `Denumerable` instances for `ℕ`, products,
`List` and `Finset`.

| Type | Coding |
|---|---|
| `ℕ` (values, arities, indices) | the identity |
| `List ℕ` (tuples, projection lists, database schema) | Mathlib's list coding: `[] ↦ 0`, `a :: l ↦ Nat.pair a (code l) + 1` |
| `Finset ℕ` (sets `I`, `O` of positions) | Mathlib's `Denumerable (Finset ℕ)`: a bijection through the sorted list of elements, stored as successive differences |
| `AccessPattern` | the pair `(I, O)`, through `Spec.AccessPattern.equivProd`, coded with `Nat.pair` |
| `ExtPred` | the pair `(arity, patterns)`, through `Spec.ExtPred.equivProd` |
| `List ExtPred`, `List AccessPattern` | Mathlib's list coding over the element coding |
| `Expr` | the explicit bijection `Spec.Expr.toNat` / `Spec.Expr.ofNat` (below) |
| `Instance` | the triple `(dbSchema, accSchema, expr)`, through `Spec.Instance.equivProd`, coded as `Nat.pair (code dbSchema) (Nat.pair (code accSchema) (code expr))` |

### Expressions

Each constructor of `Problem.Expr` gets an index `k`. The constructor's arguments form a
payload, coded by a number `p`. The expression's code is `8 * p + k`.

| `k` | Constructor | Payload `p` |
|---|---|---|
| 0 | `rel r` | `r` |
| 1 | `ext l` | `l` |
| 2 | `const a` | `encode a` (list coding) |
| 3 | `union e₁ e₂` | `Nat.pair (code e₁) (code e₂)` |
| 4 | `diff e₁ e₂` | `Nat.pair (code e₁) (code e₂)` |
| 5 | `prod e₁ e₂` | `Nat.pair (code e₁) (code e₂)` |
| 6 | `sel i j e` | `Nat.pair i (Nat.pair j (code e))` |
| 7 | `proj s e` | `Nat.pair (encode s) (code e)` |

Decoding `Spec.Expr.ofNat n` reads `k = n % 8` and `p = n / 8`, then unpairs `p`. It is defined
by well-founded recursion on `n`. A recursive call is made only when `k ≥ 3`. In that case every
sub-code is at most `p = n / 8 < n`.

Two theorems show that the two maps are mutually inverse:
- `Spec.Expr.ofNat_toNat`, by structural induction;
- `Spec.Expr.toNat_ofNat`, by strong induction on `n`.

## Choices

1. **Bijective coding.** We chose a bijection over an injective coding with invalid codes.
   With a bijection, the `Primcodable` condition (that `encode ∘ decode` is primitive recursive)
   holds trivially. It also means there are no ill-formed codes that would need an arbitrary
   yes/no convention.
2. **Ill-formed instances are still instances.** The coding covers *all* values of
   `Problem.Instance`. These include instances with ill-formed access schemas or expressions.
   As `Problem.NOTES.md` explains, `Problem.IsYes` classifies those as no-instances. The coding
   does not filter them out.
3. **Mathlib's codings for the leaves.** For lists, finite sets and pairs we use Mathlib's
   codings rather than writing our own. For `Finset ℕ` this means the `Denumerable` instance
   (a bijection), not the injective `Finset.encodable` coding. The instance is picked up
   through `Denumerable.ofEquiv` on `Finset ℕ × Finset ℕ`.
4. **Structures as tuples.** Each structure (`AccessPattern`, `ExtPred`, `Instance`) is
   transported along the obvious equivalence with the product of its fields, in declaration
   order.
5. **Constructor order.** The indices `0 … 7` follow the order of the constructors in the
   declaration of `Problem.Expr`.
6. **Computability.** `Spec.Expr.toNat`, `Spec.Expr.ofNat` and all the instances are ordinary
   compiled (computable) definitions. `scripts/CheckSpec.lean` compiles encoding and decoding
   functions built from `Spec.primcodable`. For example, `#eval` of `Spec.Expr.toNat ∘
   Spec.Expr.ofNat` on `0 … 39` returns `0 … 39`.
7. **Scoping.** The `Denumerable` instances are declared in the namespace `Spec`. They are
   global instances, but they are the only such instances for these types, so nothing
   conflicts with them. `Spec.primcodable` itself is a definition (marked
   `@[instance_reducible]`), not an instance. `MainStatement` passes it explicitly.
8. **Axioms.** `MainStatement` and `Spec.primcodable` depend only on `propext`,
   `Classical.choice` and `Quot.sound`. There is no `sorry` and there are no new axioms.
