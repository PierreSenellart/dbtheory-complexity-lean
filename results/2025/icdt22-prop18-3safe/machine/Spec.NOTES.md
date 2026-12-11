# Notes on `Spec.lean`

`Spec.lean` gives a coding `Spec.primcodable : Primcodable Problem.Instance` and states

```lean
def MainStatement : Prop := ¬ @ComputablePred Problem.Instance Spec.primcodable Problem.IsYes
```

This is Proposition 18, item 3, for safety: no computable function decides, from the code of
an instance (database schema, access schema, RA expression), whether the instance is a
well-formed safe expression. This is the same form as undecidability results in Mathlib
(`ComputablePred.halting_problem`) and in the library (for example,
`not_computablePred_finSat` and the PCP and Wang tile results): `¬ ComputablePred p` for a
`Primcodable` structure on the instance type. `MainStatement` is neither proved nor assumed.

## The coding

The coding is a **bijection** between `Problem.Instance` and `ℕ` (a `Denumerable` instance).
The `Primcodable` structure is `Primcodable.ofDenumerable`, the one Mathlib uses for every
denumerable type. Every natural number therefore decodes to an instance, and
`encode (decode n) = n`. Encoding and decoding are computable definitions; the check script
compiles both.

### Expressions (`Spec.Expr.toNat`, `Spec.Expr.ofNat`)

An expression whose outermost constructor has index `i < 8` and whose arguments have code `p`
gets the code `8 * p + i`:

| constructor | index `i` | argument code `p` |
|---|---|---|
| `db R` | 0 | `R` |
| `ext L` | 1 | `L` |
| `const α` | 2 | `encode α` (Mathlib's coding of `List ℕ`) |
| `union e₁ e₂` | 3 | `Nat.pair (toNat e₁) (toNat e₂)` |
| `diff e₁ e₂` | 4 | `Nat.pair (toNat e₁) (toNat e₂)` |
| `prod e₁ e₂` | 5 | `Nat.pair (toNat e₁) (toNat e₂)` |
| `select i j e` | 6 | `Nat.pair (Nat.pair i j) (toNat e)` |
| `proj s e` | 7 | `Nat.pair (encode s) (toNat e)` (`s : List ℕ` coded by Mathlib) |

`ofNat` reads the constructor from `n % 8` and the arguments from `n / 8` with
`Nat.unpair`, and calls itself on the codes of the subexpressions. Those codes are smaller than
`n`, so `ofNat` is defined by well-founded recursion on `n`. `ofNat_toNat` and `toNat_ofNat`
prove that the two maps are inverse to each other, and `Spec.denumerableExpr` is the resulting
`Denumerable` instance. The construction follows the library's coding of
`Cslib.Logic.FO.RawFormula`, which also uses `Nat.pair` and a constructor index modulo the
number of constructors.

### Instances (`Spec.Instance.equivProd`, `Spec.denumerableInstance`)

An instance is sent to the triple `(dbSchema, accessSchema, expr)` of type
`List ℕ × List (ℕ × Finset AccessPattern) × Expr`, where `AccessPattern = Finset ℕ × Finset ℕ`.
That triple is coded with Mathlib's `Denumerable` instances:

* products: `Denumerable.prod`, i.e. `Nat.pair` of the codes of the components;
* lists: `Denumerable.denumerableList`;
* `ℕ`: the identity;
* finite sets: `Denumerable.finset`. A finite set is coded by sorting the codes of its elements
  increasingly and taking the list of their successive differences minus one. This is a
  bijection between `Finset α` and `ℕ` when `α` is denumerable. It applies to `Finset ℕ` (the
  sets `I`, `O` of positions) and to `Finset AccessPattern` (the set `E(L)` of access
  patterns, where each pattern is first coded as a pair of finite sets);
* expressions: `Spec.denumerableExpr` above.

## Choices

1. **A bijective coding.** A `Denumerable` coding gives `Primcodable` directly, with no
   proof obligation about which codes are valid. It also leaves no junk codes: every number is
   an instance. The paper fixes no coding. Any two reasonable codings are computably
   equivalent, so the choice does not change which predicates are computable.
2. **Finite sets via `Denumerable.finset`, not `Finset.encodable`.** Mathlib has two codings of
   finite sets. `Finset.encodable` goes through multisets and is not surjective, and Mathlib
   has no `Primcodable (Finset α)` instance built on it. `Denumerable.finset` is a bijection and
   is computable. It is used explicitly through the `Denumerable` instances: only `Denumerable`
   instances are combined, so the `Encodable` structure of every component comes from its
   `Denumerable` instance.
3. **Expressions coded by constructor index and `Nat.pair`.** This is the standard Gödel
   numbering of terms. Names, positions and constant values are natural numbers and are coded
   by themselves. Lists of numbers (`const α`, the position list `s` of a projection) use
   Mathlib's list coding.
4. **Order of the components of an instance.** The triple is `(dbSchema, accessSchema, expr)`,
   the order of the fields of `Problem.Instance`. Each entry of the access schema keeps the
   order of `Problem.Instance`: an arity, then a set of patterns `(I, O)`.
5. **Ill-formed instances are coded too.** The coding covers all of `Problem.Instance`,
   including ill-formed inputs (unknown predicate names, arity mismatches, positions out of
   range, access patterns of the wrong arity). As `Problem.NOTES.md` specifies, these are
   no-instances of `Problem.IsYes`. Because the codes are a bijection with `ℕ`, a decision
   procedure has to handle every code, and so it has to reject every ill-formed one.
6. **Instances.** `Spec.denumerableExpr`, `Spec.denumerableInstance` and `Spec.primcodable`
   are declared as instances. `Problem.Expr` and `Problem.Instance` have no other `Encodable` or
   `Primcodable` instance, so these declarations create no diamonds.

## Sanity lemmas

`Spec.lean` also proves that, for this coding, the constructors of expressions are primitive
recursive: `primrec_db`, `primrec_ext`, `primrec_const`, `primrec₂_union`, `primrec₂_diff`,
`primrec₂_prod`, `primrec_select` and `primrec₂_proj`. It proves the same for the equivalence of
instances with triples in both directions (`primrec_equivProd`, `primrec_equivProd_symm`) and
for the three fields of an instance (`primrec_dbSchema`, `primrec_accessSchema`,
`primrec_expr`). Building and taking apart instances is therefore primitive recursive for this
coding. These lemmas use only the standard axioms.

Outside the project, a test file that is not part of the build evaluated the coding. It checked
that `decode (encode x) = some x` for a sample instance and that
`encode (decode n) = some n` for all `n < 2000`.
