# Notes on `Spec.lean`

## The statement

```lean
def MainStatement : Prop := ¬ @ComputablePred Problem.Instance Spec.primcodable Problem.IsYes
```

This is Theorem 1 of the paper ("CQfDP is undecidable"), stated in the sense in which Mathlib
and cslib-frontier state undecidability results. For example, `ComputablePred.halting_problem`
and the library's Wang tiling and Trakhtenbrot results all use this form. Under the coding
`Spec.primcodable` of instances as natural numbers, no partial recursive function decides the
set of yes-instances `Problem.IsYes`. `Problem.IsYes` covers well-formedness of the queries and
finite determinacy (see `Problem.NOTES.md`).

## The coding

`Spec.primcodable : Primcodable Problem.Instance` is built in layers, the same way the library
codes `WangTile` and `SeededInstance` (`Primcodable.ofEquiv` through a product type). Each
datatype of `Problem.lean` is put in bijection with a type built from `ℕ`, `⊕`, `×` and
`List`, and Mathlib's standard codings of those types are carried across the bijection:

| Type | Equivalence | Target |
|---|---|---|
| `Term` | `termEquiv`: `var x ↦ inl x`, `const c ↦ inr c` | `ℕ ⊕ ℕ` |
| `Atom` | `atomEquiv`: `a ↦ (a.rel, a.args)` | `ℕ × List Term` |
| `CQ` | `cqEquiv`: `q ↦ (q.free, q.atoms)` | `List ℕ × List Atom` |
| `Signature` | `signatureEquiv`: `σ ↦ (σ.arities, σ.constants)` | `List ℕ × List ℕ` |
| `Instance` | `instanceEquiv`: `I ↦ (I.sig, (I.views, I.query))` | `Signature × (List CQ × CQ)` |

Mathlib's codings of the targets are as follows. `ℕ` codes itself. A sum is coded by parity:
`inl a ↦ 2·code a` and `inr b ↦ 2·code b + 1`. A pair is coded by `Nat.pair` of the two
codes. A list is coded by `Denumerable` for lists: `[] ↦ 0`, and `a :: l ↦ Nat.pair (code a)
(code l) + 1`. So the code of an instance is
`Nat.pair (code sig) (Nat.pair (code views) (code query))` (`Spec.encode_eq`, proved by `rfl`).

### Choices

1. **`Denumerable` at every layer.** Each layer is coded with `Denumerable.ofEquiv` rather than
   only `Encodable`/`Primcodable.ofEquiv`. All target types are `Denumerable`, so every
   natural number is the code of exactly one instance (`Spec.encode_bijective`). No number is
   left without a decoding, so there are no junk codes whose treatment would need a
   convention. `Spec.primcodable` is `Primcodable.ofDenumerable` of the resulting
   `Denumerable Instance`. As a `Primcodable` structure, it has the same `encode`/`decode`
   as the `Primcodable.ofEquiv` chain the library uses. This is why Mathlib's lemmas
   `Primrec.of_equiv` and `Primrec.of_equiv_symm` apply to it directly.
2. **Field order.** Each structure is coded as the tuple of its fields in declaration order.
   Constructors of `Term` go in declaration order: `var` on the left and `const` on the right.
3. **No global instances.** The intermediate codings (`termDenumerable`, …,
   `instanceDenumerable`) and `primcodable` are plain `def`s, marked `@[instance_reducible]`
   and used as `local instance`s inside `Spec.lean`. Importing `Spec` installs no instance on
   the types of `Problem.lean`, so `MainStatement` names its coding explicitly.
4. **Computability.** All the equivalences and codings are computable definitions. The
   encoder and decoder compile, which `scripts/CheckSpec.lean` checks.
5. **Imports.** `Spec.lean` imports only `Problem`, which already imports all of Mathlib. The
   statement uses Mathlib's `ComputablePred`, the same notion the library uses for its
   undecidability results. No other library definitions are needed.

## Sanity properties of the coding (proved in `Spec.lean`)

- `Spec.decode_encode`: decoding inverts encoding.
- `Spec.encode_bijective`: the code map `Instance → ℕ` is a bijection.
- `Spec.encode_eq`: the code of `I` is Mathlib's code of `(I.sig, I.views, I.query)`.
- Every field projection and every constructor of `Instance`, `Signature`, `CQ`, `Atom` and
  `Term` is primitive recursive with respect to these codings. The lemmas are
  `primrec_instance_sig`, `primrec_instance_views`, `primrec_instance_query`,
  `primrec_instance_mk`, `primrec_signature_*`, `primrec_cq_*`, `primrec_atom_*`,
  `primrec_term_var`, `primrec_term_const` and `primrec_termEquiv`.

  So the coding is a standard, effective representation of the input as data. It is the usual
  Gödel numbering of the abstract syntax tree of an instance. It hides no information and
  makes no hard question easy: from a code, a primitive recursive function recovers every
  component, and the reverse also holds.

`MainStatement` is stated, not proved, and it is not assumed anywhere.
