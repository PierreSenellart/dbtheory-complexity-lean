# Notes on `Spec.lean`

`Spec.lean` fixes a coding of `Problem.Instance` by natural numbers, `Spec.primcodable`, and
states Theorem 2 of the paper ("the following problem is undecidable: given any Boolean UCQ `Φ_s`
and Boolean CQ `φ_b`, is `Φ_s ≤∀^nt φ_b`?") as

```lean
def MainStatement : Prop := ¬ @ComputablePred Problem.Instance Spec.primcodable Problem.IsYes
```

`ComputablePred` is Mathlib's notion: a predicate on a `Primcodable` type is computable when some
computable function `Instance → Bool` decides it. This is the vocabulary the library uses for
its own undecidability results, e.g. `Cslib.Logic.FO.RawFormula.not_computablePred_finSat`
(Trakhtenbrot) and the Post correspondence problem. Undecidability means that no partial
recursive function, acting on the codes, decides `Problem.IsYes`.

## The coding

The coding is assembled with `Primcodable.ofEquiv` from explicit equivalences with types that
already have Mathlib's standard `Primcodable` instances (`ℕ`, `Bool`, `⊕`, `×`, `List`). The
library codes its own instance types this way, e.g. `Domino` and `MInstance` in
`CslibFrontier/Computability/PostCorrespondence/Basic.lean`.

| Type | Equivalence | Coded as |
|---|---|---|
| `Problem.Term` | `Spec.termEquiv` | `ℕ ⊕ (ℕ ⊕ Bool)`: `var x ↦ inl x`, `cnst c ↦ inr (inl c)`, `mars ↦ inr (inr true)`, `venus ↦ inr (inr false)` |
| `Problem.Atom` | `Spec.atomEquiv` | `ℕ × List Term`: `⟨rel, args⟩ ↦ (rel, args)` |
| `Problem.CQ` = `List Atom` | (none; it is an `abbrev`) | Mathlib's coding of lists |
| `Problem.UCQ` = `List CQ` | (none; it is an `abbrev`) | Mathlib's coding of lists |
| `Problem.Instance` | `Spec.instanceEquiv` | `UCQ × CQ`: `⟨small, big⟩ ↦ (small, big)` |

Spelled out, Mathlib's base codings are:
- `ℕ` is coded by itself;
- `Bool` by `false ↦ 0` and `true ↦ 1`;
- `inl a ↦ 2·code(a)` and `inr b ↦ 2·code(b)+1`;
- `(a, b) ↦ Nat.pair (code a) (code b)`;
- `[] ↦ 0` and `a :: l ↦ Nat.pair (code a) (code l) + 1`.

Decoding goes the other way. A number that does not decode to a valid code decodes to `none`.

### Choices

1. **Primcodable via equivalences, not `Denumerable`.** The coding need not be a bijection with
   `ℕ`. `Primcodable` only requires an injective encoding whose decoding is primitive recursive
   on codes, and `ofEquiv` gives exactly that. Since every base coding is Mathlib's standard one,
   the operations on instances one would expect to be primitive recursive are so. `Spec.lean`
   proves this for the constructors and projections of instances (`primrec_mk`,
   `primrec_small`, `primrec_big`) and for the constructors of atoms and terms
   (`primrec_atom_mk`, `primrec_var`, `primrec_cnst`).
2. **Terms.** The four constructors map to a nested sum. `ℕ ⊕ (ℕ ⊕ Bool)` is one of several
   equivalent choices; for example, `ℕ ⊕ ℕ ⊕ Unit ⊕ Unit` would also do. Any two such choices
   are interconvertible by primitive recursive functions, so the choice cannot affect
   `ComputablePred`.
3. **No well-formedness filtering in the coding.** Every element of `Problem.Instance` has a code,
   including ill-formed ones: empty `Φ_s`, or a relation symbol used with two different arities.
   This matches `Problem.lean`, where such inputs are elements of `Instance` and `IsYes` makes
   them no-instances (Problem.NOTES.md, choices 2 and 8). Both conditions are decidable
   syntactic checks on codes, so they do not affect the decidability of `IsYes`.
4. **Lists, not multisets.** UCQs and CQs are coded as lists, in the order given, because that
   is how `Problem.lean` represents them. Reordering or repeating atoms or disjuncts changes the
   code, but `IsYes` does not depend on the order (Problem.NOTES.md, choice 8).
5. **Computability of the coding.** The equivalences are given by pattern matching and structure
   projections, so `Encodable.encode` and `Encodable.decode` for `Spec.primcodable` compile to
   executable code (checked by `scripts/CheckSpec.lean`). `decode_encode` records that decoding
   inverts encoding.
6. **Reducibility.** `Spec.primcodable` is a `def`, not a global `instance`, because
   `MainStatement` names it explicitly. It is marked `@[instance_reducible]`, as Lean recommends
   for definitions of class type. It is enabled as a local instance only inside `Spec.lean`, for
   the auxiliary lemmas. `Spec.primcodableTerm` and `Spec.primcodableAtom` are instances in the
   `Spec` namespace and are used to build it.
7. **Imports.** `Spec.lean` imports only `Problem` (hence Mathlib). The notions involved
   (`Primcodable`, `ComputablePred`, `Primcodable.ofEquiv`) are Mathlib's, and the library uses
   the same notions for its undecidability results.

## Statement

`MainStatement` is the requested definition verbatim. It is neither proved nor assumed anywhere.
Every other declaration in `Spec.lean` is proved in full, and the only axioms used are `propext`,
`Classical.choice` and `Quot.sound`.
