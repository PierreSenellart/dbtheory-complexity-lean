# Notes on `Spec.lean`

`Spec.lean` states Theorem 3 of Marcinkowski & Ostropolski-Nalewaja: for every rational
ε > 0, it is undecidable whether `(1 + ε) · βs ≤∀^nt βb` for two given Boolean CQs. It states
the theorem as

```lean
def MainStatement : Prop :=
  ∀ q, ¬ @ComputablePred Problem.Instance Spec.primcodable (Problem.IsYes q)
```

`ComputablePred` is Mathlib's notion of a decidable predicate: some total computable
function `Instance → Bool` decides it, where computability is taken with respect to the
coding of instances as natural numbers given by `Spec.primcodable`. The library states its
undecidability results in the same way (Post correspondence, Wang tiles, Trakhtenbrot).
`MainStatement` is only stated here, not proved.

## The coding

The coding is built the same way as the library's codings of PCP and Wang tile instances.
Each type of `Problem.lean` is matched with a type that Mathlib already codes, by an
explicit equivalence, and `Primcodable.ofEquiv` transports the coding along it. Mathlib
supplies the codings it builds on: `ℕ` as itself, `Bool`, `Sum` and `Prod` through
`Nat.pair`/`Nat.bit`, and `List` through its standard bijection between lists and ℕ.

| Type | Equivalence | Images |
|---|---|---|
| `Const` | `constEquiv : Const ≃ Bool ⊕ ℕ` | `venus ↦ inl false`, `mars ↦ inl true`, `named c ↦ inr c` |
| `Term` | `termEquiv : Term ≃ ℕ ⊕ Const` | `var x ↦ inl x`, `const c ↦ inr c` |
| `Atom` | `atomEquiv : Atom ≃ ℕ × List Term` | `⟨R, args⟩ ↦ (R, args)` |
| `Instance` | `instanceEquiv : Instance ≃ CQ × CQ` (`CQ = List Atom`) | `⟨βs, βb⟩ ↦ (βs, βb)` |

The instances `primcodableConst`, `primcodableTerm` and `primcodableAtom` are intermediate
codings. `Spec.primcodable` is the one the statement uses.

All of these definitions are computable. The check compiles `encode` and `decode` for
`Spec.primcodable`. An `#eval` test confirmed that `decode (encode I) = some I` on a sample
instance. Every natural number decodes to an instance, because each equivalence is a
bijection onto a type that Mathlib codes surjectively.

## Choices

1. **Transport by equivalences, not a hand-written Gödel numbering.** With
   `Primcodable.ofEquiv`, the coding is primitive recursive by construction, and it is
   Mathlib's standard coding of the corresponding sum/product/list type. Every natural
   number is the code of exactly one instance. So the choice of coding hides no
   computational power, and it adds no restriction.
2. **Constants as `Bool ⊕ ℕ`.** ♀ and ♂ are the two values of `Bool`, kept apart from the
   named constants as in `Problem.Const`. Any other primitive-recursively equivalent choice,
   such as `Option (Option ℕ)`, would give the same notion of computability.
3. **Order of components.** Each component is coded in the order in which it is declared:
   relation name before arguments, `βs` before `βb`.
4. **Ill-formed inputs are coded.** The arity condition `WellFormed` is part of `IsYes`, not
   of the `Instance` type. So the coding covers every pair of lists of atoms, including
   inputs that use one relation symbol with several arities. Those inputs are no-instances
   (`Problem.NOTES.md`, choice 2).
5. **ε is not coded.** ε is the fixed part (`Problem.Param`). `MainStatement` quantifies over
   it outside `ComputablePred`, so for each ε there is a separate decision problem on
   `Instance`.
6. **Sanity lemmas.** `Spec.lean` also proves that, for this coding, the constructors and
   projections are primitive recursive: `Const.named`, ♀ and ♂, `Term.var`, `Term.const`,
   `Atom.mk`, `Atom.rel`, `Atom.args`, `Instance.mk`, `Instance.βs` and `Instance.βb`. It
   also proves that `encode I = Nat.pair (encode I.βs) (encode I.βb)`, by `rfl`. These lemmas
   describe the coding. `MainStatement` does not use them.
