# Notes on Spec.lean

Result: Corollary 4 of Marcinkowski, Ostropolski-Nalewaja, *Bag Semantics Query Containment:
The CQ vs. UCQ Case and Other Stories*: "Given any Boolean CQs φ_s and φ_b. Is
(φ_s ∨ φ_s) ≤^nt_∀ φ_b? is undecidable". The decision problem is `Problem.IsYes` on
`Problem.Instance` (see Problem.NOTES.md).

## The statement

    def MainStatement : Prop := ¬ @ComputablePred Problem.Instance Spec.primcodable Problem.IsYes

"Undecidable" is read as Mathlib's `ComputablePred`, the notion that Mathlib and
cslib-frontier use for undecidability (for example `ComputablePred.halting_problem`, and in the
library `not_computablePred_solvable_bool` for PCP and `not_computablePred_finSat` for
Trakhtenbrot's theorem). `ComputablePred p` means that some `f : Instance → Bool` with
`p x ↔ f x = true` is computable, i.e. partial recursive on the codes of the instances.
`MainStatement` says that no such decider exists.

## The coding `Spec.primcodable`

The coding is built only from Mathlib's standard `Primcodable` instances on `ℕ`, `Bool`, sums
(`⊕`), products (`×`) and lists. It is transported along explicit equivalences with
`Primcodable.ofEquiv`, as the library does for its own PCP instances
(`Domino.equivProd`, `MInstance.equivProd`):

| Type | Equivalence | Target |
|---|---|---|
| `Term` | `Spec.termEquiv`: `var x ↦ inl x`, `const c ↦ inr (inl c)`, `mars ↦ inr (inr false)`, `venus ↦ inr (inr true)` | `ℕ ⊕ ℕ ⊕ Bool` |
| `Atom` | `Spec.atomEquiv`: `⟨R, args⟩ ↦ (R, args)` | `ℕ × List Term` |
| `CQ` | (it is `List Atom`, an `abbrev`) | Mathlib's list coding |
| `Instance` | `Spec.instanceEquiv`: `⟨φ_s, φ_b⟩ ↦ (φ_s, φ_b)` | `CQ × CQ` |

So the code of an instance is `Nat.pair (code φ_s) (code φ_b)`. A list has Mathlib's list code,
an atom's code is `Nat.pair R (code args)`, and a term's code is Mathlib's code for the sum
`ℕ ⊕ ℕ ⊕ Bool`, which interleaves the summands by parity.

Choices made:

- **Explicit equivalences, not derived handlers.** Mathlib has no `deriving Primcodable`. The
  equivalences are written by hand, and the round-trip proofs are by `rfl` or by case analysis.
  This keeps the coding fully computable: encoding and decoding compile, as
  `scripts/CheckSpec.lean` checks.
- **Every natural number decodes to an instance.** Each step is an equivalence onto a type whose
  Mathlib coding is onto `ℕ`, so the coding of `Instance` is a bijection with `ℕ`. There are no
  ill-formed codes, which matches Problem.NOTES.md: every pair of queries is a well-formed
  instance.
- **The two distinguished constants** ♂ and ♀ are coded as the two values of `Bool` (`false`
  for ♂, `true` for ♀), in the third summand. They stay separate from the ordinary constants
  `const c`.
- **Instances for `Term` and `Atom`.** These are declared as instances
  (`Spec.primcodableTerm`, `Spec.primcodableAtom`) so that Mathlib's list and product instances
  can be used on them. The instance coding is the plain definition `Spec.primcodable`, named in
  `MainStatement` with `@`, so no global instance on `Problem.Instance` is introduced. It is
  marked `@[instance_reducible]`, as recommended for definitions of class type.
- **Robustness.** Whether a predicate is `ComputablePred` does not change under any coding that
  is computably equivalent to this one. This includes any other natural Gödel numbering of the
  syntax, so this particular choice of pairing does not affect the meaning of the statement.
- **Size.** `Problem.size` is not used, since undecidability involves no resource bound.

## Checks

`scripts/check.sh` prints CHECK PASSED. The only axioms used are `propext`,
`Classical.choice` and `Quot.sound` (they come from `Problem.IsYes`, which uses `Nat.card`, and
from Mathlib). As a sanity check outside the project files, compiled evaluation confirmed that
`decode (encode I) = some I` on a sample instance that uses every kind of term.
