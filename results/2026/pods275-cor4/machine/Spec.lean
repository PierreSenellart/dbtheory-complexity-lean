import Problem

/-!
# The statement of Corollary 4

Marcinkowski, Ostropolski-Nalewaja, *Bag Semantics Query Containment:
The CQ vs. UCQ Case and Other Stories*, Corollary 4: the problem
"Given any Boolean CQs `φ_s` and `φ_b`. Is `(φ_s ∨ φ_s) ≤^nt_∀ φ_b`?" is undecidable.

Instances are coded as natural numbers by transporting Mathlib's standard `Primcodable`
instances on sums, products, lists and `ℕ` along explicit equivalences:

* `Term ≃ ℕ ⊕ ℕ ⊕ Bool`: `var x ↦ inl x`, `const c ↦ inr (inl c)`,
  `mars ↦ inr (inr false)`, `venus ↦ inr (inr true)`;
* `Atom ≃ ℕ × List Term`: `⟨R, args⟩ ↦ (R, args)`;
* `CQ = List Atom`, with Mathlib's list coding;
* `Instance ≃ CQ × CQ`: `⟨φ_s, φ_b⟩ ↦ (φ_s, φ_b)`.

Decidability is then Mathlib's `ComputablePred` with respect to this coding.
-/

namespace Spec

open Problem

/-- Terms as a sum: variables, ordinary constants, and the two distinguished constants
(`false` for ♂, `true` for ♀). -/
def termEquiv : Term ≃ ℕ ⊕ ℕ ⊕ Bool where
  toFun
    | .var x => .inl x
    | .const c => .inr (.inl c)
    | .mars => .inr (.inr false)
    | .venus => .inr (.inr true)
  invFun
    | .inl x => .var x
    | .inr (.inl c) => .const c
    | .inr (.inr false) => .mars
    | .inr (.inr true) => .venus
  left_inv t := by cases t <;> rfl
  right_inv s := by rcases s with x | c | _ | _ <;> rfl

/-- The coding of terms, transported along `termEquiv`. -/
instance primcodableTerm : Primcodable Term := Primcodable.ofEquiv _ termEquiv

/-- Atoms as pairs (relation symbol, argument list). -/
def atomEquiv : Atom ≃ ℕ × List Term where
  toFun a := (a.rel, a.args)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coding of atoms, transported along `atomEquiv`. -/
instance primcodableAtom : Primcodable Atom := Primcodable.ofEquiv _ atomEquiv

/-- Instances as pairs of CQs `(φ_s, φ_b)`. -/
def instanceEquiv : Instance ≃ CQ × CQ where
  toFun I := (I.phiS, I.phiB)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coding of instances as natural numbers: the code of the pair `(φ_s, φ_b)`, each CQ
coded as a list of atoms. -/
@[instance_reducible]
def primcodable : Primcodable Instance := Primcodable.ofEquiv _ instanceEquiv

end Spec

/-- Corollary 4: the problem "given Boolean CQs `φ_s`, `φ_b`, does `(φ_s ∨ φ_s) ≤^nt_∀ φ_b`
hold?" is undecidable. -/
def MainStatement : Prop := ¬ @ComputablePred Problem.Instance Spec.primcodable Problem.IsYes
