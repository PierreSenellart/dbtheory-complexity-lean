import Proof.CQ3.Problem

/-!
# Statement of Theorem 5 of Gogacz–Marcinkowski (PODS 2016): CQfDP.3 is undecidable

The instances of CQfDP.3 (`CQ3.Instance`) are coded as natural numbers through Mathlib's
`Primcodable` structure. Each syntactic type of `CQ3` is put in bijection with a type built
from `ℕ`, `⊕`, `×` and `List`, and receives the coding transported along this bijection
(`Primcodable.ofEquiv`), layer by layer:

* `Term ≃ ℕ ⊕ ℕ` (`var x ↦ inl x`, `const c ↦ inr c`);
* `Atom ≃ ℕ × List Term` (predicate index, arguments);
* `CQ ≃ List ℕ × List Atom` (free variables, body);
* `Signature ≃ List ℕ × ℕ` (arities, number of constants);
* `Instance ≃ Signature × (List CQ × CQ)` (signature, views, query).

The codings of `ℕ`, `⊕`, `×` and `List` are Mathlib's standard ones (identity on `ℕ`,
`Nat.pair` for products, `2n`/`2n+1` for sums, iterated pairing for lists).
-/

namespace CQ3Spec

open CQ3

/-! ## Bijections with standard types -/

/-- Terms as a sum: `var x ↦ inl x`, `const c ↦ inr c`. -/
def termEquiv : Term ≃ ℕ ⊕ ℕ where
  toFun
    | .var x => .inl x
    | .const c => .inr c
  invFun
    | .inl x => .var x
    | .inr c => .const c
  left_inv t := by cases t <;> rfl
  right_inv s := by cases s <;> rfl

/-- Atoms as pairs (predicate index, list of arguments). -/
def atomEquiv : Atom ≃ ℕ × List Term where
  toFun a := (a.rel, a.args)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Conjunctive queries as pairs (list of free variables, list of body atoms). -/
def cqEquiv : CQ ≃ List ℕ × List Atom where
  toFun q := (q.free, q.body)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Signatures as pairs (list of arities, number of constants). -/
def signatureEquiv : Signature ≃ List ℕ × ℕ where
  toFun σ := (σ.arities, σ.numConsts)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Instances as triples (signature, list of views, query). -/
def instanceEquiv : Instance ≃ Signature × (List CQ × CQ) where
  toFun I := (I.sig, (I.views, I.query))
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ## The codings -/

/-- Coding of terms, transported from `ℕ ⊕ ℕ`. -/
@[instance_reducible] def primcodableTerm : Primcodable Term := Primcodable.ofEquiv _ termEquiv

attribute [local instance] primcodableTerm

/-- Coding of atoms, transported from `ℕ × List Term`. -/
@[instance_reducible] def primcodableAtom : Primcodable Atom := Primcodable.ofEquiv _ atomEquiv

attribute [local instance] primcodableAtom

/-- Coding of conjunctive queries, transported from `List ℕ × List Atom`. -/
@[instance_reducible] def primcodableCQ : Primcodable CQ := Primcodable.ofEquiv _ cqEquiv

attribute [local instance] primcodableCQ

/-- Coding of signatures, transported from `List ℕ × ℕ`. -/
@[instance_reducible] def primcodableSignature : Primcodable Signature := Primcodable.ofEquiv _ signatureEquiv

attribute [local instance] primcodableSignature

/-- Coding of the instances of CQfDP.3, transported from `Signature × (List CQ × CQ)`. -/
@[instance_reducible] def primcodable : Primcodable Instance := Primcodable.ofEquiv _ instanceEquiv

/-! ## Basic properties of the coding -/

attribute [local instance] primcodable

/-- Decoding inverts encoding. -/
theorem decode_encode (I : Instance) : Encodable.decode (Encodable.encode I) = some I :=
  Encodable.encodek I

/-- The coding is injective. -/
theorem encode_injective : Function.Injective (Encodable.encode : Instance → ℕ) :=
  Encodable.encode_injective

/-- The bijection of instances with `Signature × (List CQ × CQ)` is primitive recursive in both
directions for these codings. -/
theorem primrec_instanceEquiv : Primrec instanceEquiv ∧ Primrec instanceEquiv.symm :=
  ⟨Primrec.of_equiv, Primrec.of_equiv_symm⟩

end CQ3Spec

/-- Theorem 5 of Gogacz–Marcinkowski (PODS 2016): CQfDP.3 is undecidable, i.e. the set of
yes-instances `CQ3.IsYes` is not a computable predicate for the coding `CQ3Spec.primcodable`. -/
def CQ3MainStatement : Prop := ¬ @ComputablePred CQ3.Instance CQ3Spec.primcodable CQ3.IsYes
