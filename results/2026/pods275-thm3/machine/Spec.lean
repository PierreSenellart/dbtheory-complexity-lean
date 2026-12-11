import Problem

/-!
# Statement of Theorem 3 (Marcinkowski, Ostropolski-Nalewaja)

The instances of `Problem` (pairs of Boolean CQs) are coded as natural numbers through a
`Primcodable` instance, built from Mathlib's codings of `ℕ`, `Bool`, sums, products and lists
by explicit equivalences:

* `Const ≃ Bool ⊕ ℕ`: `venus ↦ inl false`, `mars ↦ inl true`, `named c ↦ inr c`;
* `Term ≃ ℕ ⊕ Const`: `var x ↦ inl x`, `const c ↦ inr c`;
* `Atom ≃ ℕ × List Term`: `⟨R, args⟩ ↦ (R, args)`;
* `Instance ≃ CQ × CQ` (with `CQ = List Atom`): `⟨βs, βb⟩ ↦ (βs, βb)`.

`MainStatement` says that, for every rational `ε > 0`, the set of yes-instances
`Problem.IsYes ε` is not computable with respect to this coding.
-/

namespace Spec

open Problem

/-- Constants as `Bool ⊕ ℕ`: ♀ is `inl false`, ♂ is `inl true`, and the constant named `c`
is `inr c`. -/
def constEquiv : Const ≃ Bool ⊕ ℕ where
  toFun
    | .venus => .inl false
    | .mars => .inl true
    | .named c => .inr c
  invFun
    | .inl false => .venus
    | .inl true => .mars
    | .inr c => .named c
  left_inv c := by cases c <;> rfl
  right_inv s := by rcases s with (_ | _) | _ <;> rfl

/-- The coding of constants, transported from `Bool ⊕ ℕ`. -/
instance primcodableConst : Primcodable Const := Primcodable.ofEquiv _ constEquiv

/-- Terms as `ℕ ⊕ Const`: the variable `x` is `inl x`, the constant `c` is `inr c`. -/
def termEquiv : Term ≃ ℕ ⊕ Const where
  toFun
    | .var x => .inl x
    | .const c => .inr c
  invFun
    | .inl x => .var x
    | .inr c => .const c
  left_inv t := by cases t <;> rfl
  right_inv s := by cases s <;> rfl

/-- The coding of terms, transported from `ℕ ⊕ Const`. -/
instance primcodableTerm : Primcodable Term := Primcodable.ofEquiv _ termEquiv

/-- Atoms as pairs of the relation name and the list of arguments. -/
def atomEquiv : Atom ≃ ℕ × List Term where
  toFun a := (a.rel, a.args)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coding of atoms, transported from `ℕ × List Term`. -/
instance primcodableAtom : Primcodable Atom := Primcodable.ofEquiv _ atomEquiv

/-- Instances as pairs `(βs, βb)` of CQs, each CQ being a list of atoms. -/
def instanceEquiv : Instance ≃ CQ × CQ where
  toFun I := (I.βs, I.βb)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coding of instances as natural numbers, transported from `List Atom × List Atom`. -/
instance primcodable : Primcodable Instance := Primcodable.ofEquiv _ instanceEquiv

/-! ### Basic operations are primitive recursive for this coding -/

theorem primrec_venus : Primrec (fun _ : Unit => Const.venus) :=
  (Primrec.of_equiv_symm (e := constEquiv)).comp (Primrec.const (Sum.inl false))

theorem primrec_mars : Primrec (fun _ : Unit => Const.mars) :=
  (Primrec.of_equiv_symm (e := constEquiv)).comp (Primrec.const (Sum.inl true))

theorem primrec_named : Primrec Const.named :=
  (Primrec.of_equiv_symm (e := constEquiv)).comp Primrec.sumInr

theorem primrec_var : Primrec Term.var :=
  (Primrec.of_equiv_symm (e := termEquiv)).comp Primrec.sumInl

theorem primrec_const : Primrec Term.const :=
  (Primrec.of_equiv_symm (e := termEquiv)).comp Primrec.sumInr

theorem primrec_rel : Primrec Atom.rel :=
  Primrec.fst.comp (Primrec.of_equiv (e := atomEquiv))

theorem primrec_args : Primrec Atom.args :=
  Primrec.snd.comp (Primrec.of_equiv (e := atomEquiv))

theorem primrec₂_atom_mk : Primrec₂ Atom.mk :=
  (Primrec.of_equiv_symm (e := atomEquiv)).comp₂ Primrec₂.pair

theorem primrec_βs : Primrec Instance.βs :=
  Primrec.fst.comp (Primrec.of_equiv (e := instanceEquiv))

theorem primrec_βb : Primrec Instance.βb :=
  Primrec.snd.comp (Primrec.of_equiv (e := instanceEquiv))

theorem primrec₂_instance_mk : Primrec₂ Instance.mk :=
  (Primrec.of_equiv_symm (e := instanceEquiv)).comp₂ Primrec₂.pair

/-- The coding of an instance is the Mathlib pairing of the codes of its two queries. -/
theorem encode_instance (I : Instance) :
    Encodable.encode I = Nat.pair (Encodable.encode I.βs) (Encodable.encode I.βb) := rfl

end Spec

/-- Theorem 3: for each rational `ε > 0`, it is undecidable whether
`(1 + ε) · βs ≤∀^nt βb` for given Boolean CQs `βs` and `βb`. -/
def MainStatement : Prop :=
  ∀ q, ¬ @ComputablePred Problem.Instance Spec.primcodable (Problem.IsYes q)
