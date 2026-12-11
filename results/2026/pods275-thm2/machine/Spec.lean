import Problem

/-!
# A coding of the instances of `Problem` by natural numbers, and the statement of Theorem 2

The instances `Problem.Instance` (pairs of a Boolean UCQ and a Boolean CQ) are coded by natural
numbers through an explicit equivalence with a type built from `ℕ`, `Bool`, sums, products and
lists, each of which carries Mathlib's standard `Primcodable` instance:

* a term is coded as an element of `ℕ ⊕ (ℕ ⊕ Bool)`:
  `var x ↦ inl x`, `cnst c ↦ inr (inl c)`, `mars ↦ inr (inr true)`, `venus ↦ inr (inr false)`;
* an atom `P(t₁, …, tₙ)` is coded as the pair `(P, [t₁, …, tₙ])` in `ℕ × List Term`;
* a CQ is a list of atoms, and a UCQ a list of CQs (Mathlib's coding of lists);
* an instance `(Φ_s, φ_b)` is coded as the pair `(Φ_s, φ_b)` in `UCQ × CQ`.

`Spec.primcodable` is the resulting `Primcodable` instance, obtained with `Primcodable.ofEquiv`.
`MainStatement` says that `Problem.IsYes` is not a computable predicate with respect to it.
-/

namespace Spec

open Problem

/-- Terms correspond to `ℕ ⊕ (ℕ ⊕ Bool)`: variables to the left summand, constants of `Σ` to
the middle one, `♂` to `true` and `♀` to `false`. -/
def termEquiv : Term ≃ ℕ ⊕ (ℕ ⊕ Bool) where
  toFun
    | .var x => .inl x
    | .cnst c => .inr (.inl c)
    | .mars => .inr (.inr true)
    | .venus => .inr (.inr false)
  invFun
    | .inl x => .var x
    | .inr (.inl c) => .cnst c
    | .inr (.inr true) => .mars
    | .inr (.inr false) => .venus
  left_inv t := by cases t <;> rfl
  right_inv s := by
    rcases s with x | c | _ | _ <;> rfl

/-- The coding of terms. -/
instance primcodableTerm : Primcodable Term :=
  Primcodable.ofEquiv _ termEquiv

/-- Atoms correspond to pairs (relation name, argument list). -/
def atomEquiv : Atom ≃ ℕ × List Term where
  toFun a := (a.rel, a.args)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coding of atoms. -/
instance primcodableAtom : Primcodable Atom :=
  Primcodable.ofEquiv _ atomEquiv

/-- Instances correspond to pairs (small UCQ, big CQ). -/
def instanceEquiv : Instance ≃ UCQ × CQ where
  toFun I := (I.small, I.big)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coding of instances of the problem as natural numbers: an instance is coded through
`instanceEquiv` as a pair of a list of lists of atoms and a list of atoms, atoms through
`atomEquiv`, and terms through `termEquiv`, using Mathlib's codings of `ℕ`, `Bool`, sums,
products and lists. -/
@[instance_reducible]
def primcodable : Primcodable Instance :=
  Primcodable.ofEquiv _ instanceEquiv

/-! ### Basic properties of the coding -/

attribute [local instance] primcodable

/-- The coding of an instance is the coding of the pair of its two queries. -/
theorem encode_eq (I : Instance) :
    Encodable.encode I = Encodable.encode (I.small, I.big) := rfl

/-- Decoding inverts encoding. -/
theorem decode_encode (I : Instance) : Encodable.decode (Encodable.encode I) = some I :=
  Encodable.encodek I

/-- Building an instance from its two queries is primitive recursive. -/
theorem primrec_mk : Primrec₂ Instance.mk :=
  (Primrec.of_equiv_symm (e := instanceEquiv)).comp₂ Primrec₂.pair

/-- The projection to the small UCQ is primitive recursive. -/
theorem primrec_small : Primrec Instance.small :=
  Primrec.fst.comp (Primrec.of_equiv (e := instanceEquiv))

/-- The projection to the big CQ is primitive recursive. -/
theorem primrec_big : Primrec Instance.big :=
  Primrec.snd.comp (Primrec.of_equiv (e := instanceEquiv))

/-- Building an atom from its relation name and arguments is primitive recursive. -/
theorem primrec_atom_mk : Primrec₂ Atom.mk :=
  (Primrec.of_equiv_symm (e := atomEquiv)).comp₂ Primrec₂.pair

/-- The variable constructor is primitive recursive. -/
theorem primrec_var : Primrec Term.var :=
  (Primrec.of_equiv_symm (e := termEquiv)).comp Primrec.sumInl

/-- The constant constructor is primitive recursive. -/
theorem primrec_cnst : Primrec Term.cnst :=
  (Primrec.of_equiv_symm (e := termEquiv)).comp (Primrec.sumInr.comp Primrec.sumInl)

end Spec

/-- Theorem 2: it is undecidable, given a Boolean UCQ `Φ_s` and a Boolean CQ `φ_b`, whether
`Φ_s ≤∀^nt φ_b`, i.e. `Problem.IsYes` is not a computable predicate of the instances coded by
`Spec.primcodable`. -/
def MainStatement : Prop := ¬ @ComputablePred Problem.Instance Spec.primcodable Problem.IsYes
