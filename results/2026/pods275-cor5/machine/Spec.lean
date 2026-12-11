import Problem

/-!
# Coding of the instances of Corollary 5 as natural numbers

The instances `Problem.Instance` (pairs of Boolean CQ≠) are coded as natural numbers through
Mathlib's `Primcodable` structure, by an explicit equivalence of each syntactic type with a
type built from `ℕ` by sums, products and lists:

* `Problem.Term ≃ ℕ ⊕ ℕ` (`var x ↦ inl x`, `const c ↦ inr c`);
* `Problem.Atom ≃ ℕ × List Problem.Term` (relation symbol, arguments);
* `Problem.CQ ≃ List Problem.Atom × List (Problem.Term × Problem.Term)` (atoms, inequalities);
* `Problem.Instance ≃ Problem.CQ × Problem.CQ` (`γ_s`, `γ_b`).

Each `Primcodable` instance is `Primcodable.ofEquiv` of the corresponding equivalence, on top of
Mathlib's standard `Primcodable` instances for `ℕ`, `⊕`, `×` and `List`. `MainStatement` states
Corollary 5: the set of yes-instances is not computable for this coding.
-/

namespace Spec

open Problem

/-- Terms as a sum of two copies of `ℕ`: variables on the left, constants on the right. -/
def termEquiv : Term ≃ ℕ ⊕ ℕ where
  toFun
    | .var x => .inl x
    | .const c => .inr c
  invFun
    | .inl x => .var x
    | .inr c => .const c
  left_inv t := by cases t <;> rfl
  right_inv s := by cases s <;> rfl

/-- Coding of terms. -/
instance primcodableTerm : Primcodable Term := Primcodable.ofEquiv _ termEquiv

/-- Atoms as pairs (relation symbol, list of arguments). -/
def atomEquiv : Atom ≃ ℕ × List Term where
  toFun a := (a.rel, a.args)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coding of atoms. -/
instance primcodableAtom : Primcodable Atom := Primcodable.ofEquiv _ atomEquiv

/-- Queries as pairs (list of atoms, list of inequalities). -/
def cqEquiv : CQ ≃ List Atom × List (Term × Term) where
  toFun q := (q.atoms, q.ineqs)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coding of queries. -/
instance primcodableCQ : Primcodable CQ := Primcodable.ofEquiv _ cqEquiv

/-- Instances as pairs (`γ_s`, `γ_b`). -/
def instanceEquiv : Instance ≃ CQ × CQ where
  toFun I := (I.small, I.big)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coding of instances of Corollary 5 as natural numbers. -/
@[instance_reducible]
def primcodable : Primcodable Instance := Primcodable.ofEquiv _ instanceEquiv

attribute [local instance] primcodable

/-! ### Basic operations are primitive recursive for this coding -/

theorem primrec_var : Primrec Term.var :=
  (Primrec.of_equiv_symm (e := termEquiv)).comp Primrec.sumInl

theorem primrec_const : Primrec Term.const :=
  (Primrec.of_equiv_symm (e := termEquiv)).comp Primrec.sumInr

theorem primrec_atom_rel : Primrec Atom.rel :=
  Primrec.fst.comp (Primrec.of_equiv (e := atomEquiv))

theorem primrec_atom_args : Primrec Atom.args :=
  Primrec.snd.comp (Primrec.of_equiv (e := atomEquiv))

theorem primrec₂_atom_mk : Primrec₂ Atom.mk :=
  (Primrec.of_equiv_symm (e := atomEquiv)).comp₂ Primrec₂.pair

theorem primrec_cq_atoms : Primrec CQ.atoms :=
  Primrec.fst.comp (Primrec.of_equiv (e := cqEquiv))

theorem primrec_cq_ineqs : Primrec CQ.ineqs :=
  Primrec.snd.comp (Primrec.of_equiv (e := cqEquiv))

theorem primrec₂_cq_mk : Primrec₂ CQ.mk :=
  (Primrec.of_equiv_symm (e := cqEquiv)).comp₂ Primrec₂.pair

theorem primrec_small : Primrec Instance.small :=
  Primrec.fst.comp (Primrec.of_equiv (e := instanceEquiv))

theorem primrec_big : Primrec Instance.big :=
  Primrec.snd.comp (Primrec.of_equiv (e := instanceEquiv))

theorem primrec₂_instance_mk : Primrec₂ Instance.mk :=
  (Primrec.of_equiv_symm (e := instanceEquiv)).comp₂ Primrec₂.pair

/-- Coding round trip. -/
theorem decode_encode (I : Instance) :
    Encodable.decode (α := Instance) (Encodable.encode I) = some I :=
  Encodable.encodek I

end Spec

/-- Corollary 5: bag-semantics containment `γ_s ≤∀ γ_b` of Boolean CQ≠ with at most one
inequality each is undecidable. -/
def MainStatement : Prop := ¬ @ComputablePred Problem.Instance Spec.primcodable Problem.IsYes
