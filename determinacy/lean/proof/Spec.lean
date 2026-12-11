import Problem

/-!
# Statement of Theorem 1 of Gogacz–Marcinkowski (PODS 2016): CQfDP is undecidable

Instances of CQfDP (`Problem.Instance`) are coded as natural numbers through a
`Primcodable` structure, built layer by layer from Mathlib's codings of `ℕ`,
sums, products and lists:

* `Term`      ≃ `ℕ ⊕ ℕ`                      (`var x ↦ inl x`, `const c ↦ inr c`)
* `Atom`      ≃ `ℕ × List Term`              (relation symbol index, arguments)
* `CQ`        ≃ `List ℕ × List Atom`         (free variables, atoms)
* `Signature` ≃ `List ℕ × List ℕ`            (arities, constants)
* `Instance`  ≃ `Signature × (List CQ × CQ)` (signature, views, query)

Each of the codings is a bijection with `ℕ` (`Denumerable`), and the encoder and
decoder are computable functions.

`MainStatement` says that the set of yes-instances of CQfDP is not a computable
predicate with respect to this coding.
-/

namespace Spec

open Problem

/-! ### Equivalences with Mathlib types -/

/-- `Term` as a sum: variables on the left, constants on the right. -/
def termEquiv : Term ≃ ℕ ⊕ ℕ where
  toFun
    | .var x => .inl x
    | .const c => .inr c
  invFun
    | .inl x => .var x
    | .inr c => .const c
  left_inv t := by cases t <;> rfl
  right_inv s := by cases s <;> rfl

/-- `Atom` as the pair (relation symbol index, list of arguments). -/
def atomEquiv : Atom ≃ ℕ × List Term where
  toFun a := (a.rel, a.args)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `CQ` as the pair (free variables, atoms). -/
def cqEquiv : CQ ≃ List ℕ × List Atom where
  toFun q := (q.free, q.atoms)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Signature` as the pair (arities, constants). -/
def signatureEquiv : Signature ≃ List ℕ × List ℕ where
  toFun σ := (σ.arities, σ.constants)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Instance` as the triple (signature, views, query). -/
def instanceEquiv : Instance ≃ Signature × (List CQ × CQ) where
  toFun I := (I.sig, I.views, I.query)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Codings -/

/-- Coding of terms, through `termEquiv`. -/
@[instance_reducible] def termDenumerable : Denumerable Term := Denumerable.ofEquiv _ termEquiv

attribute [local instance] termDenumerable

/-- Coding of atoms, through `atomEquiv`. -/
@[instance_reducible] def atomDenumerable : Denumerable Atom := Denumerable.ofEquiv _ atomEquiv

attribute [local instance] atomDenumerable

/-- Coding of conjunctive queries, through `cqEquiv`. -/
@[instance_reducible] def cqDenumerable : Denumerable CQ := Denumerable.ofEquiv _ cqEquiv

attribute [local instance] cqDenumerable

/-- Coding of signatures, through `signatureEquiv`. -/
@[instance_reducible] def signatureDenumerable : Denumerable Signature :=
  Denumerable.ofEquiv _ signatureEquiv

attribute [local instance] signatureDenumerable

/-- Coding of instances, through `instanceEquiv`. -/
@[instance_reducible] def instanceDenumerable : Denumerable Instance :=
  Denumerable.ofEquiv _ instanceEquiv

attribute [local instance] instanceDenumerable

/-- The coding of CQfDP instances as natural numbers used to state
undecidability. -/
@[instance_reducible] def primcodable : Primcodable Instance := Primcodable.ofDenumerable Instance

/-! ### Properties of the coding -/

/-- Decoding inverts encoding. -/
theorem decode_encode (I : Instance) :
    @Encodable.decode _ primcodable.toEncodable
      (@Encodable.encode _ primcodable.toEncodable I) = some I :=
  @Encodable.encodek _ primcodable.toEncodable I

/-- Every natural number is the code of exactly one instance. -/
theorem encode_bijective :
    Function.Bijective (@Encodable.encode _ primcodable.toEncodable) := by
  constructor
  · exact @Encodable.encode_injective _ primcodable.toEncodable
  · intro n
    exact ⟨Denumerable.ofNat Instance n, Denumerable.encode_ofNat n⟩

/-- The coding of instances is the one obtained from `instanceEquiv` over
Mathlib's codings of products and lists. -/
theorem encode_eq (I : Instance) :
    @Encodable.encode _ primcodable.toEncodable I =
      Encodable.encode (I.sig, I.views, I.query) := rfl

/-! ### The components of an instance are primitive recursive in its code

The fields of every layer and every constructor are primitive recursive with
respect to the codings above (the coding of `Instance` being `primcodable`). -/

attribute [local instance] primcodable

theorem primrec_instance_sig : Primrec Instance.sig :=
  Primrec.fst.comp (Primrec.of_equiv (e := instanceEquiv))

theorem primrec_instance_views : Primrec Instance.views :=
  Primrec.fst.comp <| Primrec.snd.comp (Primrec.of_equiv (e := instanceEquiv))

theorem primrec_instance_query : Primrec Instance.query :=
  Primrec.snd.comp <| Primrec.snd.comp (Primrec.of_equiv (e := instanceEquiv))

theorem primrec_instance_mk :
    Primrec₂ (fun (σ : Signature) (p : List CQ × CQ) => Instance.mk σ p.1 p.2) :=
  (Primrec.of_equiv_symm (e := instanceEquiv)).comp₂ Primrec₂.pair

theorem primrec_signature_arities : Primrec Signature.arities :=
  Primrec.fst.comp (Primrec.of_equiv (e := signatureEquiv))

theorem primrec_signature_constants : Primrec Signature.constants :=
  Primrec.snd.comp (Primrec.of_equiv (e := signatureEquiv))

theorem primrec_signature_mk : Primrec₂ Signature.mk :=
  (Primrec.of_equiv_symm (e := signatureEquiv)).comp₂ Primrec₂.pair

theorem primrec_cq_free : Primrec CQ.free :=
  Primrec.fst.comp (Primrec.of_equiv (e := cqEquiv))

theorem primrec_cq_atoms : Primrec CQ.atoms :=
  Primrec.snd.comp (Primrec.of_equiv (e := cqEquiv))

theorem primrec_cq_mk : Primrec₂ CQ.mk :=
  (Primrec.of_equiv_symm (e := cqEquiv)).comp₂ Primrec₂.pair

theorem primrec_atom_rel : Primrec Atom.rel :=
  Primrec.fst.comp (Primrec.of_equiv (e := atomEquiv))

theorem primrec_atom_args : Primrec Atom.args :=
  Primrec.snd.comp (Primrec.of_equiv (e := atomEquiv))

theorem primrec_atom_mk : Primrec₂ Atom.mk :=
  (Primrec.of_equiv_symm (e := atomEquiv)).comp₂ Primrec₂.pair

theorem primrec_term_var : Primrec Term.var :=
  (Primrec.of_equiv_symm (e := termEquiv)).comp Primrec.sumInl

theorem primrec_term_const : Primrec Term.const :=
  (Primrec.of_equiv_symm (e := termEquiv)).comp Primrec.sumInr

/-- Case analysis on terms is primitive recursive. -/
theorem primrec_termEquiv : Primrec termEquiv :=
  Primrec.of_equiv (e := termEquiv)

end Spec

/-- Theorem 1 of the paper: CQfDP is undecidable, i.e. the set of
yes-instances is not computable with respect to the coding `Spec.primcodable`. -/
def MainStatement : Prop := ¬ @ComputablePred Problem.Instance Spec.primcodable Problem.IsYes
