import Spec
import Proof.CQ3.Spec
import Proof.Trans

/-!
# The translation `Trans.tr` is primitive recursive
-/

namespace Trans

attribute [local instance] Spec.termDenumerable Spec.atomDenumerable Spec.cqDenumerable
  Spec.signatureDenumerable Spec.primcodable
  CQ3Spec.primcodableTerm CQ3Spec.primcodableAtom CQ3Spec.primcodableCQ
  CQ3Spec.primcodableSignature CQ3Spec.primcodable

theorem primrec_trTerm : Primrec trTerm :=
  ((Primrec.of_equiv_symm (e := Spec.termEquiv)).comp
    (Primrec.of_equiv (e := CQ3Spec.termEquiv))).of_eq fun t => by cases t <;> rfl

theorem primrec_trAtom : Primrec trAtom := by
  have h1 : Primrec CQ3.Atom.rel := Primrec.fst.comp (Primrec.of_equiv (e := CQ3Spec.atomEquiv))
  have h2 : Primrec CQ3.Atom.args := Primrec.snd.comp (Primrec.of_equiv (e := CQ3Spec.atomEquiv))
  exact (Spec.primrec_atom_mk.comp h1 (Primrec.list_map h2 (primrec_trTerm.comp Primrec.snd).to₂)).of_eq
    fun _ => rfl

theorem primrec_trCQ : Primrec trCQ := by
  have h1 : Primrec CQ3.CQ.free := Primrec.fst.comp (Primrec.of_equiv (e := CQ3Spec.cqEquiv))
  have h2 : Primrec CQ3.CQ.body := Primrec.snd.comp (Primrec.of_equiv (e := CQ3Spec.cqEquiv))
  exact (Spec.primrec_cq_mk.comp h1 (Primrec.list_map h2 (primrec_trAtom.comp Primrec.snd).to₂)).of_eq
    fun _ => rfl

theorem primrec_trSig : Primrec trSig := by
  have h1 : Primrec CQ3.Signature.arities :=
    Primrec.fst.comp (Primrec.of_equiv (e := CQ3Spec.signatureEquiv))
  have h2 : Primrec CQ3.Signature.numConsts :=
    Primrec.snd.comp (Primrec.of_equiv (e := CQ3Spec.signatureEquiv))
  exact (Spec.primrec_signature_mk.comp h1 (Primrec.list_range.comp h2)).of_eq fun _ => rfl

theorem primrec_tr : Primrec tr := by
  have h1 : Primrec CQ3.Instance.sig :=
    Primrec.fst.comp (Primrec.of_equiv (e := CQ3Spec.instanceEquiv))
  have h2 : Primrec CQ3.Instance.views :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := CQ3Spec.instanceEquiv)))
  have h3 : Primrec CQ3.Instance.query :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := CQ3Spec.instanceEquiv)))
  exact (Spec.primrec_instance_mk.comp (primrec_trSig.comp h1)
    ((Primrec.list_map h2 (primrec_trCQ.comp Primrec.snd).to₂).pair
      (primrec_trCQ.comp h3))).of_eq fun _ => rfl

end Trans
