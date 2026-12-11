import Proof.Construction
import Spec

/-!
# The reduction is computable
-/

namespace Proof

open Problem Cslib.PostCorrespondence

section

attribute [local instance] Spec.primcodable

theorem primrec_app1 : Primrec₂ fun (f : ℕ) (p : Pat) => Pat.app f [p] :=
  Spec.primrec_app.comp Primrec.fst (Primrec.list_cons.comp Primrec.snd (Primrec.const []))

theorem primrec_app2 {α : Type*} [Primcodable α] {f : α → ℕ} {p q : α → Pat}
    (hf : Primrec f) (hp : Primrec p) (hq : Primrec q) :
    Primrec fun a => Pat.app (f a) [p a, q a] :=
  Spec.primrec_app.comp hf
    (Primrec.list_cons.comp hp (Primrec.list_cons.comp hq (Primrec.const [])))

theorem primrec_wordP : Primrec₂ wordP := by
  have h : Primrec₂ fun (_ : List Bool × Pat) (bacc : Bool × Pat) =>
      Pat.app (letS bacc.1) [bacc.2] :=
    (primrec_app1.comp ((Primrec.dom_bool letS).comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_foldr Primrec.fst Primrec.snd h).to₂.of_eq fun _ _ => rfl

theorem primrec_ruleMk : Primrec₂ Rule.mk :=
  (Primrec.of_equiv_symm (e := Spec.ruleEquiv)).comp₂ Primrec₂.pair

theorem primrec_instMk : Primrec₂ Instance.mk :=
  (Primrec.of_equiv_symm (e := Spec.instanceEquiv)).comp₂ Primrec₂.pair

theorem arity_eq (f : ℕ) : arity f = [0, 2, 2, 0].getD f 1 := by
  rcases f with _ | _ | _ | _ | f <;> simp [arity]

theorem primrec_arity : Primrec arity :=
  ((Primrec.list_getD 1).comp (Primrec.const [0, 2, 2, 0]) Primrec.id).of_eq
    fun f => (arity_eq f).symm

theorem primrec_sigOf : Primrec sigOf :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 6)))
    (primrec_arity.comp Primrec.snd).to₂

theorem primrec_idx : Primrec fun j : ℕ => j + 6 :=
  Primrec.nat_add.comp Primrec.id (Primrec.const 6)

theorem primrec_r1 : Primrec₂ r1 := by
  refine (primrec_ruleMk.comp (Primrec.const (Pat.app 1 [.var 0, .var 1]))
    (primrec_app2 (Primrec.const 1)
      (primrec_app1.comp (primrec_idx.comp Primrec.fst) (Primrec.const (.var 0)))
      (primrec_wordP.comp (Domino.primrec_top.comp Primrec.snd)
        (Primrec.const (.var 1))))).to₂.of_eq fun _ _ => rfl

theorem primrec_r2 : Primrec r2 := by
  refine (primrec_ruleMk.comp
    (primrec_app2 (Primrec.const 1) (primrec_app1.comp primrec_idx (Primrec.const (.var 0)))
      (Primrec.const (.var 1)))
    (primrec_app2 (Primrec.const 2) (primrec_app1.comp primrec_idx (Primrec.const (.var 0)))
      (Primrec.const (.var 1)))).of_eq fun j => rfl

theorem primrec_r3 : Primrec₂ r3 := by
  refine (primrec_ruleMk.comp
    (primrec_app2 (Primrec.const 2)
      (primrec_app1.comp (primrec_idx.comp Primrec.fst) (Primrec.const (.var 0)))
      (primrec_wordP.comp (Domino.primrec_bottom.comp Primrec.snd)
        (Primrec.const (.var 2))))
    (Primrec.const (Pat.app 2 [.var 0, .var 2]))).to₂.of_eq fun _ _ => rfl

theorem rgoal_eq (f : ℕ) :
    rgoal f = ⟨goalP, .app f ([[], [goalP, goalP], [goalP, goalP], []].getD f [goalP])⟩ := by
  rcases f with _ | _ | _ | _ | f <;> simp [rgoal, arity]

theorem primrec_rgoal : Primrec rgoal :=
  (primrec_ruleMk.comp (Primrec.const goalP)
    (Spec.primrec_app.comp Primrec.id
      ((Primrec.list_getD [goalP]).comp (Primrec.const _) Primrec.id))).of_eq
    fun f => (rgoal_eq f).symm

theorem primrec_domRules : Primrec₂ domRules :=
  (Primrec.list_cons.comp primrec_r1
    (Primrec.list_cons.comp (primrec_r2.comp Primrec.fst)
      (Primrec.list_cons.comp primrec_r3 (Primrec.const [])))).to₂.of_eq fun _ _ => rfl

theorem primrec_rulesOf : Primrec rulesOf := by
  have h1 : Primrec fun P : List Dom =>
      (List.range P.length).flatMap (fun j => domRules j (P.getD j dflt)) :=
    Primrec.list_flatMap (Primrec.list_range.comp Primrec.list_length)
      (primrec_domRules.comp Primrec.snd
        ((Primrec.list_getD dflt).comp Primrec.fst Primrec.snd)).to₂
  have h2 : Primrec fun P : List Dom => (List.range (P.length + 6)).map rgoal :=
    Primrec.list_map (Primrec.list_range.comp (primrec_idx.comp Primrec.list_length))
      (primrec_rgoal.comp Primrec.snd).to₂
  exact (Primrec.list_append.comp (Primrec.list_append.comp h1 (Primrec.const _)) h2).of_eq
    fun P => rfl

theorem primrec_inst : Primrec inst := by
  have hgood : Primrec fun P : List Dom => (⟨sigOf P.length, rulesOf P⟩ : Instance) :=
    primrec_instMk.comp (primrec_sigOf.comp Primrec.list_length) primrec_rulesOf
  refine (Primrec.list_casesOn Primrec.id (Primrec.const badInst)
    (hgood.comp Primrec.fst).to₂).of_eq fun P => ?_
  cases P <;> simp [inst]

theorem computable_inst : Computable inst := primrec_inst.to_comp

end

end Proof
