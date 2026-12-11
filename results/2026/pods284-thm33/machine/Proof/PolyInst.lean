import Proof.PolyPost
import Spec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair

/-! # The instances of the reduction are computable in polynomial time -/

set_option linter.deprecated false

namespace Proof

open Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity Problem

variable {Q : CQ} (w : Wit Q)

theorem evalTerm_pt (t : Term) : ComputableInPolyTime (fun p : ℕ × ℕ => evalTerm (w.hv p.1 p.2) t)
    (encPair encNat encNat) encNat := by
  rcases t with z | c
  · by_cases hx : z = w.x
    · have : (fun p : ℕ × ℕ => evalTerm (w.hv p.1 p.2) (Sum.inl z)) = fun p => p.1 := by
        funext p; simp [evalTerm, Wit.hv, hx]
      rw [this]; exact ComputableInPolyTime.fst _ _
    · by_cases hy : z = w.y
      · have hyx : w.y ≠ w.x := fun h => w.x_ne_y h.symm
        have : (fun p : ℕ × ℕ => evalTerm (w.hv p.1 p.2) (Sum.inl z)) = fun p => p.2 := by
          funext p; subst hy; simp [evalTerm, Wit.hv, hyx]
        rw [this]; exact ComputableInPolyTime.snd _ _
      · have : (fun p : ℕ × ℕ => evalTerm (w.hv p.1 p.2) (Sum.inl z)) = fun _ => 0 := by
          funext p; simp [evalTerm, Wit.hv, hx, hy]
        rw [this]; exact ComputableInPolyTime.const _
  · exact ComputableInPolyTime.const _

theorem F_pt (atm : Atom) : ComputableInPolyTime (fun p : ℕ × ℕ => w.F atm p.1 p.2)
    (encPair encNat encNat) Spec.encFact := by
  unfold Wit.F Spec.encFact
  exact (ComputableInPolyTime.const atm.rel).prod
    (ComputableInPolyTime.mapConst atm.args (f := fun (p : ℕ × ℕ) (t : Term) => evalTerm (w.hv p.1 p.2) t)
      fun t _ => evalTerm_pt w t)

theorem Fi_pt : ComputableInPolyTime w.Fi encNat Spec.encFact :=
  (F_pt w w.R).comp (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 0))

theorem Fj_pt : ComputableInPolyTime w.Fj encNat Spec.encFact :=
  (F_pt w w.T).comp ((ComputableInPolyTime.const 0).prod ComputableInPolyTime.id')

theorem killers_pt : ComputableInPolyTime killers encUnary (encList encNat) := by
  unfold killers
  fun_prop

theorem litVal_pt : ComputableInPolyTime (fun q : ℕ × Bool => litVal q.1 q.2)
    (encPair encNat encBool) encNat := by
  unfold litVal
  fun_prop

theorem litsL_pt : ComputableInPolyTime litsL encCNF (encList encNat) := by
  have := litVal_pt
  unfold litsL
  fun_prop

theorem twinVal_pt : ComputableInPolyTime (fun q : ℕ × ℕ => twinVal q.1 q.2)
    (encPair encNat encNat) encNat := by
  unfold twinVal
  fun_prop

theorem basesL_pt : ComputableInPolyTime basesL encCNF (encList encNat) := by
  unfold basesL
  fun_prop

theorem Kc_pt : ComputableInPolyTime Kc encCNF encUnary := by
  unfold Kc
  fun_prop

theorem twinsL_pt : ComputableInPolyTime twinsL encCNF (encList encNat) := by
  have := basesL_pt
  have := twinVal_pt
  have := Kc_pt
  unfold twinsL
  fun_prop

theorem baseEdges_pt : ComputableInPolyTime baseEdges encCNF (encList (encPair encNat encNat)) := by
  have := litVal_pt
  unfold baseEdges
  fun_prop

theorem edgesL_pt : ComputableInPolyTime edgesL encCNF (encList (encPair encNat encNat)) := by
  have := baseEdges_pt
  have := twinVal_pt
  have := Kc_pt
  unfold edgesL
  fun_prop

theorem E_pt : ComputableInPolyTime (fun q : CNF ℕ × ℕ => (gdata q.1 q.2).E)
    (encPair encCNF encUnary) (encList (encPair encNat encNat)) := by
  have := edgesL_pt
  have := killers_pt
  unfold GData.E gdata
  fun_prop

theorem others_map_pt : ComputableInPolyTime
    (fun e : ℕ × ℕ => w.others.map fun atm => w.F atm e.1 e.2)
    (encPair encNat encNat) (encList Spec.encFact) :=
  ComputableInPolyTime.mapConst w.others (f := fun (e : ℕ × ℕ) (atm : Atom) => w.F atm e.1 e.2)
    fun atm _ => F_pt w atm

theorem endo_pt : ComputableInPolyTime (fun q : CNF ℕ × ℕ => (w.inst (gdata q.1 q.2)).endo)
    (encPair encCNF encUnary) (encList Spec.encFact) := by
  have := Fi_pt w
  have := Fj_pt w
  have := killers_pt
  have := litsL_pt
  have := twinsL_pt
  unfold Wit.inst gdata
  fun_prop

theorem exo_pt : ComputableInPolyTime (fun q : CNF ℕ × ℕ => (w.inst (gdata q.1 q.2)).exo)
    (encPair encCNF encUnary) (encList Spec.encFact) := by
  have h1 := E_pt
  have h2' : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × (ℕ × ℕ) => w.others.map fun atm => w.F atm p.2.1 p.2.2)
      (encPair (encPair encCNF encUnary) (encPair encNat encNat)) (encList Spec.encFact) :=
    (others_map_pt w).comp (ComputableInPolyTime.snd _ _)
  have h3 : ComputableInPolyTime (fun q : CNF ℕ × ℕ =>
      (gdata q.1 q.2).E.flatMap fun e => w.others.map fun atm => w.F atm e.1 e.2)
      (encPair encCNF encUnary) (encList Spec.encFact) :=
    ComputableInPolyTime.flatMapWithInput (f := fun (_ : CNF ℕ × ℕ) (e : ℕ × ℕ) =>
      w.others.map fun atm => w.F atm e.1 e.2) h1 h2'
  have h4 : ComputableInPolyTime (fun _ : CNF ℕ × ℕ => w.Fj 2) (encPair encCNF encUnary)
      Spec.encFact := ComputableInPolyTime.const _
  have h5 := (ComputableInPolyTime.cons Spec.encFact).comp (h4.prod h3)
  exact h5

theorem inst_pt : ComputableInPolyTime (fun q : CNF ℕ × ℕ => w.inst (gdata q.1 q.2))
    (encPair encCNF encUnary) Spec.enc := by
  have h := (endo_pt w).prod ((exo_pt w).prod
    (ComputableInPolyTime.const (encIn := encPair encCNF encUnary) (w.Fi 1)
      (encOut := Spec.encFact)))
  refine h.of_enc_eq fun q => ?_
  rw [Spec.enc_apply]
  rfl

end Proof
