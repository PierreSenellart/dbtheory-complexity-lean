import Mathlib
import Spec
import Proof.PolyLists

/-! # Primitive recursiveness of the reduction, for the coding `Spec.primcodable` -/

open Problem CQRed PolyLists

namespace CompRed

attribute [local instance] Spec.primcodable

theorem pow_primrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem var_primrec : Primrec (fun n : ℕ => Term.var n) :=
  (Primrec.of_equiv_symm (e := Spec.termEquiv)).comp Primrec.sumInl

theorem venus_primrec {α : Type} [Primcodable α] : Primrec (fun _ : α => Term.venus) :=
  Primrec.const _

theorem mkAtom_primrec : Primrec₂ (fun (r : ℕ) (args : List Term) => (⟨r, args⟩ : Atom)) :=
  (Primrec.of_equiv_symm (e := Spec.atomEquiv)).of_eq fun _ => rfl

theorem mkInst_primrec : Primrec₂ (fun (a b : CQ) => (⟨a, b⟩ : Instance)) :=
  (Primrec.of_equiv_symm (e := Spec.instanceEquiv)).of_eq fun _ => rfl

theorem atomV_primrec : Primrec₂ atomV :=
  mkAtom_primrec.comp (Primrec.const 0) (Primrec.list_cons.comp Primrec.fst
    (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))

theorem atomR_primrec : Primrec₂ atomR :=
  mkAtom_primrec.comp (Primrec.const 1) (Primrec.list_cons.comp Primrec.fst
    (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))

theorem atomX_primrec : Primrec₂ atomX :=
  mkAtom_primrec.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 2))
    (Primrec.list_cons.comp Primrec.snd (Primrec.const []))

theorem alienVar_primrec : Primrec alienVar :=
  Primrec.nat_add.comp (Primrec₂.natPair.comp Primrec.id (Primrec.const 0)) (Primrec.const 2)

theorem posVar_primrec : Primrec₂ posVar :=
  Primrec.nat_add.comp (Primrec₂.natPair.comp Primrec.fst
    (Primrec.succ.comp Primrec.snd)) (Primrec.const 2)

open Primrec in
theorem posAtoms_primrec : Primrec₂ posAtoms := by
  unfold posAtoms
  refine list_flatMap (list_range.comp (list_length.comp snd)) ?_
  exact list_cons.comp
    (atomX_primrec.comp ((list_getD 0).comp (snd.comp fst) snd)
      (var_primrec.comp (posVar_primrec.comp (fst.comp fst) snd)))
    (list_cons.comp
      (atomV_primrec.comp (var_primrec.comp (alienVar_primrec.comp (fst.comp fst)))
        (var_primrec.comp (posVar_primrec.comp (fst.comp fst) snd)))
      (const []))

open Primrec in
theorem cliqueAtoms_primrec : Primrec₂ cliqueAtoms := by
  have hne : PrimrecRel (fun a b : ℕ => a ≠ b) := Primrec.eq.not
  have hf : Primrec₂ fun (L : List ℕ) (b : ℕ) => L.filter (fun a => a ≠ b) := hne.listFilter
  unfold cliqueAtoms
  refine list_map (hf.comp (list_range.comp fst) snd) ?_
  exact atomR_primrec.comp (var_primrec.comp (alienVar_primrec.comp (snd.comp fst)))
    (var_primrec.comp (alienVar_primrec.comp snd))

open Primrec in
theorem alienAtoms_primrec :
    Primrec (fun x : (ℕ × ℕ) × List ℕ => alienAtoms x.1.1 x.1.2 x.2) := by
  unfold alienAtoms
  refine list_append.comp (list_append.comp ?_ (cliqueAtoms_primrec.comp (fst.comp fst)
    (snd.comp fst))) (posAtoms_primrec.comp (snd.comp fst) snd)
  exact list_cons.comp (atomR_primrec.comp (const _)
      (var_primrec.comp (alienVar_primrec.comp (snd.comp fst))))
    (list_cons.comp (atomR_primrec.comp (var_primrec.comp (alienVar_primrec.comp (snd.comp fst)))
      (const _)) (const []))

open Primrec in
theorem cqAtoms_primrec : Primrec cqAtoms := by
  unfold cqAtoms
  refine list_flatMap (list_range.comp list_length) ?_
  exact alienAtoms_primrec.comp (pair (pair (list_length.comp fst) snd)
    ((list_getD []).comp fst snd))

open Primrec in
theorem goodAtoms_primrec : Primrec₂ goodAtoms := by
  unfold goodAtoms
  refine list_append.comp (const _) ?_
  exact list_map (list_flatten.comp (list_append.comp fst snd))
    (atomX_primrec.comp snd (const _))

open Primrec in
theorem mkInstance_primrec : Primrec₂ mkInstance := by
  unfold mkInstance phiS phiB
  exact mkInst_primrec.comp
    (list_append.comp (list_append.comp goodAtoms_primrec (const _)) (cqAtoms_primrec.comp fst))
    (list_append.comp (const _) (cqAtoms_primrec.comp snd))

open Primrec in
theorem mulP_primrec : Primrec₂ mulP := by
  unfold mulP
  exact list_flatMap fst (list_map (snd.comp fst) (list_append.comp (snd.comp fst) snd))

theorem repP_succ (k : ℕ) (P : List (List ℕ)) : repP (k + 1) P = P ++ repP k P := by
  simp [repP, List.replicate_succ]

open Primrec in
theorem repP_primrec : ∀ k, Primrec (repP k)
  | 0 => (const []).of_eq fun P => by simp [repP]
  | k + 1 => (list_append.comp Primrec.id (repP_primrec k)).of_eq fun P => (repP_succ k P).symm

open Primrec in
theorem substP_primrec : Primrec₂ substP := by
  have hz : PrimrecPred (fun i : ℕ => i = 0) := Primrec.eq.comp Primrec.id (const 0)
  have hnz : PrimrecPred (fun i : ℕ => i ≠ 0) := hz.not
  have hcount : Primrec (fun M : List ℕ => M.count 0) :=
    (list_length.comp (listFilter hz)).of_eq fun M => by
      rw [List.count_eq_length_filter]
      congr 2
  have hrep : Primrec₂ (fun (n : ℕ) (X : List ℕ) => List.replicate n X) :=
    (list_map (list_range.comp fst)
      (show Primrec₂ (fun (p : ℕ × List ℕ) (_ : ℕ) => p.2) from snd.comp fst)).of_eq fun p => by
      simp [List.map_const']
  have hinner : Primrec (fun M : List ℕ => (M.filter (· ≠ 0)).map (· - 1)) :=
    list_map (listFilter hnz) (nat_sub.comp snd (const 1))
  unfold substP
  refine list_flatMap snd ?_
  exact hrep.comp (pow_primrec.comp (fst.comp fst) (hcount.comp snd)) (hinner.comp snd)

open Primrec in
theorem finalS_primrec : Primrec₂ finalS := by
  unfold finalS
  exact (repP_primrec 8).comp mulP_primrec

open Primrec in
theorem finalB_primrec : Primrec₂ finalB := by
  unfold finalB
  exact list_append.comp (list_append.comp ((repP_primrec 2).comp (mulP_primrec.comp fst fst))
    ((repP_primrec 2).comp (mulP_primrec.comp snd snd))) ((repP_primrec 12).comp mulP_primrec)

end CompRed
