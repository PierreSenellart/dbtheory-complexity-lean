import Proof.Defs
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-! # Polynomial-time certificates for the verifier and the reduction -/

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Logic.PL Cslib.Complexity
open scoped List

namespace AMCS

theorem subStep_sublist (rem : List ℕ) (a : ℕ) : subStep rem a <+ rem := by
  unfold subStep; split_ifs
  · exact List.tail_sublist rem
  · exact List.Sublist.refl _

theorem foldl_subStep_sublist (T rem : List ℕ) : T.foldl subStep rem <+ rem := by
  induction T generalizing rem with
  | nil => exact List.Sublist.refl _
  | cons a T ih => exact (ih _).trans (subStep_sublist _ _)

theorem isSub_polyTime : ComputableInPolyTime (fun p : List ℕ × List ℕ => isSub p.1 p.2)
    (encPair (encList encNat) (encList encNat)) encBool := by
  have hstep : ComputableInPolyTime (fun q : (List ℕ × List ℕ) × ℕ => subStep q.1.2 q.2)
      (encPair (encPair (encList encNat) (encList encNat)) encNat) (encList encNat) := by
    unfold subStep; fun_prop
  have h := foldlWith (encL := encList encNat) (par := fun p : List ℕ × List ℕ => p.1)
    (list := fun p => p.2) (init := fun p => p.1) (step := fun _ rem a => subStep rem a)
    (by fun_prop) (by fun_prop) (by fun_prop) hstep
    (B := fun p => (encPair (encList encNat) (encList encNat) p).length)
    PolyBounded.self (fun x i _ => by
      have := length_encList_sublist encNat (foldl_subStep_sublist (x.2.take i) x.1)
      have h2 : ((encList encNat) x.1).length ≤
          ((encPair (encList encNat) (encList encNat)) x).length := by
        show _ ≤ (frame ((encList encNat) x.1) ++ (encList encNat) x.2).length
        simp [length_frame]; omega
      exact this.trans h2)
  unfold isSub
  fun_prop

@[fun_prop]
theorem isSub_polyTime' {γ : Type} {enc : γ ↪ List Bool} {f g : γ → List ℕ}
    (hf : ComputableInPolyTime f enc (encList encNat))
    (hg : ComputableInPolyTime g enc (encList encNat)) :
    ComputableInPolyTime (fun a => isSub (f a) (g a)) enc encBool :=
  isSub_polyTime.comp (hf.prod hg)

theorem isCommonB_polyTime :
    ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => isCommonB p.1 p.2)
      (encPair (encList (encList encNat)) (encList encNat)) encBool := by
  unfold isCommonB
  fun_prop

@[fun_prop]
theorem isCommonB_polyTime' {γ : Type} {enc : γ ↪ List Bool} {f : γ → List (List ℕ)}
    {g : γ → List ℕ} (hf : ComputableInPolyTime f enc (encList (encList encNat)))
    (hg : ComputableInPolyTime g enc (encList encNat)) :
    ComputableInPolyTime (fun a => isCommonB (f a) (g a)) enc encBool :=
  isCommonB_polyTime.comp (hf.prod hg)

theorem isMCSB_polyTime : ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => isMCSB p.1 p.2)
    (encPair (encList (encList encNat)) (encList encNat)) encBool := by
  unfold isMCSB
  fun_prop

@[fun_prop]
theorem isMCSB_polyTime' {γ : Type} {enc : γ ↪ List Bool} {f : γ → List (List ℕ)}
    {g : γ → List ℕ} (hf : ComputableInPolyTime f enc (encList (encList encNat)))
    (hg : ComputableInPolyTime g enc (encList encNat)) :
    ComputableInPolyTime (fun a => isMCSB (f a) (g a)) enc encBool :=
  isMCSB_polyTime.comp (hf.prod hg)

theorem checkL_polyTime : ComputableInPolyTime checkL
    (encPair (encPair (encList (encList encNat)) (encList (encList encNat))) (encList encNat))
    encBool := by
  unfold checkL
  fun_prop

theorem check_polyTime : ComputableInPolyTime check (encPair Spec.enc Spec.encStr) encBool := by
  have h : ComputableInPolyTime (fun p : Problem.Instance × List ℕ =>
      ((Spec.sortedList p.1.S, Spec.sortedList p.1.Z), p.2)) (encPair Spec.enc Spec.encStr)
      (encPair (encPair (encList (encList encNat)) (encList (encList encNat)))
        (encList encNat)) :=
    ComputableInPolyTime.of_eq fun p => rfl
  exact checkL_polyTime.comp h

/-! ### The reduction -/

/-- Literals with unary variable indices. -/
abbrev encLit : ℕ × Bool ↪ List Bool := encPair encUnary encBool

/-- Formulas with unary variable indices. -/
abbrev encICNF : List (List (ℕ × Bool)) ↪ List Bool := encList (encList encLit)

theorem S0_polyTime : ComputableInPolyTime S0 encUnary (encList encNat) := by
  unfold S0 AMCS.pair; fun_prop

theorem RR_polyTime : ComputableInPolyTime RR encUnary (encList encNat) := by
  unfold RR AMCS.pair; fun_prop

theorem block_polyTime : ComputableInPolyTime (fun p : List (ℕ × Bool) × ℕ => block p.1 p.2)
    (encPair (encList encLit) encUnary) (encList encNat) := by
  unfold block sym; fun_prop

theorem SC_polyTime : ComputableInPolyTime (fun p : ℕ × List (ℕ × Bool) => SC p.1 p.2)
    (encPair encUnary (encList encLit)) (encList encNat) := by
  have := block_polyTime
  have := RR_polyTime
  unfold SC interR
  fun_prop

@[fun_prop]
theorem SC_polyTime' {γ : Type} {enc : γ ↪ List Bool} {f : γ → ℕ} {g : γ → List (ℕ × Bool)}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc (encList encLit)) :
    ComputableInPolyTime (fun a => SC (f a) (g a)) enc (encList encNat) :=
  SC_polyTime.comp (hf.prod hg)

@[fun_prop]
theorem S0_polyTime' {γ : Type} {enc : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun a => S0 (f a)) enc (encList encNat) :=
  S0_polyTime.comp hf

theorem Slist_polyTime : ComputableInPolyTime (fun p : ℕ × List (List (ℕ × Bool)) => Slist p.1 p.2)
    (encPair encUnary encICNF) (encList (encList encNat)) := by
  unfold Slist
  fun_prop

theorem Zlist_polyTime : ComputableInPolyTime Zlist encUnary (encList (encList encNat)) := by
  unfold Zlist Zstr AMCS.pair
  fun_prop

theorem rename_polyTime : ComputableInPolyTime rename encCNF encICNF := by
  have := CNF.computableInPolyTime_distinctVars encNat
  unfold rename
  fun_prop

theorem gred_polyTime : ComputableInPolyTime gred encCNF
    (encPair (encList (encList encNat)) (encList (encList encNat))) := by
  have := CNF.computableInPolyTime_distinctVars encNat
  have := Slist_polyTime
  have := Zlist_polyTime
  have := rename_polyTime
  unfold gred
  fun_prop

theorem sortedList_toFinset {l : List (List ℕ)} (h : l.Pairwise (· < ·)) :
    Spec.sortedList l.toFinset = l :=
  (List.toFinset_sort (· ≤ ·) h.nodup).2 (h.imp le_of_lt)

/-- If the reduction produces strictly increasing lists of strings, it is polynomial-time with
respect to `Spec.enc`. -/
theorem fred_polyTime (hsorted : ∀ φ, (gred φ).1.Pairwise (· < ·) ∧ (gred φ).2.Pairwise (· < ·)) :
    ComputableInPolyTime fred encCNF Spec.enc := by
  refine gred_polyTime.of_enc_eq fun φ => ?_
  obtain ⟨h1, h2⟩ := hsorted φ
  show frame (encList Spec.encStr (Spec.sortedList (gred φ).1.toFinset)) ++
    encList Spec.encStr (Spec.sortedList (gred φ).2.toFinset) = _
  rw [sortedList_toFinset h1, sortedList_toFinset h2]
  rfl

end AMCS
