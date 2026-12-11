import Spec
import CslibFrontier.Computability.Complexity.Problems.Permanent.Valiant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Oracle.Function

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
set_option autoImplicit false

namespace Proof
open Problem

def redQuery (n : ℕ) : CQ :=
  (List.range (n+1)).map (fun k => (⟨2*k, [.var 0, .var 0]⟩ : Atom)) ++
  (List.range n).map (fun i => (⟨2*i+1, [.var 0, .var (i+1)]⟩ : Atom)) ++
  (List.range n).flatMap (fun i =>
     (List.range n).map (fun m => (⟨2*m+1, [.var (i+1), .var (i+1)]⟩ : Atom)) ++
     ((List.range (n+1)).filter (fun k => k ≠ i)).map
        (fun k => (⟨2*k, [.var (i+1), .var (i+1)]⟩ : Atom)))

def redDB (A : List (List Bool)) : List Fact :=
  (List.range (A.length+1)).map (fun k => (⟨2*k, [0,0]⟩ : Fact)) ++
  (List.range A.length).flatMap (fun j =>
    (List.range (A.length+1)).map (fun k => (⟨2*k,[j+1,j+1]⟩ : Fact)) ++
    (List.range A.length).map (fun m => (⟨2*m+1,[j+1,j+1]⟩ : Fact))) ++
  (List.range A.length).flatMap (fun i =>
    ((List.range A.length).filter (fun j => (A.getD i []).getD j false)).map
      (fun j => (⟨2*i+1,[0,j+1]⟩ : Fact)))

def red (A : List (List Bool)) : MSInstance := ⟨redQuery A.length, redDB A⟩

theorem term_var {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun x => Term.var (f x)) encIn Spec.encTerm :=
  of_enc_eq ((sumInl encNat encNat).comp hf) (fun _ => rfl)

theorem mkAtom {γ : Type} {encIn : γ ↪ List Bool} {r : γ → ℕ} {args : γ → List Term}
    (hr : ComputableInPolyTime r encIn encNat)
    (ha : ComputableInPolyTime args encIn (encList Spec.encTerm)) :
    ComputableInPolyTime (fun x => (⟨r x, args x⟩ : Atom)) encIn Spec.encAtom :=
  of_enc_eq (hr.prod ha) (fun _ => rfl)

theorem mkFact {γ : Type} {encIn : γ ↪ List Bool} {r : γ → ℕ} {args : γ → List ℕ}
    (hr : ComputableInPolyTime r encIn encNat)
    (ha : ComputableInPolyTime args encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (⟨r x, args x⟩ : Fact)) encIn Spec.encFact :=
  of_enc_eq (hr.prod ha) (fun _ => rfl)

theorem pair2 {γ β : Type} {encIn : γ ↪ List Bool} {e : β ↪ List Bool} {s t : γ → β}
    (hs : ComputableInPolyTime s encIn e) (ht : ComputableInPolyTime t encIn e) :
    ComputableInPolyTime (fun x => [s x, t x]) encIn (encList e) :=
  cons' hs (cons' ht (const _))

theorem app {γ β : Type} {encIn : γ ↪ List Bool} {e : β ↪ List Bool} {s t : γ → List β}
    (hs : ComputableInPolyTime s encIn (encList e)) (ht : ComputableInPolyTime t encIn (encList e)) :
    ComputableInPolyTime (fun x => s x ++ t x) encIn (encList e) :=
  (listAppend e).comp (hs.prod ht)

theorem redQuery_polyTime : ComputableInPolyTime redQuery encUnary (encList Spec.encAtom) := by
  unfold redQuery
  refine app (app ?_ ?_) ?_
  · refine mapWithInput (range.comp (by fun_prop)) ?_
    exact mkAtom (by fun_prop) (pair2 (term_var (by fun_prop)) (term_var (by fun_prop)))
  · refine mapWithInput range ?_
    exact mkAtom (by fun_prop) (pair2 (term_var (by fun_prop)) (term_var (by fun_prop)))
  · refine flatMapWithInput range ?_
    refine app ?_ ?_
    · refine mapWithInput (range.comp (by fun_prop)) ?_
      exact mkAtom (by fun_prop) (pair2 (term_var (by fun_prop)) (term_var (by fun_prop)))
    · refine mapWithInput (filterWithInput (range.comp (by fun_prop)) (by fun_prop)) ?_
      exact mkAtom (by fun_prop) (pair2 (term_var (by fun_prop)) (term_var (by fun_prop)))

theorem redDB_polyTime : ComputableInPolyTime redDB encBoolTable (encList Spec.encFact) := by
  have hn : ComputableInPolyTime (fun A : List (List Bool) => A.length) encBoolTable encUnary :=
    length_list (encList encBool)
  unfold redDB
  refine app (app ?_ ?_) ?_
  · refine mapWithInput (range.comp (by fun_prop)) ?_
    exact mkFact (by fun_prop) (pair2 (by fun_prop) (by fun_prop))
  · refine flatMapWithInput (range.comp hn) ?_
    refine app ?_ ?_
    · refine mapWithInput (range.comp (by fun_prop)) ?_
      exact mkFact (by fun_prop) (pair2 (by fun_prop) (by fun_prop))
    · refine mapWithInput (range.comp (by fun_prop)) ?_
      exact mkFact (by fun_prop) (pair2 (by fun_prop) (by fun_prop))
  · refine flatMapWithInput (range.comp hn) ?_
    refine mapWithInput (filterWithInput (range.comp (by fun_prop)) ?_) ?_
    · exact listGetDWithInput (listGetDWithInput (by fun_prop) (by fun_prop) []) (by fun_prop) false
    · exact mkFact (by fun_prop) (pair2 (by fun_prop) (by fun_prop))

theorem red_polyTime : ComputableInPolyTime red encBoolTable Spec.encMS := by
  have hq : ComputableInPolyTime (fun A : List (List Bool) => redQuery A.length) encBoolTable
      (encList Spec.encAtom) := redQuery_polyTime.comp (length_list (encList encBool))
  exact of_enc_eq (hq.prod redDB_polyTime) (fun _ => rfl)

theorem post_polyTime : ComputableInPolyTime (fun p : List (List Bool) × ℕ => p.2 - p.1.length)
    (encPair encBoolTable encNat) encNat := by
  have : ComputableInPolyTime (fun p : List (List Bool) × ℕ => p.1.length)
    (encPair encBoolTable encNat) encUnary := (length_list (encList encBool)).comp (fst _ _)
  fun_prop

end Proof
