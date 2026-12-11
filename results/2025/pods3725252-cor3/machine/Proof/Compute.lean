import Proof.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime

/-! # The reduction is computable in polynomial time -/

open Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity

namespace MCSRed

theorem pad_polyTime : ComputableInPolyTime pad encCNF encCNF := by
  unfold pad encCNF; fun_prop

@[fun_prop] theorem pad_polyTime' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → CNF ℕ}
    (hf : ComputableInPolyTime f encIn encCNF) :
    ComputableInPolyTime (fun x => pad (f x)) encIn encCNF := pad_polyTime.comp hf

theorem vars_polyTime : ComputableInPolyTime vars encCNF (encList encNat) := by
  unfold vars encCNF; fun_prop

@[fun_prop] theorem vars_polyTime' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → CNF ℕ}
    (hf : ComputableInPolyTime f encIn encCNF) :
    ComputableInPolyTime (fun x => vars (f x)) encIn (encList encNat) := vars_polyTime.comp hf

theorem R_polyTime : ComputableInPolyTime R (encList encNat) (encList encNat) := by
  unfold R pr; fun_prop

@[fun_prop] theorem R_polyTime' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List ℕ}
    (hf : ComputableInPolyTime f encIn (encList encNat)) :
    ComputableInPolyTime (fun x => R (f x)) encIn (encList encNat) := R_polyTime.comp hf

theorem S0_polyTime : ComputableInPolyTime S0 (encList encNat) (encList encNat) := by
  unfold S0 pr; fun_prop

@[fun_prop] theorem S0_polyTime' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List ℕ}
    (hf : ComputableInPolyTime f encIn (encList encNat)) :
    ComputableInPolyTime (fun x => S0 (f x)) encIn (encList encNat) := S0_polyTime.comp hf

theorem lit_polyTime : ComputableInPolyTime (fun p : Clause ℕ × ℕ => lit p.1 p.2)
   (encPair (encList (encPair encNat encBool)) encNat) (encList encNat) := by
  unfold lit; fun_prop

@[fun_prop] theorem lit_polyTime' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → Clause ℕ}
    {g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn (encList (encPair encNat encBool)))
    (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => lit (f x) (g x)) encIn (encList encNat) :=
  lit_polyTime.comp (hf.prod hg)

theorem clauseStr_polyTime : ComputableInPolyTime (fun p : List ℕ × Clause ℕ => clauseStr p.1 p.2)
   (encPair (encList encNat) (encList (encPair encNat encBool))) (encList encNat) := by
  unfold clauseStr; fun_prop

@[fun_prop] theorem clauseStr_polyTime' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List ℕ}
    {g : γ → Clause ℕ}
    (hf : ComputableInPolyTime f encIn (encList encNat))
    (hg : ComputableInPolyTime g encIn (encList (encPair encNat encBool))) :
    ComputableInPolyTime (fun x => clauseStr (f x) (g x)) encIn (encList encNat) :=
  clauseStr_polyTime.comp (hf.prod hg)

theorem stringsOf_polyTime : ComputableInPolyTime (fun p : List ℕ × CNF ℕ => stringsOf p.1 p.2)
   (encPair (encList encNat) encCNF) (encList (encList encNat)) := by
  unfold stringsOf encCNF; fun_prop

@[fun_prop] theorem stringsOf_polyTime' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List ℕ}
    {g : γ → CNF ℕ}
    (hf : ComputableInPolyTime f encIn (encList encNat))
    (hg : ComputableInPolyTime g encIn encCNF) :
    ComputableInPolyTime (fun x => stringsOf (f x) (g x)) encIn (encList (encList encNat)) :=
  ComputableInPolyTime.comp' (f := fun p : List ℕ × CNF ℕ => stringsOf p.1 p.2)
    (g := fun x => (f x, g x)) stringsOf_polyTime (hf.prod hg)

theorem out_polyTime : ComputableInPolyTime out encCNF Spec.encPairForm := by
  unfold out Spec.encPairForm Spec.encStrings; fun_prop

/-! ### The list of strings is already sorted, so it is what `Spec.enc` writes -/

theorem pairwise_zipIdx_map (G : Clause ℕ → List ℕ) :
    ∀ (ψ : CNF ℕ) (n : ℕ),
      ((ψ.zipIdx n).map (fun p => (2 * p.2 + 3) :: G p.1)).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | a :: ψ, n => by
    rw [List.zipIdx_cons, List.map_cons, List.pairwise_cons]
    refine ⟨?_, pairwise_zipIdx_map G ψ (n + 1)⟩
    intro b hb
    obtain ⟨⟨c, i⟩, hq, rfl⟩ := List.mem_map.1 hb
    have := (List.mem_zipIdx hq).1
    exact List.cons_lt_cons_of_lt (by omega)

theorem pairwise_stringsOf (Vs : List ℕ) (ψ : CNF ℕ) : (stringsOf Vs ψ).Pairwise (· < ·) := by
  unfold stringsOf
  rw [List.pairwise_cons]
  refine ⟨?_, pairwise_zipIdx_map _ ψ 0⟩
  intro b hb
  obtain ⟨⟨c, i⟩, _, rfl⟩ := List.mem_map.1 hb
  exact List.cons_lt_cons_of_lt (by omega)

theorem sort_toFinset_of_lt {L : List (List ℕ)} (h : L.Pairwise (· < ·)) :
    Spec.sortedStrings L.toFinset = L :=
  (List.toFinset_sort (· ≤ ·) (h.imp ne_of_lt)).2 (h.imp le_of_lt)

theorem enc_red (φ : CNF ℕ) : Spec.enc (red φ) = Spec.encPairForm (out φ) := by
  show Spec.encPairForm (Spec.toPair (red φ)) = Spec.encPairForm (out φ)
  congr 1
  unfold Spec.toPair red
  have : (out φ).1.Pairwise (· < ·) := by
    unfold out; split
    · exact pairwise_stringsOf _ _
    · exact List.Pairwise.nil
  rw [sort_toFinset_of_lt this]

theorem red_polyTime : ComputableInPolyTime red encCNF Spec.enc :=
  out_polyTime.of_enc_eq enc_red

end MCSRed
