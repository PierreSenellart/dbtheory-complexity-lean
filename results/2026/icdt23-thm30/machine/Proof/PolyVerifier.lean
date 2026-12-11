import Proof.PolyCheck

/-!
# Polynomial time of the verifier `checkL`
-/

open Turing.MultiTapeTM

namespace Problem

local notation "ET" => Spec.encTerm
local notation "EA" => Spec.encAtom

variable {γ : Type} {encIn : γ ↪ List Bool}

@[fun_prop] theorem pt_selI (J : List ℕ) {U : γ → List Atom}
    (hU : ComputableInPolyTime U encIn (encList EA)) :
    ComputableInPolyTime (fun x => selI (U x) J) encIn (encList (encPair EA encUnary)) := by
  unfold selI
  fun_prop

theorem pt_canUnifyB : ComputableInPolyTime (fun x : Atom × Atom => canUnifyB x.1 x.2)
    (encPair EA EA) encBool := by
  unfold canUnifyB
  fun_prop

@[fun_prop] theorem pt_canUnifyB' {n a : γ → Atom}
    (hn : ComputableInPolyTime n encIn EA) (ha : ComputableInPolyTime a encIn EA) :
    ComputableInPolyTime (fun x => canUnifyB (n x) (a x)) encIn encBool := by
  have h := ComputableInPolyTime.comp pt_canUnifyB (ComputableInPolyTime.prod hn ha)
  exact h

theorem pt_unifL : ComputableInPolyTime (fun x : List Atom × Atom => unifL x.1 x.2)
    (encPair (encList EA) EA) (encList EA) := by
  unfold unifL
  fun_prop

@[fun_prop] theorem pt_unifL' {Pl : γ → List Atom} {n : γ → Atom}
    (hP : ComputableInPolyTime Pl encIn (encList EA)) (hn : ComputableInPolyTime n encIn EA) :
    ComputableInPolyTime (fun x => unifL (Pl x) (n x)) encIn (encList EA) := by
  have h := ComputableInPolyTime.comp pt_unifL (ComputableInPolyTime.prod hP hn)
  exact h

theorem pt_safeB : ComputableInPolyTime (fun x : List Atom × List Atom => safeB x.1 x.2)
    (encPair (encList EA) (encList EA)) encBool := by
  unfold safeB
  fun_prop

@[fun_prop] theorem pt_safeB' {Pl Nl : γ → List Atom}
    (hP : ComputableInPolyTime Pl encIn (encList EA)) (hN : ComputableInPolyTime Nl encIn (encList EA)) :
    ComputableInPolyTime (fun x => safeB (Pl x) (Nl x)) encIn encBool := by
  have h := ComputableInPolyTime.comp pt_safeB (ComputableInPolyTime.prod hP hN)
  exact h

/-- Encoding of the inputs of the verifier on lists. -/
abbrev encCIn : (List Atom × List Atom) × List (List (Term × Term)) ↪ List Bool :=
  encPair (encPair (encList EA) (encList EA)) (encList (encList (encPair ET ET)))

theorem pt_checkL (k : ℕ) : ComputableInPolyTime (checkL k) encCIn encBool := by
  unfold checkL
  fun_prop

end Problem
