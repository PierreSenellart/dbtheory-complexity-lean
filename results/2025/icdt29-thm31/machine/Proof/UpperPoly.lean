import Spec
import Proof.UpperCorrect
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap

/-!
# Polynomial-time certificates for the naive evaluation algorithm
-/

namespace FCProof.Upper

open Turing Turing.MultiTapeTM Problem Spec FCProof

@[fun_prop] theorem psym_elim_poly {γ ε : Type} {encIn : γ ↪ List Bool} {encE : ε ↪ List Bool}
    {s : γ → PSym} {g0 g1 : γ → ℕ → ε}
    (hs : ComputableInPolyTime s encIn encPSym)
    (h0 : ComputableInPolyTime (fun p : γ × ℕ => g0 p.1 p.2) (encPair encIn encNat) encE)
    (h1 : ComputableInPolyTime (fun p : γ × ℕ => g1 p.1 p.2) (encPair encIn encNat) encE) :
    ComputableInPolyTime (fun x => encPSym_elim (s x) (g0 x) (g1 x)) encIn encE :=
  (@encPSym_elim_polyTime γ ε encIn encE (fun p => g0 p.1 p.2) (fun p => g1 p.1 p.2) h0 h1).comp
    (ComputableInPolyTime.id'.prod hs)

@[fun_prop] theorem atom_elim_poly {γ ε : Type} {encIn : γ ↪ List Bool} {encE : ε ↪ List Bool}
    {s : γ → Atom} {g0 : γ → ℕ × List PSym → ε} {g1 : γ → ℕ × List ℕ → ε}
    (hs : ComputableInPolyTime s encIn encAtom)
    (h0 : ComputableInPolyTime (fun p : γ × (ℕ × List PSym) => g0 p.1 p.2)
      (encPair encIn (encPair encNat (encList encPSym))) encE)
    (h1 : ComputableInPolyTime (fun p : γ × (ℕ × List ℕ) => g1 p.1 p.2)
      (encPair encIn (encPair encNat (encList encNat))) encE) :
    ComputableInPolyTime (fun x => encAtom_elim (s x) (g0 x) (g1 x)) encIn encE :=
  (@encAtom_elim_polyTime γ ε encIn encE (fun p => g0 p.1 p.2) (fun p => g1 p.1 p.2) h0 h1).comp
    (ComputableInPolyTime.id'.prod hs)

theorem patternVars_eq (α : Pattern) :
    patternVars α = α.flatMap fun s => encPSym_elim s (fun _ => []) (fun x => [x]) := by
  induction α with
  | nil => rfl
  | cons s α ih => cases s <;> simp [patternVars, encPSym_elim, encPSym_toSum] at ih ⊢ <;> exact ih

theorem atomVars_eq (φ : Atom) :
    atomVars φ = encAtom_elim φ (fun a => a.1 :: patternVars a.2) (fun a => a.2) := by
  cases φ <;> rfl

@[fun_prop] theorem patternVars_poly {γ : Type} {encIn : γ ↪ List Bool} {α : γ → Pattern}
    (h : ComputableInPolyTime α encIn (encList encPSym)) :
    ComputableInPolyTime (fun x => patternVars (α x)) encIn (encList encNat) := by
  simp only [patternVars_eq]
  fun_prop

@[fun_prop] theorem atomVars_poly {γ : Type} {encIn : γ ↪ List Bool} {φ : γ → Atom}
    (h : ComputableInPolyTime φ encIn encAtom) :
    ComputableInPolyTime (fun x => atomVars (φ x)) encIn (encList encNat) := by
  simp only [atomVars_eq]
  fun_prop

@[fun_prop] theorem ruleVars_poly {γ : Type} {encIn : γ ↪ List Bool} {ρ : γ → Rule}
    (h : ComputableInPolyTime ρ encIn encRule) :
    ComputableInPolyTime (fun x => ruleVars (ρ x)) encIn (encList encNat) := by
  unfold ruleVars
  fun_prop

@[fun_prop] theorem factors_poly {γ : Type} {encIn : γ ↪ List Bool} {w : γ → Word}
    (h : ComputableInPolyTime w encIn (encList encNat)) :
    ComputableInPolyTime (fun x => factors (w x)) encIn (encList (encList encNat)) := by
  unfold factors
  fun_prop


@[fun_prop] theorem asgOf_poly {γ : Type} {encIn : γ ↪ List Bool} {F : γ → List Word} {c : γ → ℕ}
    {xs : γ → List Var}
    (hF : ComputableInPolyTime F encIn (encList (encList encNat)))
    (hc : ComputableInPolyTime c encIn encNat)
    (hxs : ComputableInPolyTime xs encIn (encList encNat)) :
    ComputableInPolyTime (fun x => asgOf (F x) (c x) (xs x)) encIn
      (encList (encPair encNat (encList encNat))) := by
  unfold asgOf
  have hz : ComputableInPolyTime (fun x => (xs x).zipIdx) encIn (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp hxs
  refine ComputableInPolyTime.mapWithInput (encA := encPair encNat encUnary) hz ?_
  have hF' : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => F p.1)
      (encPair encIn (encPair encNat encUnary)) (encList (encList encNat)) := by fun_prop
  have hc' : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => c p.1)
      (encPair encIn (encPair encNat encUnary)) encNat := by fun_prop
  have he : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => p.2.2)
      (encPair encIn (encPair encNat encUnary)) encUnary := by fun_prop
  have hLu : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => (F p.1).length)
      (encPair encIn (encPair encNat encUnary)) encUnary :=
    (ComputableInPolyTime.length_list _).comp hF'
  have hLb : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => (F p.1).length)
      (encPair encIn (encPair encNat encUnary)) encNat :=
    ComputableInPolyTime.length_list_binary' hF'
  have hidx : ComputableInPolyTime
      (fun p : γ × (ℕ × ℕ) => min (F p.1).length (c p.1 / (F p.1).length ^ p.2.2 % (F p.1).length))
      (encPair encIn (encPair encNat encUnary)) encUnary :=
    ComputableInPolyTime.binary_min_unary' hLu
      (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_div' hc'
        (ComputableInPolyTime.binary_pow' hLb he)) hLb)
  have hget := ComputableInPolyTime.listGetDWithInput hF' hidx []
  fun_prop

@[fun_prop] theorem substOf_poly {γ : Type} {encIn : γ ↪ List Bool} {u : γ → Var} {w : γ → Word}
    {asg : γ → List (Var × Word)} {y : γ → Var}
    (hu : ComputableInPolyTime u encIn encNat)
    (hw : ComputableInPolyTime w encIn (encList encNat))
    (hasg : ComputableInPolyTime asg encIn (encList (encPair encNat (encList encNat))))
    (hy : ComputableInPolyTime y encIn encNat) :
    ComputableInPolyTime (fun x => substOf (u x) (w x) (asg x) (y x)) encIn (encList encNat) := by
  unfold substOf
  fun_prop


theorem applySubst_eq (θ : Subst) (α : Pattern) :
    applySubst θ α = α.flatMap fun s => encPSym_elim s (fun a => [a]) (fun x => θ x) := by
  unfold applySubst
  congr 1
  funext s
  cases s <;> rfl

@[fun_prop] theorem applySubst_substOf_poly {γ : Type} {encIn : γ ↪ List Bool} {u : γ → Var}
    {w : γ → Word} {asg : γ → List (Var × Word)} {α : γ → Pattern}
    (hu : ComputableInPolyTime u encIn encNat)
    (hw : ComputableInPolyTime w encIn (encList encNat))
    (hasg : ComputableInPolyTime asg encIn (encList (encPair encNat (encList encNat))))
    (hα : ComputableInPolyTime α encIn (encList encPSym)) :
    ComputableInPolyTime (fun x => applySubst (substOf (u x) (w x) (asg x)) (α x)) encIn
      (encList encNat) := by
  simp only [applySubst_eq]
  fun_prop

theorem atomOK_eq (facts : List (RelSym × List Word)) (θ : Subst) (φ : Atom) :
    atomOK facts θ φ = encAtom_elim φ (fun a => decide (θ a.1 = applySubst θ a.2))
      (fun a => decide ((a.1, a.2.map θ) ∈ facts)) := by
  cases φ <;> rfl

@[fun_prop] theorem atomOK_substOf_poly {γ : Type} {encIn : γ ↪ List Bool}
    {facts : γ → List (RelSym × List Word)} {u : γ → Var}
    {w : γ → Word} {asg : γ → List (Var × Word)} {φ : γ → Atom}
    (hfacts : ComputableInPolyTime facts encIn (encList (encPair encNat (encList (encList encNat)))))
    (hu : ComputableInPolyTime u encIn encNat)
    (hw : ComputableInPolyTime w encIn (encList encNat))
    (hasg : ComputableInPolyTime asg encIn (encList (encPair encNat (encList encNat))))
    (hφ : ComputableInPolyTime φ encIn encAtom) :
    ComputableInPolyTime (fun x => atomOK (facts x) (substOf (u x) (w x) (asg x)) (φ x)) encIn
      encBool := by
  simp only [atomOK_eq]
  fun_prop

@[fun_prop] theorem ruleIdx_poly {γ : Type} {encIn : γ ↪ List Bool} {P : γ → Program} {c : γ → ℕ}
    (hP : ComputableInPolyTime P encIn encProgram) (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun x => ruleIdx (P x) (c x)) encIn encUnary := by
  unfold ruleIdx
  have hr : ComputableInPolyTime (fun x => (P x).rules) encIn (encList encRule) := by fun_prop
  exact ComputableInPolyTime.binary_min_unary' ((ComputableInPolyTime.length_list _).comp hr)
    (ComputableInPolyTime.binary_mod' hc (ComputableInPolyTime.length_list_binary' hr))

@[fun_prop] theorem ruleAt_poly {γ : Type} {encIn : γ ↪ List Bool} {P : γ → Program} {c : γ → ℕ}
    (hP : ComputableInPolyTime P encIn encProgram) (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun x => ruleAt (P x) (c x)) encIn encRule := by
  unfold ruleAt
  have hr : ComputableInPolyTime (fun x => (P x).rules) encIn (encList encRule) := by fun_prop
  exact ComputableInPolyTime.listGetDWithInput hr (ruleIdx_poly hP hc) dfltRule

@[fun_prop] theorem asgAt_poly {γ : Type} {encIn : γ ↪ List Bool} {P : γ → Program} {w : γ → Word}
    {c : γ → ℕ}
    (hP : ComputableInPolyTime P encIn encProgram) (hw : ComputableInPolyTime w encIn (encList encNat))
    (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun x => asgOf (factors (w x)) (c x / (P x).rules.length)
      (ruleVars (ruleAt (P x) (c x)))) encIn (encList (encPair encNat (encList encNat))) := by
  have hr : ComputableInPolyTime (fun x => (P x).rules) encIn (encList encRule) := by fun_prop
  exact asgOf_poly (factors_poly hw)
    (ComputableInPolyTime.binary_div' hc (ComputableInPolyTime.length_list_binary' hr))
    (ruleVars_poly (ruleAt_poly hP hc))


abbrev encFacts : List (RelSym × List Word) ↪ List Bool :=
  encList (encPair encNat (encList (encList encNat)))

abbrev encState : State ↪ List Bool := encPair encFacts encNat

@[fun_prop] theorem factAt_poly {γ : Type} {encIn : γ ↪ List Bool} {P : γ → Program}
    {w : γ → Word} {c : γ → ℕ}
    (hP : ComputableInPolyTime P encIn encProgram) (hw : ComputableInPolyTime w encIn (encList encNat))
    (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun x => factAt (P x) (w x) (c x)) encIn
      (encPair encNat (encList (encList encNat))) := by
  unfold factAt substAt
  have := asgAt_poly hP hw hc
  have := ruleAt_poly hP hc
  fun_prop

@[fun_prop] theorem fires_poly {γ : Type} {encIn : γ ↪ List Bool} {P : γ → Program}
    {w : γ → Word} {facts : γ → List (RelSym × List Word)} {c : γ → ℕ}
    (hP : ComputableInPolyTime P encIn encProgram) (hw : ComputableInPolyTime w encIn (encList encNat))
    (hfacts : ComputableInPolyTime facts encIn encFacts)
    (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun x => fires (P x) (w x) (facts x) (c x)) encIn encBool := by
  unfold fires substAt
  have := asgAt_poly hP hw hc
  have := ruleAt_poly hP hc
  have := ruleIdx_poly hP hc
  have := factAt_poly hP hw hc
  have hr : ComputableInPolyTime (fun x => (P x).rules) encIn (encList encRule) := by fun_prop
  have hlen := (ComputableInPolyTime.length_list _).comp hr
  fun_prop

@[fun_prop] theorem stepFn_poly {γ : Type} {encIn : γ ↪ List Bool} {P : γ → Program}
    {w : γ → Word} {s : γ → State}
    (hP : ComputableInPolyTime P encIn encProgram) (hw : ComputableInPolyTime w encIn (encList encNat))
    (hs : ComputableInPolyTime s encIn encState) :
    ComputableInPolyTime (fun x => stepFn (P x) (w x) (s x)) encIn encState := by
  unfold stepFn
  have h1 : ComputableInPolyTime (fun x => (s x).1) encIn encFacts := by fun_prop
  have h2 : ComputableInPolyTime (fun x => (s x).2) encIn encNat := by fun_prop
  have := fires_poly hP hw h1 h2
  have := factAt_poly hP hw h2
  fun_prop

end FCProof.Upper
