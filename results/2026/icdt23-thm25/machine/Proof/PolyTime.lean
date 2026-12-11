import Proof.Instance
import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite

/-!
# The full-ded is computed in polynomial time
-/

namespace Proof

open Problem Turing Turing.MultiTapeTM Spec

attribute [local fun_prop] ComputableInPolyTime.natBits

theorem comp' {α β γ : Type} {encIn : α ↪ List Bool} {encMid : β ↪ List Bool}
    {encOut : γ ↪ List Bool} {F : β → γ} {G : α → β}
    (hF : ComputableInPolyTime F encMid encOut) (hG : ComputableInPolyTime G encIn encMid) :
    ComputableInPolyTime (fun a => F (G a)) encIn encOut := hF.comp hG

section Layout

variable (k : ℕ)

theorem pt_vecT' (s : ℕ) : ComputableInPolyTime (fun m => vecT' k s m) encUnary (encList encTerm) := by
  unfold vecT'
  fun_prop

attribute [local irreducible] vecT' in
@[fun_prop] theorem pt_vecT'' (s : ℕ) {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun a => vecT' k s (f a)) encIn (encList encTerm) :=
  ((pt_vecT' k s).comp hf)

theorem pt_colA' (ts zs v : ℕ) :
    ComputableInPolyTime (fun m => colA' k m ts zs v) encUnary encAtom := by
  unfold colA'
  fun_prop

theorem pt_cT' (s c0 : ℕ) : ComputableInPolyTime (fun i => cT' k s c0 i) encUnary encTerm := by
  unfold cT'
  fun_prop

theorem pt_bitT : ComputableInPolyTime (fun p : ℕ × ℕ => bitT p.1 p.2)
    (encPair encUnary encUnary) encTerm := by
  unfold bitT
  fun_prop

theorem pt_perBit' : ComputableInPolyTime (fun p : ℕ × ℕ => perBit' k p.1 p.2)
    (encPair encUnary encUnary) (encList encAtom) := by
  have h1 := pt_cT' k
  have h2 := pt_bitT
  unfold perBit'
  fun_prop

attribute [local irreducible] colA' in
@[fun_prop] theorem pt_colA'' (ts zs v : ℕ) {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun a => colA' k (f a) ts zs v) encIn encAtom :=
  ((pt_colA' k ts zs v).comp hf)

attribute [local irreducible] cT' in
@[fun_prop] theorem pt_cT'' (s c0 : ℕ) {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun a => cT' k s c0 (f a)) encIn encTerm :=
  ((pt_cT' k s c0).comp hf)

attribute [local irreducible] perBit' in
@[fun_prop] theorem pt_perBit'' {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun a => perBit' k (f a) (g a)) encIn (encList encAtom) :=
  ((pt_perBit' k).comp (hf.prod hg))

theorem pt_lhsAtoms' : ComputableInPolyTime (fun p : ℕ × ℕ => lhsAtoms' k p.1 p.2)
    (encPair encUnary encUnary) (encList encAtom) := by
  unfold lhsAtoms'
  fun_prop

end Layout

section Machine

variable {k : ℕ} {State : Type} [Fintype State]

/-- The encoding of the tags of initial columns. -/
def encTag : (Bool × Bool × Bool × Bool × Bool) ↪ List Bool :=
  encPair encBool (encPair encBool (encPair encBool (encPair encBool encBool)))

theorem pt_initTag : ComputableInPolyTime (fun p : List Bool × ℕ => initTag p.1 p.2)
    (encPair encBits encUnary) encTag := by
  unfold initTag encTag
  fun_prop

theorem pt_initCode (q₀ : State) :
    ComputableInPolyTime (fun p : List Bool × ℕ => Term.const (initCode (k := k) q₀ (initTag p.1 p.2)))
      (encPair encBits encUnary) encTerm :=
  ComputableInPolyTime.finite_cases (tag := fun p : List Bool × ℕ => initTag p.1 p.2)
    (branch := fun t _ => Term.const (initCode (k := k) q₀ t)) pt_initTag
    (fun _ => ComputableInPolyTime.const _)

attribute [local irreducible] initCode initTag in
@[fun_prop] theorem pt_initCode' (q₀ : State) {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → List Bool} {g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encBits) (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun a => Term.const (initCode (k := k) q₀ (initTag (f a) (g a))))
      encIn encTerm :=
  comp' (F := fun p : List Bool × ℕ => Term.const (initCode (k := k) q₀ (initTag p.1 p.2)))
    (G := fun a => (f a, g a)) (pt_initCode q₀) (hf.prod hg)

theorem pt_replicate0 : ComputableInPolyTime (fun m => List.replicate m (Term.const 0))
    encUnary (encList encTerm) := by
  apply ComputableInPolyTime.replicate (count := id) (value := fun _ => Term.const 0)
  · fun_prop
  · exact ComputableInPolyTime.const _

theorem pt_bitList : ComputableInPolyTime (fun p : ℕ × ℕ => (List.range p.1).map (bitT p.2))
    (encPair encUnary encUnary) (encList encTerm) := by
  have h := pt_bitT
  fun_prop

@[fun_prop] theorem pt_replicate0' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun a => List.replicate (f a) (Term.const 0)) encIn (encList encTerm) :=
  comp' (F := fun m => List.replicate m (Term.const 0)) pt_replicate0 hf

@[fun_prop] theorem pt_bitList' {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun a => (List.range (f a)).map (bitT (g a))) encIn (encList encTerm) :=
  comp' (F := fun p : ℕ × ℕ => (List.range p.1).map (bitT p.2)) (G := fun a => (f a, g a))
    pt_bitList (hf.prod hg)

theorem pt_initAtom (q₀ : State) :
    ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => initAtom (k := k) q₀ p.1.1 p.1.2 p.2)
      (encPair (encPair encBits encUnary) encUnary) encAtom := by
  unfold initAtom
  fun_prop

attribute [local irreducible] initAtom in
@[fun_prop] theorem pt_initAtom' (q₀ : State) {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → List Bool} {g h : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encBits) (hg : ComputableInPolyTime g encIn encUnary)
    (hh : ComputableInPolyTime h encIn encUnary) :
    ComputableInPolyTime (fun a => initAtom (k := k) q₀ (f a) (g a) (h a)) encIn encAtom :=
  comp' (F := fun p : (List Bool × ℕ) × ℕ => initAtom (k := k) q₀ p.1.1 p.1.2 p.2)
    (G := fun a => ((f a, g a), h a)) (pt_initAtom q₀) ((hf.prod hg).prod hh)

attribute [local irreducible] initAtom in
theorem pt_initList (q₀ : State) {mOf : List Bool → ℕ}
    (hm : ComputableInPolyTime mOf encBits encUnary) :
    ComputableInPolyTime (fun x => (List.range (x.length + 4)).map
      (fun z => initAtom (k := k) q₀ x (mOf x) z)) encBits (encList encAtom) := by
  fun_prop

attribute [local irreducible] lhsAtoms' in
@[fun_prop] theorem pt_lhsAtomsC (k : ℕ) {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun a => lhsAtoms' k (f a) (g a)) encIn (encList encAtom) :=
  comp' (F := fun p : ℕ × ℕ => lhsAtoms' k p.1 p.2) (G := fun a => (f a, g a))
    (pt_lhsAtoms' k) (hf.prod hg)

theorem pt_accA : ComputableInPolyTime (fun m => accA k State m) encUnary encAtom := by
  unfold accA
  fun_prop

attribute [local irreducible] accA in
@[fun_prop] theorem pt_accA' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun a => accA k State (f a)) encIn encAtom :=
  comp' (F := fun m => accA k State m) pt_accA hf

attribute [local irreducible] initAtom lhsAtoms' accA colA' constTab in
/-- **The full-ded is computed in polynomial time.** -/
theorem pt_instOf (tm : MultiTapeTM k Bool State) {mOf : List Bool → ℕ}
    (hm : ComputableInPolyTime mOf encBits encUnary) :
    ComputableInPolyTime (fun x => instOf tm x (mOf x)) encBits Spec.enc := by
  have h := pt_initList (k := k) tm.q₀ hm
  have hc : ComputableInPolyTime (fun _ : List Bool => (constTab tm).map GAtom.toAtom) encBits
      (encList encAtom) := ComputableInPolyTime.const _
  have hl : ComputableInPolyTime (fun x : List Bool => lhsAtoms' k (mOf x) (x.length + 3)) encBits
      (encList encAtom) := pt_lhsAtomsC k hm (by fun_prop)
  have hr : ComputableInPolyTime (fun x : List Bool => [colA' k (mOf x) 7 8 2, accA k State (mOf x)])
      encBits (encList encAtom) := by fun_prop
  have hlhs := (hc.listAppend' h).listAppend' hl
  unfold instOf Spec.enc
  fun_prop

end Machine

end Proof
