import Proof.Program
import Spec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# The construction is polynomial-time
-/

namespace Proof

open Turing.MultiTapeTM Problem

variable {γ : Type} {encIn : γ ↪ List Bool}

@[fun_prop]
theorem cipt_atom {p : γ → ℕ} {args : γ → List ℕ} (hp : ComputableInPolyTime p encIn encNat)
    (ha : ComputableInPolyTime args encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (⟨p x, args x⟩ : Atom)) encIn Spec.encAtom :=
  (ComputableInPolyTime.prod hp ha).of_enc_eq fun _ => rfl

theorem encList_trans {α β : Type} (e : α ↪ β) (e' : β ↪ List Bool) (l : List α) :
    encList (e.trans e') l = encList e' (l.map e) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

@[fun_prop]
theorem cipt_rule {h : γ → Atom} {b : γ → List Atom}
    (hh : ComputableInPolyTime h encIn Spec.encAtom)
    (hb : ComputableInPolyTime b encIn (encList Spec.encAtom)) :
    ComputableInPolyTime (fun x => (⟨h x, b x⟩ : Rule)) encIn Spec.encRule :=
  (ComputableInPolyTime.prod hh hb).of_enc_eq fun _ => rfl

theorem cipt_instance {r : γ → List Rule} {g : γ → ℕ}
    (hr : ComputableInPolyTime r encIn (encList Spec.encRule))
    (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => (⟨r x, g x⟩ : Instance)) encIn Spec.enc :=
  (ComputableInPolyTime.prod hr hg).of_enc_eq fun _ => rfl

@[fun_prop]
theorem cipt_pH {j : γ → ℕ} (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => pH (j x)) encIn encNat :=
  ComputableInPolyTime.unary_to_binary.comp
    (show ComputableInPolyTime (fun x => Nat.pair 3 (j x)) _ _ by fun_prop)

/-- The literal encoding of patterns: unary variable and bit name, and a Boolean. -/
abbrev encLit : Lit ↪ List Bool := encPair encUnary (encPair encUnary encBool)

@[fun_prop]
theorem cipt_pLab {n : γ → ℕ} {b : γ → Bool} (hn : ComputableInPolyTime n encIn encUnary)
    (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun x => pLab (n x) (b x)) encIn encNat :=
  ComputableInPolyTime.unary_to_binary.comp
    (show ComputableInPolyTime (fun x => Nat.pair 4 (Nat.pair (n x) (b x).toNat)) _ _ by fun_prop)

@[fun_prop]
theorem cipt_nCode {j : γ → ℕ} (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => nCode (j x)) encIn encUnary := by
  unfold nCode; fun_prop

@[fun_prop]
theorem cipt_nCnt {j : γ → ℕ} (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => nCnt (j x)) encIn encUnary := by
  unfold nCnt; fun_prop

@[fun_prop]
theorem cipt_nTab {j : γ → ℕ} (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => nTab (j x)) encIn encUnary := by
  unfold nTab; fun_prop

@[fun_prop]
theorem cipt_certIdx {j : γ → ℕ} (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => certIdx (j x)) encIn encUnary := by
  unfold certIdx; fun_prop

@[fun_prop]
theorem cipt_labAtom {l : γ → Lit} (hl : ComputableInPolyTime l encIn encLit) :
    ComputableInPolyTime (fun x => labAtom (l x)) encIn Spec.encAtom := by
  have h1 : ComputableInPolyTime (fun x => (l x).1) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  unfold labAtom
  fun_prop

@[fun_prop]
theorem cipt_patRule {pat : γ → List Lit} (hp : ComputableInPolyTime pat encIn (encList encLit)) :
    ComputableInPolyTime (fun x => patRule (pat x)) encIn Spec.encRule := by
  unfold patRule
  fun_prop

/-- The encoding of the clauses, with variable indices in unary. -/
abbrev encCls : List (List (ℕ × Bool)) ↪ List Bool := encList (encList (encPair encUnary encBool))

variable {W : γ → ℕ} {init : γ → List Bool} {cls : γ → List (List (ℕ × Bool))}
  (hW : ComputableInPolyTime W encIn encUnary) (hinit : ComputableInPolyTime init encIn encBits)
  (hcls : ComputableInPolyTime cls encIn encCls)
include hW hcls

theorem cipt_bitList : ComputableInPolyTime (fun x => bitList (W x) (cls x)) encIn
    (encList encUnary) := by
  unfold bitList
  fun_prop

omit hW hcls in
theorem cipt_dupPats {bl : γ → List ℕ} (hbl : ComputableInPolyTime bl encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => dupPats (bl x)) encIn (encList (encList encLit)) := by
  unfold dupPats
  fun_prop

omit hW in
theorem cipt_clausePats : ComputableInPolyTime (fun x => clausePats (cls x)) encIn
    (encList (encList encLit)) := by
  unfold clausePats
  fun_prop

omit hcls in
theorem cipt_linkPats : ComputableInPolyTime (fun x => linkPats (W x)) encIn
    (encList (encList encLit)) := by
  unfold linkPats
  fun_prop

omit hcls in
theorem cipt_cntPatsA : ComputableInPolyTime (fun x => cntPatsA (W x)) encIn
    (encList (encList encLit)) := by
  unfold cntPatsA
  fun_prop

omit hcls in
theorem cipt_cntPatsB : ComputableInPolyTime (fun x => cntPatsB (W x)) encIn
    (encList (encList encLit)) := by
  unfold cntPatsB
  fun_prop

omit hcls in
theorem cipt_ovfPats : ComputableInPolyTime (fun x => ovfPats (W x)) encIn
    (encList (encList encLit)) := by
  unfold ovfPats
  fun_prop

theorem cipt_allPats : ComputableInPolyTime (fun x => allPats (W x) (cls x)) encIn
    (encList (encList encLit)) := by
  have := cipt_dupPats (cipt_bitList hW hcls)
  have := cipt_clausePats hcls
  have := cipt_linkPats hW
  have := cipt_cntPatsA hW
  have := cipt_cntPatsB hW
  have := cipt_ovfPats hW
  unfold allPats
  fun_prop

theorem cipt_chainRules : ComputableInPolyTime (fun x => chainRules (bitList (W x) (cls x))) encIn
    (encList Spec.encRule) := by
  have := cipt_bitList hW hcls
  unfold chainRules chainRule
  fun_prop

include hinit in
theorem cipt_inst : ComputableInPolyTime (fun x => inst (W x) (init x) (cls x)) encIn Spec.enc := by
  have h1 := cipt_bitList hW hcls
  have h2 := cipt_allPats hW hcls
  have h3 := cipt_chainRules hW hcls
  refine cipt_instance ?_ (ComputableInPolyTime.const _)
  unfold prog stepRule stopRule goalRule initRules initRule
  fun_prop

end Proof
