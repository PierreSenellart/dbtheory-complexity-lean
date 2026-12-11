import Proof.VerPoly4

/-!
# The edge test in polynomial time: guards, predicates and regions
-/

namespace Memb

open Turing.MultiTapeTM Problem Spec Hard

section Compose

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem c_guardB {N D : γ → ℕ} {u v : γ → List ℕ} {g : γ → ClockCond}
    (hN : ComputableInPolyTime N encIn encUnary) (hD : ComputableInPolyTime D encIn encNat)
    (hu : ComputableInPolyTime u encIn (encList encNat))
    (hv : ComputableInPolyTime v encIn (encList encNat))
    (hg : ComputableInPolyTime g encIn encClockCond) :
    ComputableInPolyTime (fun x => guardB (N x) (D x) (u x) (v x) (g x)) encIn encBool := by
  unfold guardB
  have ht : ComputableInPolyTime (fun x => ctoks (g x)) encIn (encList encCTok) := p_ctoks.comp hg
  have hin : ComputableInPolyTime (fun p : γ × CTok =>
      (ctokAtoms p.2).all (fun a => cdefB (N p.1) (u p.1) a.1)) (encPair encIn encCTok)
      encBool := by
    apply ComputableInPolyTime.allWithInput (encA := encAtom)
    · exact p_ctokAtoms
    · have hq : ComputableInPolyTime (fun q : (γ × CTok) × (ℕ × Cmp × ℕ × ℕ) => q.1.1)
          (encPair (encPair encIn encCTok) encAtom) encIn :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      exact c_cdefB (hN.comp hq) (hu.comp hq)
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have h1 := ComputableInPolyTime.allWithInput (encA := encCTok)
    (test := fun x t => (ctokAtoms t).all (fun a => cdefB (N x) (u x) a.1)) ht hin
  have hf : ComputableInPolyTime (fun p : γ × (ℕ × Cmp × ℕ × ℕ) =>
      atomB (N p.1) (D p.1) (u p.1) (v p.1) p.2) (encPair encIn encAtom) encBool := by
    have hq : ComputableInPolyTime (fun p : γ × (ℕ × Cmp × ℕ × ℕ) => p.1)
        (encPair encIn encAtom) encIn := ComputableInPolyTime.fst _ _
    exact c_atomB (hN.comp hq) (hD.comp hq) (hu.comp hq) (hv.comp hq)
      (ComputableInPolyTime.snd _ _)
  have h2 := p_evalCT (f := fun x a => atomB (N x) (D x) (u x) (v x) a) hf ht
  exact ComputableInPolyTime.bool_and.comp (h1.prod h2)

theorem c_slotIdx {names : γ → List ℕ} {A : γ → ℕ}
    (hn : ComputableInPolyTime names encIn (encList encNat))
    (hA : ComputableInPolyTime A encIn encNat) :
    ComputableInPolyTime (fun x => slotIdx (names x) (A x)) encIn (encOption encUnary) := by
  unfold slotIdx
  apply ComputableInPolyTime.findWithInput
  · exact ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encNat).comp hn)
  · have hq : ComputableInPolyTime (fun q : γ × ℕ => q.1) (encPair encIn encUnary) encIn :=
      ComputableInPolyTime.fst _ _
    have h1 : ComputableInPolyTime (fun q : γ × ℕ => (names q.1).getD q.2 0)
        (encPair encIn encUnary) encNat :=
      ComputableInPolyTime.listGetDWithInput (hn.comp hq) (ComputableInPolyTime.snd _ _) 0
    exact ComputableInPolyTime.beq h1 (hA.comp hq)

theorem c_attrB {N : γ → ℕ} {names : γ → List ℕ} {v : γ → List ℕ} {a : γ → ℕ × Cmp × ℤ × ℕ}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hn : ComputableInPolyTime names encIn (encList encNat))
    (hv : ComputableInPolyTime v encIn (encList encNat))
    (ha : ComputableInPolyTime a encIn encAttr) :
    ComputableInPolyTime (fun x => attrB (N x) (names x) (v x) (a x)) encIn encBool := by
  unfold attrB
  have hA : ComputableInPolyTime (fun x => (a x).1) encIn encNat := by fun_prop
  apply ComputableInPolyTime.optionElimWithInput (c_slotIdx hn hA) (ComputableInPolyTime.const _)
  have hq : ComputableInPolyTime (fun q : γ × ℕ => q.1) (encPair encIn encUnary) encIn :=
    ComputableInPolyTime.fst _ _
  have hs : ComputableInPolyTime (fun q : γ × ℕ => q.2) (encPair encIn encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hN' : ComputableInPolyTime (fun q : γ × ℕ => N q.1) (encPair encIn encUnary) encUnary :=
    hN.comp hq
  have hv' : ComputableInPolyTime (fun q : γ × ℕ => v q.1) (encPair encIn encUnary)
      (encList encNat) := hv.comp hq
  have f7 := c_fld_un hv' (show ComputableInPolyTime (fun q : γ × ℕ => 7 + 2 * N q.1 + 4 * q.2)
    (encPair encIn encUnary) encUnary by fun_prop)
  have f8 := c_fld_un hv' (show ComputableInPolyTime (fun q : γ × ℕ => 8 + 2 * N q.1 + 4 * q.2)
    (encPair encIn encUnary) encUnary by fun_prop)
  have f9 := c_fld_un hv' (show ComputableInPolyTime (fun q : γ × ℕ => 9 + 2 * N q.1 + 4 * q.2)
    (encPair encIn encUnary) encUnary by fun_prop)
  have f10 := c_fld_un hv' (show ComputableInPolyTime (fun q : γ × ℕ => 10 + 2 * N q.1 + 4 * q.2)
    (encPair encIn encUnary) encUnary by fun_prop)
  have ha' : ComputableInPolyTime (fun q : γ × ℕ => a q.1) (encPair encIn encUnary) encAttr :=
    ha.comp hq
  have hop : ComputableInPolyTime (fun q : γ × ℕ => (a q.1).2.1) (encPair encIn encUnary)
      encCmp := by fun_prop
  have hnum : ComputableInPolyTime (fun q : γ × ℕ => (a q.1).2.2.1) (encPair encIn encUnary)
      encIntBin := by fun_prop
  have hden' : ComputableInPolyTime (fun q : γ × ℕ => (a q.1).2.2.2) (encPair encIn encUnary)
      encNat := by fun_prop
  have hden : ComputableInPolyTime (fun q : γ × ℕ => ((a q.1).2.2.2 : ℤ)) (encPair encIn encUnary)
      encIntBin := ComputableInPolyTime.intBin_natCast.comp hden'
  have z9 : ComputableInPolyTime (fun q : γ × ℕ => (fld (v q.1) (9 + 2 * N q.1 + 4 * q.2) : ℤ))
      (encPair encIn encUnary) encIntBin := ComputableInPolyTime.intBin_natCast.comp f9
  have z10 : ComputableInPolyTime (fun q : γ × ℕ => (fld (v q.1) (10 + 2 * N q.1 + 4 * q.2) : ℤ))
      (encPair encIn encUnary) encIntBin := ComputableInPolyTime.intBin_natCast.comp f10
  have hsgn : ComputableInPolyTime (fun q : γ × ℕ =>
      if fld (v q.1) (8 + 2 * N q.1 + 4 * q.2) = 0 then (fld (v q.1) (9 + 2 * N q.1 + 4 * q.2) : ℤ)
      else -(fld (v q.1) (9 + 2 * N q.1 + 4 * q.2) : ℤ)) (encPair encIn encUnary) encIntBin := by
    have hc : ComputableInPolyTime (fun q : γ × ℕ =>
        decide (fld (v q.1) (8 + 2 * N q.1 + 4 * q.2) = 0)) (encPair encIn encUnary) encBool :=
      ComputableInPolyTime.decide_eq' f8 (ComputableInPolyTime.const _)
    have := ComputableInPolyTime.ite hc z9 (ComputableInPolyTime.intBin_neg.comp z9)
    simpa only [decide_eq_true_eq, Function.comp_def] using this
  have hx := ComputableInPolyTime.intBin_mul' hsgn hden
  have hy := ComputableInPolyTime.intBin_mul' hnum
    (ComputableInPolyTime.intBin_add' z10 (ComputableInPolyTime.const 1))
  have hcmp := c_cmpZ hop hx hy
  have hne : ComputableInPolyTime (fun q : γ × ℕ => fld (v q.1) (7 + 2 * N q.1 + 4 * q.2) != 0)
      (encPair encIn encUnary) encBool := by
    have := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.beq f7 (ComputableInPolyTime.const (0 : ℕ)))
    simpa only [bne, Function.comp_def] using this
  exact ComputableInPolyTime.bool_and.comp (hne.prod hcmp)

theorem c_predB {N : γ → ℕ} {names : γ → List ℕ} {v : γ → List ℕ} {P : γ → Pred}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hn : ComputableInPolyTime names encIn (encList encNat))
    (hv : ComputableInPolyTime v encIn (encList encNat))
    (hP : ComputableInPolyTime P encIn encPred) :
    ComputableInPolyTime (fun x => predB (N x) (names x) (v x) (P x)) encIn encBool := by
  unfold predB
  have ht : ComputableInPolyTime (fun x => ptoks (P x)) encIn (encList encPTok) := p_ptoks.comp hP
  have hf : ComputableInPolyTime (fun p : γ × ℕ => decide (fld (v p.1) 6 = p.2))
      (encPair encIn encNat) encBool := by
    have hq : ComputableInPolyTime (fun q : γ × ℕ => q.1) (encPair encIn encNat) encIn :=
      ComputableInPolyTime.fst _ _
    exact ComputableInPolyTime.decide_eq' (c_fld_bin (hv.comp hq) (ComputableInPolyTime.const _))
      (ComputableInPolyTime.snd _ _)
  have hg : ComputableInPolyTime (fun p : γ × (ℕ × Cmp × ℤ × ℕ) =>
      attrB (N p.1) (names p.1) (v p.1) p.2) (encPair encIn encAttr) encBool := by
    have hq : ComputableInPolyTime (fun q : γ × (ℕ × Cmp × ℤ × ℕ) => q.1) (encPair encIn encAttr)
        encIn := ComputableInPolyTime.fst _ _
    exact c_attrB (hN.comp hq) (hn.comp hq) (hv.comp hq) (ComputableInPolyTime.snd _ _)
  exact p_evalPT (f := fun x R => decide (fld (v x) 6 = R)) (g := fun x a => attrB (N x) (names x) (v x) a) hf hg ht

end Compose

end Memb
