import Proof.VerPoly6

/-!
# The edge test and the verifier in polynomial time
-/

namespace Memb

open Turing.MultiTapeTM Problem Spec Hard

section Compose

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem cand {f g : γ → Bool} (hf : ComputableInPolyTime f encIn encBool)
    (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x => f x && g x) encIn encBool :=
  ComputableInPolyTime.bool_and.comp (hf.prod hg)

theorem cor {f g : γ → Bool} (hf : ComputableInPolyTime f encIn encBool)
    (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x => f x || g x) encIn encBool :=
  ComputableInPolyTime.bool_or.comp (hf.prod hg)

theorem cnot {f : γ → Bool} (hf : ComputableInPolyTime f encIn encBool) :
    ComputableInPolyTime (fun x => !f x) encIn encBool :=
  ComputableInPolyTime.bool_not.comp hf

theorem c_edgeB {N D K : γ → ℕ} {names : γ → List ℕ} {trans : γ → List Transition}
    {u v : γ → List ℕ}
    (hN : ComputableInPolyTime N encIn encUnary) (hD : ComputableInPolyTime D encIn encNat)
    (hK : ComputableInPolyTime K encIn encNat)
    (hn : ComputableInPolyTime names encIn (encList encNat))
    (ht : ComputableInPolyTime trans encIn (encList encTransition))
    (hu : ComputableInPolyTime u encIn (encList encNat))
    (hv : ComputableInPolyTime v encIn (encList encNat)) :
    ComputableInPolyTime (fun x => edgeB (N x) (D x) (K x) (names x) (trans x) (u x) (v x))
      encIn encBool := by
  have fu0 := c_fld_bin hu (ComputableInPolyTime.const (encIn := encIn) 0)
  have fv0 := c_fld_bin hv (ComputableInPolyTime.const (encIn := encIn) 0)
  have fv1 := c_fld_bin hv (ComputableInPolyTime.const (encIn := encIn) 1)
  have fv2 := c_fld_bin hv (ComputableInPolyTime.const (encIn := encIn) 2)
  have fv3 := c_fld_bin hv (ComputableInPolyTime.const (encIn := encIn) 3)
  have fv4 := c_fld_bin hv (ComputableInPolyTime.const (encIn := encIn) 4)
  have fv5 := c_fld_bin hv (ComputableInPolyTime.const (encIn := encIn) 5)
  have fu1 := c_fld_bin hu (ComputableInPolyTime.const (encIn := encIn) 1)
  have fu2 := c_fld_bin hu (ComputableInPolyTime.const (encIn := encIn) 2)
  have hτ : ComputableInPolyTime (fun x => (trans x).getD (fld (v x) 3) dfltT) encIn
      encTransition := ComputableInPolyTime.listGetD_binary dfltT ht fv3
  have hτ' : ComputableInPolyTime (fun x => (trans x).getD (fld (v x) 4) dfltT) encIn
      encTransition := ComputableInPolyTime.listGetD_binary dfltT ht fv4
  have hlen : ComputableInPolyTime (fun x => (trans x).length) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.length_list _).comp ht)
  have src : ComputableInPolyTime (fun x => ((trans x).getD (fld (v x) 3) dfltT).src) encIn
      encNat := by fun_prop
  have src' : ComputableInPolyTime (fun x => ((trans x).getD (fld (v x) 4) dfltT).src) encIn
      encNat := by fun_prop
  have dst : ComputableInPolyTime (fun x => ((trans x).getD (fld (v x) 3) dfltT).dst) encIn
      encNat := by fun_prop
  have dst' : ComputableInPolyTime (fun x => ((trans x).getD (fld (v x) 4) dfltT).dst) encIn
      encNat := by fun_prop
  have lab : ComputableInPolyTime (fun x => ((trans x).getD (fld (v x) 3) dfltT).labels) encIn
      encFinsetNat := by fun_prop
  have lab' : ComputableInPolyTime (fun x => ((trans x).getD (fld (v x) 4) dfltT).labels) encIn
      encFinsetNat := by fun_prop
  have res : ComputableInPolyTime (fun x => ((trans x).getD (fld (v x) 3) dfltT).resets) encIn
      encFinsetNat := by fun_prop
  have res' : ComputableInPolyTime (fun x => ((trans x).getD (fld (v x) 4) dfltT).resets) encIn
      encFinsetNat := by fun_prop
  have pr : ComputableInPolyTime (fun x => ((trans x).getD (fld (v x) 3) dfltT).pred) encIn
      encPred := by fun_prop
  have pr' : ComputableInPolyTime (fun x => ((trans x).getD (fld (v x) 4) dfltT).pred) encIn
      encPred := by fun_prop
  have gd : ComputableInPolyTime (fun x => ((trans x).getD (fld (v x) 3) dfltT).guard) encIn
      encClockCond := by fun_prop
  have gd' : ComputableInPolyTime (fun x => ((trans x).getD (fld (v x) 4) dfltT).guard) encIn
      encClockCond := by fun_prop
  have hp := c_predB hN hn hv pr
  have hp' := c_predB hN hn hv pr'
  have hg := c_guardB hN hD hu hv gd
  have hg' := c_guardB hN hD hu hv gd'
  have hr := c_rrB hN hK res hu hv
  have eqL := ComputableInPolyTime.decide_eq' lab lab'
  have eqR := ComputableInPolyTime.decide_eq' res res'
  have b0 := ComputableInPolyTime.beq fu0 (ComputableInPolyTime.const (0 : ℕ))
  have b1 := ComputableInPolyTime.binary_lt' fv3 hlen
  have b2 := ComputableInPolyTime.binary_lt' fv4 hlen
  have b3 := ComputableInPolyTime.beq src fu1
  have b4 := ComputableInPolyTime.beq src' fu2
  have b5 := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const (0 : ℕ)) fv5
  have c0 := ComputableInPolyTime.beq fv0 (ComputableInPolyTime.const (0 : ℕ))
  have c1 := ComputableInPolyTime.beq fv0 (ComputableInPolyTime.const (1 : ℕ))
  have c2 := ComputableInPolyTime.beq fv0 (ComputableInPolyTime.const (2 : ℕ))
  have d1 := ComputableInPolyTime.beq fu0 (ComputableInPolyTime.const (1 : ℕ))
  have e1 := ComputableInPolyTime.beq dst fv1
  have e2 := ComputableInPolyTime.beq dst' fv2
  unfold edgeB stepB
  exact cor (cand (cand (cand (cand (cand (cand (cand (cand (cand (cand (cand b0 b1) b2) b3) b4)
    eqL) b5) hp) hp') hg) hg') (cor (cand (cand (cand (cand c0 eqR) e1) e2) hr)
      (cand c1 (cnot eqR)))) (cand d1 c2)

end Compose

end Memb
