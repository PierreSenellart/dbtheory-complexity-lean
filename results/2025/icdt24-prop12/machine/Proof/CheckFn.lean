import Proof.Growth

/-!
# The verifier and its polynomial-time certificate
-/

namespace Proof

open Problem Spec Turing.MultiTapeTM

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem inst_polyTime' {fE : γ → List Entry} {fS : γ → List PTok}
    (hE : ComputableInPolyTime fE encIn (encList encE))
    (hS : ComputableInPolyTime fS encIn (encList encPTok)) :
    ComputableInPolyTime (fun x => inst (fE x) (fS x)) encIn encSt := by
  unfold inst
  have hR : ComputableInPolyTime (fun x => (fS x).reverse) encIn (encList encPTok) :=
    (ComputableInPolyTime.listReverse _).comp hS
  refine ComputableInPolyTime.foldlWith_of_bounded_growth (encA := encPTok)
    (encL := encList encPTok) (encP := encList encE) (encB := encSt)
    (par := fE) (list := fun x => (fS x).reverse) (init := fun _ => []) (step := istep)
    hE hR (ComputableInPolyTime.const _) istep_polyTime
    (growth := fun x => 16 * ((encList encE (fE x)).length + (encList encPTok (fS x)).length) + 60)
    ?_ ?_
  · exact ((PolyBounded.const 16).mul (hE.polyBounded_length.add hS.polyBounded_length)).add
      (PolyBounded.const 60)
  · intro x st tok htok
    have h1 := istep_growth (fE x) st tok
    have h2 := length_le_encList_of_mem encPTok (List.mem_reverse.1 htok)
    have h3 : (encPTok tok).length = 2 * tok.1.length + 1 + (encNat tok.2).length := by
      simp [encPTok]
    have h4 : (encSt (istep (fE x) st tok)).length =
        (encList (encList (encList encTTok)) (istep (fE x) st tok)).length := rfl
    have h5 : (encSt st).length = (encList (encList (encList encTTok)) st).length := rfl
    rw [h4, h5]
    nlinarith

theorem validA_polyTime' {f : γ → List ℕ}
    (hf : ComputableInPolyTime f encIn (encList encNat)) :
    ComputableInPolyTime (fun x => validA (f x)) encIn encBool := by
  unfold validA
  have hstep : ComputableInPolyTime (fun p : (ℕ × Bool) × ℕ => vstep p.1 p.2)
      (encPair (encPair encNat encBool) encNat) (encPair encNat encBool) := by
    unfold vstep
    have a1 : ComputableInPolyTime (fun p : (ℕ × Bool) × ℕ => p.1.1)
        (encPair (encPair encNat encBool) encNat) encNat := by fun_prop
    have a2 : ComputableInPolyTime (fun p : (ℕ × Bool) × ℕ => p.2)
        (encPair (encPair encNat encBool) encNat) encNat := by fun_prop
    have a3 : ComputableInPolyTime (fun p : (ℕ × Bool) × ℕ => p.1.2)
        (encPair (encPair encNat encBool) encNat) encBool := by fun_prop
    have b1 := ComputableInPolyTime.binary_sub' a1 (ComputableInPolyTime.const 1)
    have b2 := ComputableInPolyTime.binary_add' b1 a2
    have b3 := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) a1
    have b4 := ComputableInPolyTime.bool_and' a3 b3
    exact ComputableInPolyTime.prod b2 b4
  have hfold : ComputableInPolyTime (fun x => (f x).foldl vstep (1, true)) encIn
      (encPair encNat encBool) := by
    refine ComputableInPolyTime.foldlWith_of_bounded_growth (encA := encNat)
      (encL := encList encNat) (encP := encBool) (encB := encPair encNat encBool)
      (par := fun _ => true) (list := f) (init := fun _ => (1, true))
      (step := fun _ s k => vstep s k)
      (ComputableInPolyTime.const _) hf (ComputableInPolyTime.const _) ?_
      (growth := fun x => 2 * (encList encNat (f x)).length + 2) ?_ ?_
    · have h := ComputableInPolyTime.comp hstep
        ((ComputableInPolyTime.snd' (ComputableInPolyTime.fst (encPair encBool
          (encPair encNat encBool)) encNat)).prod (ComputableInPolyTime.snd _ _))
      exact h
    · exact ((PolyBounded.const 2).mul hf.polyBounded_length).add (PolyBounded.const 2)
    · intro x s k hk
      have h1 := vstep_growth s k
      have h2 := length_le_encList_of_mem encNat hk
      omega
  have h1 : ComputableInPolyTime (fun x => ((f x).foldl vstep (1, true)).2) encIn encBool :=
    ComputableInPolyTime.snd' hfold
  have h2 : ComputableInPolyTime (fun x => ((f x).foldl vstep (1, true)).1) encIn encNat :=
    ComputableInPolyTime.fst' hfold
  have h3 := ComputableInPolyTime.decide_eq' h2 (ComputableInPolyTime.const 0)
  exact ComputableInPolyTime.bool_and' h1 h3

end Proof

namespace Proof

open Problem Spec Turing.MultiTapeTM

/-- Witnesses: the preorder position of the matched node and the values of the variables. -/
abbrev W := ℕ × List Entry

abbrev encW : W ↪ List Bool := encPair encUnary (encList encE)

/-- The decoder of witnesses. -/
def decW : Decoder encW :=
  Decoder.pair Decoder.unary (Decoder.list (Decoder.pair Decoder.bits
    (Decoder.list (Decoder.list (Decoder.pair Decoder.nat Decoder.nat)))))

/-- Tree- and interval-variable tokens are leaves. -/
def wfB (S : List PTok) : Bool := S.all fun t => !t.1.headD false || decide (t.2 = 0)

/-- All labels are of the form `plabelBits`. -/
def canonAll (S : List PTok) : Bool := S.all fun t => canonB t.1

/-- Every variable of the head occurs in the body. -/
def headVarsB (S S' : List PTok) : Bool :=
  S'.all fun t => !isVarB t.1 || S.any fun u => decide (u.1 = t.1)

/-- The trees of the witness are well formed. -/
def entriesValid (E : List Entry) : Bool :=
  E.all fun e => e.2.all fun L => validA (L.map Prod.snd)

/-- The root of a serialised pattern is an interval variable. -/
def rootIntB (S : List PTok) : Bool := isIntB (S.headD ([], 0)).1

/-- The four token lists are serialisations of trees with canonical labels, satisfying the
syntactic conditions. -/
def syntaxB (x : X) : Bool :=
  validA (x.1.map Prod.snd) && validA (x.2.1.map Prod.snd) && validA (x.2.2.1.map Prod.snd) &&
    validA (x.2.2.2.map Prod.snd) && canonAll x.1 && canonAll x.2.1 && wfB x.1 && wfB x.2.1 &&
    headVarsB x.1 x.2.1

/-- The matching part of the check. -/
def matchB (S S' : List PTok) (T T' : List TTok) (p : ℕ) (E : List Entry) : Bool :=
  decide (inst E S = [[theTree (inst E S)]]) && decide (inst E S' = [[theTree (inst E S')]]) &&
    (!rootIntB S || decide (0 < p)) && (!rootIntB S' || decide (0 < p)) &&
    decide (T = T.take p ++ theTree (inst E S) ++ T.drop (p + (theTree (inst E S)).length)) &&
    decide (T' = T.take p ++ theTree (inst E S') ++ T.drop (p + (theTree (inst E S)).length))

/-- The verifier. -/
def checkF (q : X × W) : Bool :=
  syntaxB q.1 && entriesValid q.2.2 &&
    matchB q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.1 q.2.2

end Proof
