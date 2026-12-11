import Proof.Defs

namespace Proof

open Turing.MultiTapeTM ComputableInPolyTime

abbrev encRF : RFact ↪ List Bool := encPair encNat (encList encNat)
abbrev encRE : REx ↪ List Bool := encPair (encList encRF) (encList encNat)
abbrev encRQ : RCQ ↪ List Bool := encPair (encList encNat) (encList encRF)
abbrev encRI : RInst ↪ List Bool :=
  encPair encRQ (encPair (encPair (encList encRE) (encList encRE)) encRQ)

@[fun_prop]
theorem safeB_polytime : ComputableInPolyTime safeB encRQ encBool := by
  unfold safeB
  fun_prop

/-- tuple well-formedness of one example -/
def exWF (p : ℕ × REx) : Bool :=
  decide (p.2.2.length = p.1) && p.2.2.all fun a => p.2.1.any fun f => decide (a ∈ f.2)

@[fun_prop]
theorem exWF_polytime : ComputableInPolyTime exWF (encPair encUnary encRE) encBool := by
  unfold exWF
  fun_prop

@[fun_prop]
theorem wfB_polytime : ComputableInPolyTime wfB encRI encBool := by
  have : wfB = fun R : RInst => (safeB R.1 && safeB R.2.2 &&
    decide (R.2.2.1.length = R.1.1.length) &&
    (R.2.1.1 ++ R.2.1.2).all fun e => exWF (R.1.1.length, e)) := rfl
  rw [this]
  fun_prop

/-- same symbol -/
def sameSym (p : RFact × RFact) : Bool :=
  decide (p.1.1 = p.2.1) && decide (p.1.2.length = p.2.2.length)

@[fun_prop]
theorem sameSym_polytime : ComputableInPolyTime sameSym (encPair encRF encRF) encBool := by
  unfold sameSym
  fun_prop

def symQ (p : List RFact × RFact) : Bool := p.1.any fun β => sameSym (β, p.2)

@[fun_prop]
theorem symQ_polytime : ComputableInPolyTime symQ (encPair (encList encRF) encRF) encBool := by
  unfold symQ
  fun_prop

def symE (p : List REx × RFact) : Bool := p.1.any fun e => symQ (e.1, p.2)

@[fun_prop]
theorem symE_polytime : ComputableInPolyTime symE (encPair (encList encRE) encRF) encBool := by
  unfold symE
  fun_prop

@[fun_prop]
theorem symB_polytime : ComputableInPolyTime symB encRI encBool := by
  have : symB = fun R : RInst => R.2.2.2.all fun α =>
      symQ (R.1.2, α) || symE (R.2.1.1 ++ R.2.1.2, α) := rfl
  rw [this]
  fun_prop

theorem check1_polytime (b : ℕ) : ComputableInPolyTime (check1 b) encRI encBool := by
  unfold check1
  fun_prop

abbrev encS2 : (REx × ℕ) × ℕ ↪ List Bool := encPair (encPair encRE encNat) encNat

def lk2 (p : List ((REx × ℕ) × ℕ) × (REx × ℕ)) : ℕ := lk p.1 p.2

@[fun_prop]
theorem lk2_polytime : ComputableInPolyTime lk2
    (encPair (encList encS2) (encPair encRE encNat)) encNat := by
  unfold lk2 lk
  fun_prop

def fun2 (S : List ((REx × ℕ) × ℕ)) : Bool := functional S

@[fun_prop]
theorem fun2_polytime : ComputableInPolyTime fun2 (encList encS2) encBool := by
  unfold fun2 functional
  fun_prop

def atomOK (p : (List ((REx × ℕ) × ℕ) × REx) × RFact) : Bool :=
  decide ((p.2.1, p.2.2.map fun v => lk2 (p.1.1, (p.1.2, v))) ∈ p.1.2.1)

@[fun_prop]
theorem atomOK_polytime : ComputableInPolyTime atomOK
    (encPair (encPair (encList encS2) encRE) encRF) encBool := by
  unfold atomOK
  fun_prop

def headOK (p : (List ((REx × ℕ) × ℕ) × REx) × List ℕ) : Bool :=
  decide ((p.2.map fun v => lk2 (p.1.1, (p.1.2, v))) = p.1.2.2)

@[fun_prop]
theorem headOK_polytime : ComputableInPolyTime headOK
    (encPair (encPair (encList encS2) encRE) (encList encNat)) encBool := by
  unfold headOK
  fun_prop

def homOK' (p : (RCQ × List ((REx × ℕ) × ℕ)) × REx) : Bool :=
  (p.1.1.2.all fun α => atomOK ((p.1.2, p.2), α)) && headOK ((p.1.2, p.2), p.1.1.1)

@[fun_prop]
theorem homOK'_polytime : ComputableInPolyTime homOK'
    (encPair (encPair encRQ (encList encS2)) encRE) encBool := by
  unfold homOK'
  fun_prop

theorem homOK_eq (Q : RCQ) (S : List ((REx × ℕ) × ℕ)) (e : REx) :
    homOK Q S e = homOK' ((Q, S), e) := rfl

theorem check2_polytime : ComputableInPolyTime check2
    (encPair encRI (encList encS2)) encBool := by
  have : check2 = fun p => fun2 p.2 && (exs p.1).all fun e => homOK' ((p.1.2.2, p.2), e) := rfl
  rw [this]
  unfold exs ex0
  fun_prop

theorem check4_polytime : ComputableInPolyTime check4
    (encPair encRI (encList encS2)) encBool := by
  have : check4 = fun p => fun2 p.2 && p.1.2.1.2.any fun e => homOK' ((p.1.2.2, p.2), e) := rfl
  rw [this]
  fun_prop

theorem homCands_polytime : ComputableInPolyTime (fun p : RCQ × List REx => homCands p.1 p.2)
    (encPair encRQ (encList encRE)) (encList encS2) := by
  unfold homCands vars adomR
  fun_prop

/-! ### Product -/

theorem secN_polytime {α : Type} {encA : α ↪ List Bool} (n : ℕ) :
    ∀ {γ : Type} {encIn : γ ↪ List Bool} {L : γ → List (List α)},
    ComputableInPolyTime L encIn (encList (encList encA)) →
    ComputableInPolyTime (fun x => secN n (L x)) encIn (encList (encList encA)) := by
  induction n with
  | zero => intro γ encIn L _; simp only [secN]; fun_prop
  | succ n ih =>
    intro γ encIn L hL
    simp only [secN]
    have h1 : ComputableInPolyTime (fun p : γ × α => secN n (L p.1).tail)
        (encPair encIn encA) (encList (encList encA)) := ih (by fun_prop)
    fun_prop

@[fun_prop]
theorem validC_polytime : ComputableInPolyTime validC (encList encRF) encBool := by
  unfold validC
  fun_prop

theorem combosL_polytime (n : ℕ) : ComputableInPolyTime (combosL n) (encList encRE)
    (encList (encList encRF)) := by
  unfold combosL
  have := secN_polytime (encA := encRF) (encIn := encList encRE) n
    (L := fun l : List REx => l.map Prod.fst) (by fun_prop)
  fun_prop

@[fun_prop]
theorem patom_polytime : ComputableInPolyTime patom (encList encRF)
    (encPair encNat (encList (encList encNat))) := by
  unfold patom
  fun_prop

theorem headTL_polytime : ComputableInPolyTime (fun p : ℕ × List REx => headTL p.1 p.2)
    (encPair encUnary (encList encRE)) (encList (encList encNat)) := by
  unfold headTL
  fun_prop

@[fun_prop]
theorem exsT_polytime (b : ℕ) : ComputableInPolyTime (exsT b) encRI (encList encRE) := by
  unfold exsT ex0
  fun_prop

@[fun_prop]
theorem combos_polytime (b : ℕ) : ComputableInPolyTime (combos b) encRI (encList (encList encRF)) :=
  (combosL_polytime (b + 1)).comp (exsT_polytime b)

@[fun_prop]
theorem headT_polytime (b : ℕ) : ComputableInPolyTime (headT b) encRI (encList (encList encNat)) :=
  have h : ComputableInPolyTime (fun R : RInst => (R.1.1.length, exsT b R)) encRI
      (encPair encUnary (encList encRE)) := by fun_prop
  headTL_polytime.comp h

theorem elems_polytime (b : ℕ) :
    ComputableInPolyTime (fun R => elemsL (b + 1) R.1.1.length (exsT b R)) encRI
      (encList (encList encNat)) := by
  have : (fun R => elemsL (b + 1) R.1.1.length (exsT b R)) =
      fun R => (combos b R).flatMap (fun c => (patom c).2) ++ headT b R := rfl
  rw [this]
  fun_prop

abbrev encS3 : List ℕ × ℕ ↪ List Bool := encPair (encList encNat) encNat

theorem cands3_polytime (b : ℕ) : ComputableInPolyTime (cands3 b) encRI (encList encS3) := by
  have := elems_polytime b
  unfold cands3 vars
  fun_prop

def lk3 (p : List (List ℕ × ℕ) × List ℕ) : ℕ := lk p.1 p.2

@[fun_prop]
theorem lk3_polytime : ComputableInPolyTime lk3
    (encPair (encList encS3) (encList encNat)) encNat := by
  unfold lk3 lk
  fun_prop

def fun3 (S : List (List ℕ × ℕ)) : Bool := functional S

@[fun_prop]
theorem fun3_polytime : ComputableInPolyTime fun3 (encList encS3) encBool := by
  unfold fun3 functional
  fun_prop

def atom3 (p : (List (List ℕ × ℕ) × List RFact) × List RFact) : Bool :=
  decide (((patom p.2).1, (patom p.2).2.map fun t => lk3 (p.1.1, t)) ∈ p.1.2)

@[fun_prop]
theorem atom3_polytime : ComputableInPolyTime atom3
    (encPair (encPair (encList encS3) (encList encRF)) (encList encRF)) encBool := by
  unfold atom3
  fun_prop

theorem check3_polytime (b : ℕ) : ComputableInPolyTime (check3 b)
    (encPair encRI (encList encS3)) encBool := by
  have : check3 b = fun p => fun3 p.2 &&
      ((combos b p.1).all fun c => atom3 ((p.2, p.1.2.2.2), c)) &&
      decide (((headT b p.1).map fun t => lk3 (p.2, t)) = p.1.2.2.1) := rfl
  rw [this]
  fun_prop

end Proof
