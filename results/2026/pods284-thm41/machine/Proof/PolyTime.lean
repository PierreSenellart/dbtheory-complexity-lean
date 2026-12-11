import Proof.Solve
import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Complexity.Problems.Permanent.Valiant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import Spec
import Proof.Sort

/-! Polynomial-time computability of the pieces of the reduction. -/

namespace Proof

open Turing.MultiTapeTM Cslib.Complexity

variable {γ : Type} {input : γ ↪ List Bool}

theorem entry_polyTime : ComputableInPolyTime (fun p : List (List Bool) × ℕ × ℕ => entry p.1 p.2.1 p.2.2)
    (encPair encBoolTable (encPair encUnary encUnary)) encBool := by
  unfold entry
  fun_prop

@[fun_prop]
theorem entry_polyTime' {t : γ → List (List Bool)} {i j : γ → ℕ}
    (ht : ComputableInPolyTime t input encBoolTable) (hi : ComputableInPolyTime i input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun x => entry (t x) (i x) (j x)) input encBool :=
  entry_polyTime.comp (ht.prod (hi.prod hj))

theorem elist_polyTime : ComputableInPolyTime elist encBoolTable (encList (encPair encUnary encUnary)) := by
  unfold elist
  fun_prop

@[fun_prop]
theorem elist_polyTime' {t : γ → List (List Bool)} (ht : ComputableInPolyTime t input encBoolTable) :
    ComputableInPolyTime (fun x => elist (t x)) input (encList (encPair encUnary encUnary)) :=
  elist_polyTime.comp ht

theorem reps_polyTime : ComputableInPolyTime reps encBoolTable encUnary := by
  unfold reps
  fun_prop

@[fun_prop]
theorem reps_polyTime' {t : γ → List (List Bool)} (ht : ComputableInPolyTime t input encBoolTable) :
    ComputableInPolyTime (fun x => reps (t x)) input encUnary :=
  reps_polyTime.comp ht

theorem Dval_polyTime : ComputableInPolyTime Dval encBoolTable encUnary := by
  unfold Dval
  fun_prop

@[fun_prop]
theorem Dval_polyTime' {t : γ → List (List Bool)} (ht : ComputableInPolyTime t input encBoolTable) :
    ComputableInPolyTime (fun x => Dval (t x)) input encUnary :=
  Dval_polyTime.comp ht

theorem vcopies_polyTime : ComputableInPolyTime vcopies encBoolTable (encList encUnary) := by
  unfold vcopies
  fun_prop

@[fun_prop]
theorem vcopies_polyTime' {t : γ → List (List Bool)} (ht : ComputableInPolyTime t input encBoolTable) :
    ComputableInPolyTime (fun x => vcopies (t x)) input (encList encUnary) :=
  vcopies_polyTime.comp ht

theorem incid_polyTime : ComputableInPolyTime incid encBoolTable (encList (encPair encUnary encUnary)) := by
  unfold incid
  fun_prop

@[fun_prop]
theorem incid_polyTime' {t : γ → List (List Bool)} (ht : ComputableInPolyTime t input encBoolTable) :
    ComputableInPolyTime (fun x => incid (t x)) input (encList (encPair encUnary encUnary)) :=
  incid_polyTime.comp ht


section Codes

variable {Q : Problem.CQ} (W : Witness Q)

theorem evalTerm_polyTime' (t : Problem.Term) {a b : γ → ℕ}
    (ha : ComputableInPolyTime a input encUnary) (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => Problem.CQ.evalTerm (assign W (a x) (b x)) t) input encNat := by
  cases t with
  | const c => exact ComputableInPolyTime.const c
  | var v =>
    simp only [Problem.CQ.evalTerm, assign]
    by_cases h1 : v = W.x
    · simp only [h1, ite_true]; exact ComputableInPolyTime.unary_to_binary.comp ha
    · by_cases h2 : v = W.y
      · have : (fun x => if v = W.x then a x else if v = W.y then b x else 0) = b := by
          funext x; rw [if_neg h1, if_pos h2]
        rw [this]; exact ComputableInPolyTime.unary_to_binary.comp hb
      · have : (fun x => if v = W.x then a x else if v = W.y then b x else 0) = fun _ => 0 := by
          funext x; rw [if_neg h1, if_neg h2]
        rw [this]; exact ComputableInPolyTime.const 0

/-- The code of a fact. -/
def code (j : Fin Q.body.length) (a b : ℕ) : List Bool := Spec.encFact (fact W j a b)

theorem code_eq (j : Fin Q.body.length) (a b : ℕ) :
    code W j a b = encPair encNat (encList encNat)
      ((Q.body.get j).rel, (Q.body.get j).args.map (Problem.CQ.evalTerm (assign W a b))) := rfl

@[fun_prop]
theorem code_polyTime' (j : Fin Q.body.length) {a b : γ → ℕ}
    (ha : ComputableInPolyTime a input encUnary) (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => code W j (a x) (b x)) input encBits := by
  simp only [code_eq]
  apply ComputableInPolyTime.encoding_comp
  refine (ComputableInPolyTime.const _).prod ?_
  exact ComputableInPolyTime.mapConst _ fun t _ => evalTerm_polyTime' W t ha hb

end Codes


section Sorting

theorem lt'_polyTime : ComputableInPolyTime (fun p : List Bool × List Bool => lt' p.1 p.2)
    (encPair encBits encBits) encBool := by
  unfold lt'
  have h := ComputableInPolyTime.bits_lex_le.comp
    ((ComputableInPolyTime.snd encBits encBits).prod (ComputableInPolyTime.fst encBits encBits))
  fun_prop

@[fun_prop]
theorem lt'_polyTime' {d c : γ → List Bool} (hd : ComputableInPolyTime d input encBits)
    (hc : ComputableInPolyTime c input encBits) :
    ComputableInPolyTime (fun x => lt' (d x) (c x)) input encBool :=
  lt'_polyTime.comp (hd.prod hc)

theorem rank_polyTime : ComputableInPolyTime (fun p : List (List Bool) × List Bool => rank p.1 p.2)
    (encPair (encList encBits) encBits) encUnary := by
  unfold rank
  fun_prop

@[fun_prop]
theorem rank_polyTime' {l : γ → List (List Bool)} {c : γ → List Bool}
    (hl : ComputableInPolyTime l input (encList encBits)) (hc : ComputableInPolyTime c input encBits) :
    ComputableInPolyTime (fun x => rank (l x) (c x)) input encUnary :=
  rank_polyTime.comp (hl.prod hc)

theorem mySort_polyTime : ComputableInPolyTime mySort (encList encBits) (encList encBits) := by
  unfold mySort
  fun_prop

@[fun_prop]
theorem mySort_polyTime' {l : γ → List (List Bool)} (hl : ComputableInPolyTime l input (encList encBits)) :
    ComputableInPolyTime (fun x => mySort (l x)) input (encList encBits) :=
  mySort_polyTime.comp hl

end Sorting


section Request

variable {Q : Problem.CQ} (W : Witness Q)

/-- The codes of the endogenous facts of the `m`-th instance. -/
def endoCodes (A : List (List Bool)) (m : ℕ) : List (List Bool) :=
  (vcopies A ++ (List.range (m + 1)).map fun k => Nat.pair (2 * A.length + k) 0).map
      (fun a => code W W.i1 a 0) ++
    ((elist A).map fun e => Nat.pair e.1 e.2).map fun b => code W W.i3 0 b

/-- The codes of the exogenous facts of the `m`-th instance. -/
def exoCodes (A : List (List Bool)) (m : ℕ) : List (List Bool) :=
  [Nat.pair A.length 0].map (fun b => code W W.i3 0 b) ++
    (others W).flatMap fun j =>
      (incid A ++ (List.range (m + 1)).map fun k =>
        (Nat.pair (2 * A.length + k) 0, Nat.pair A.length 0)).map fun e => code W j e.1 e.2

/-- The data written by `Spec.enc` for the `m`-th instance. -/
def instData (A : List (List Bool)) (m : ℕ) : List (List Bool) × (List (List Bool) × List Bool) :=
  (mySort (endoCodes W A m), (mySort (exoCodes W A m), code W W.i1 (Nat.pair (2 * A.length) 0) 0))

/-- The encoding of that data. -/
abbrev encData : List (List Bool) × (List (List Bool) × List Bool) ↪ List Bool :=
  encPair (encList encBits) (encPair (encList encBits) encBits)

theorem instData_polyTime : ComputableInPolyTime (fun p : List (List Bool) × ℕ => instData W p.1 p.2)
    (encPair encBoolTable encUnary) encData := by
  unfold instData endoCodes exoCodes
  fun_prop

end Request

end Proof
