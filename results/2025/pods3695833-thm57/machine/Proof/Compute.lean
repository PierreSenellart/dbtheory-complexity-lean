import Proof.RedPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

namespace Thm57

def unp (n : ℕ) : ℕ × ℕ :=
  if n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n then (n - Nat.sqrt n * Nat.sqrt n, Nat.sqrt n)
  else (Nat.sqrt n, n - Nat.sqrt n * Nat.sqrt n - Nat.sqrt n)

theorem unp_eq (n : ℕ) : unp n = Nat.unpair n := by
  simp [unp, Nat.unpair]

theorem unpair_polyTime : ComputableInPolyTime Nat.unpair encNat (encPair encNat encNat) := by
  have h : ComputableInPolyTime unp encNat (encPair encNat encNat) := by
    unfold unp; polytime
  have e : unp = Nat.unpair := funext unp_eq
  rw [← e]; exact h

attribute [local fun_prop] unpair_polyTime

@[fun_prop] theorem dropLast_polyTime :
    ComputableInPolyTime (fun w : List Bool => w.dropLast) encBits encBits := by
  have h : ComputableInPolyTime (fun w : List Bool => w.take (w.length - 1)) encBits encBits := by
    fun_prop
  simpa [List.dropLast_eq_take] using h

theorem blk_polyTime : ComputableInPolyTime blk encNat encNat := by unfold blk; polytime
theorem ix_polyTime : ComputableInPolyTime ix encNat encNat := by unfold ix; polytime
attribute [local fun_prop] blk_polyTime ix_polyTime

theorem decKey_polyTime : ComputableInPolyTime decKey encNat encCNF := by
  unfold decKey; polytime
attribute [local fun_prop] decKey_polyTime

theorem NN_polyTime : ComputableInPolyTime NN encNat encNat := by unfold NN; polytime
theorem kind_polyTime : ComputableInPolyTime (fun p : ℕ × ℕ => kind p.1 p.2)
    (encPair encNat encNat) encNat := by unfold kind; polytime
theorem eq_polyTime : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2))
    (encPair encNat encNat) encBool := by polytime

attribute [local fun_prop] NN_polyTime kind_polyTime

theorem cl_polyTime : ComputableInPolyTime cl encNat encNat := by unfold cl; polytime
theorem pt_polyTime : ComputableInPolyTime pt encNat encNat := by
  have h : ComputableInPolyTime (fun n => ix n - 5 * (ix n / 5)) encNat encNat := by polytime
  have e : (fun n => ix n - 5 * (ix n / 5)) = pt := funext fun n => by unfold pt; omega
  rwa [e] at h
theorem base_polyTime : ComputableInPolyTime base encNat encNat := by unfold base; polytime
theorem Mn_polyTime : ComputableInPolyTime Mn encNat encNat := by unfold Mn; polytime
theorem Qd_polyTime : ComputableInPolyTime Qd encNat encNat := by unfold Qd; polytime
attribute [local fun_prop] cl_polyTime pt_polyTime base_polyTime Mn_polyTime Qd_polyTime

theorem Unum_polyTime : ComputableInPolyTime (fun p : ℕ × ℕ => Unum p.1 p.2)
    (encPair encNat encNat) encNat := by
  unfold Unum; polytime

attribute [local fun_prop] Unum_polyTime

/-! ### The program -/

def validB (n : ℕ) : Bool := decide (ix n < 5 * NN (blk n))

def SigL (l : List ℕ) : ℕ := (l.map fun a => (l.map fun b => Unum a b).sum).sum

def wbitsL (x : ℕ) (l : List ℕ) : List Bool :=
  (List.range (NN x)).map fun i =>
    !(l.contains (Nat.pair x (5 * i)) && l.contains (Nat.pair x (5 * i + 1)))

def allBlk (l : List ℕ) : Bool := l.all (fun a => validB a && decide (blk a = blk (l.headD 0)))

def goodL (l : List ℕ) : Bool :=
  bif allBlk l then
    decide (l.length = 4 * NN (blk (l.headD 0))) &&
      (decide (sig2 (blk (l.headD 0)) < SigL l) ||
        (decide (SigL l = sig2 (blk (l.headD 0))) &&
          SAT.verifier (decKey (blk (l.headD 0)), wbitsL (blk (l.headD 0)) l)))
  else true

def pairOut (a b : ℕ) : List ℕ :=
  bif decide (a = b) then [0, 1]
  else bif validB a && validB b && decide (blk a = blk b) then [Unum a b, Qd (blk a)]
  else [1, 1]

def G (l : List ℕ) : List ℕ :=
  bif decide (l.length ≤ 1) then [0, 1]
  else bif decide (l.length = 2) then pairOut (l.headD 0) (l.tail.headD 0)
  else [l.length - 1 + (bif goodL l then 1 else 0), 1]

theorem validB_polyTime : ComputableInPolyTime validB encNat encBool := by
  unfold validB; polytime
attribute [local fun_prop] validB_polyTime

theorem sig2_polyTime : ComputableInPolyTime sig2 encNat encNat := by unfold sig2; polytime
attribute [local fun_prop] sig2_polyTime

theorem SigL_polyTime : ComputableInPolyTime SigL (encList encNat) encNat := by
  unfold SigL; polytime
attribute [local fun_prop] SigL_polyTime

theorem wbitsL_polyTime : ComputableInPolyTime (fun p : ℕ × List ℕ => wbitsL p.1 p.2)
    (encPair encNat (encList encNat)) encBits := by
  have hf : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ =>
      !(q.1.2.contains (Nat.pair q.1.1 (5 * q.2)) && q.1.2.contains (Nat.pair q.1.1 (5 * q.2 + 1))))
      (encPair (encPair encNat (encList encNat)) encUnary) encBool := by
    have h1 : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ =>
        q.1.2.contains (Nat.pair q.1.1 (5 * q.2)))
        (encPair (encPair encNat (encList encNat)) encUnary) encBool :=
      ComputableInPolyTime.contains (by polytime) (by polytime)
    have h2 : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ =>
        q.1.2.contains (Nat.pair q.1.1 (5 * q.2 + 1)))
        (encPair (encPair encNat (encList encNat)) encUnary) encBool :=
      ComputableInPolyTime.contains (by polytime) (by polytime)
    exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bool_and' h1 h2)
  have hlist : ComputableInPolyTime (fun p : ℕ × List ℕ => List.range (NN p.1))
      (encPair encNat (encList encNat)) (encList encUnary) := by unfold NN; polytime
  have h := ComputableInPolyTime.mapWith hf ComputableInPolyTime.id' hlist
  have hconv := (bits_encList_polyTime encBool).2
  exact hconv.comp h
attribute [local fun_prop] wbitsL_polyTime

theorem allBlk_polyTime : ComputableInPolyTime allBlk (encList encNat) encBool := by
  unfold allBlk
  have ht : ComputableInPolyTime (fun q : ℕ × ℕ => validB q.2 && decide (blk q.2 = q.1))
      (encPair encNat encNat) encBool := by polytime
  exact ComputableInPolyTime.allWith ht (by polytime) ComputableInPolyTime.id'
attribute [local fun_prop] allBlk_polyTime

theorem goodL_polyTime : ComputableInPolyTime goodL (encList encNat) encBool := by
  unfold goodL; polytime
attribute [local fun_prop] goodL_polyTime

theorem pairOut_polyTime : ComputableInPolyTime (fun p : ℕ × ℕ => pairOut p.1 p.2)
    (encPair encNat encNat) (encList encNat) := by
  unfold pairOut; polytime
attribute [local fun_prop] pairOut_polyTime

theorem G_polyTime : ComputableInPolyTime G (encList encNat) (encList encNat) := by
  unfold G; polytime

end Thm57
