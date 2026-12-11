import Proof.Raw
import CslibFrontier.Computability.Complexity.Problems.SharpSAT
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# The queried instances are computable in polynomial time
-/

namespace Problem

open Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity

/-- Casting a binary natural number to a rational. -/
@[fun_prop]
theorem computableInPolyTime_natCast_rat {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encNat) :
    ComputableInPolyTime (fun a => ((f a : ℕ) : ℚ)) input encRat := by
  have h : ComputableInPolyTime (fun a => (((f a : ℕ) : ℤ) : ℚ)) input encRat := by fun_prop
  simpa only [Int.cast_natCast] using h

theorem computableInPolyTime_xsOf : ComputableInPolyTime xsOf encCNF (encList encRat) := by
  unfold xsOf pv nv ev
  fun_prop

theorem computableInPolyTime_ybOf : ComputableInPolyTime ybOf encCNF (encList encRat) := by
  unfold ybOf zv av bv cv
  fun_prop

theorem computableInPolyTime_fbOf : ComputableInPolyTime fbOf encUnary (encList encRat) := by
  unfold fbOf fbv
  fun_prop

theorem computableInPolyTime_gEdges :
    ComputableInPolyTime gEdges encCNF (encList (encPair encRat encRat)) := by
  unfold gEdges litVal pv nv ev zv av bv cv
  fun_prop

theorem computableInPolyTime_edgesOf :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => edgesOf p.1 p.2) (encPair encCNF encUnary)
      (encList (encPair encRat encRat)) := by
  have := computableInPolyTime_xsOf
  have := computableInPolyTime_gEdges
  have := computableInPolyTime_fbOf
  unfold edgesOf
  fun_prop

theorem computableInPolyTime_val_list (tm : List (ℕ × ℚ × ℚ)) :
    ComputableInPolyTime (fun p : ℚ × ℚ × ℚ => tm.map fun e => val e p.1 p.2.1 p.2.2)
      (encPair encRat (encPair encRat encRat)) (encList encRat) := by
  unfold val
  fun_prop

theorem computableInPolyTime_rawGround {P : Param} (pt : Pattern P.query) (a : Atom) :
    ComputableInPolyTime (fun p : ℚ × ℚ × ℚ => rawGround pt a p.1 p.2.1 p.2.2)
      (encPair encRat (encPair encRat encRat)) encRawFact := by
  have := computableInPolyTime_val_list (tmpl pt a)
  unfold rawGround
  fun_prop

/-- The shift amount. -/
def shOf (s : Bool) : ℚ := if s then 1 else 0

@[fun_prop]
theorem computableInPolyTime_shOf {α : Type} {input : α ↪ List Bool} {s : α → Bool}
    (hs : ComputableInPolyTime s input encBool) :
    ComputableInPolyTime (fun a => shOf (s a)) input encRat := by
  have h1 : ComputableInPolyTime (fun _ : α => (1 : ℚ)) input encRat := .const 1
  have h0 : ComputableInPolyTime (fun _ : α => (0 : ℚ)) input encRat := .const 0
  unfold shOf
  fun_prop

@[fun_prop]
theorem computableInPolyTime_zero_rat {α : Type} {input : α ↪ List Bool} :
    ComputableInPolyTime (fun _ : α => (0 : ℚ)) input encRat := .const 0

@[fun_prop]
theorem computableInPolyTime_rawGround' {P : Param} (pt : Pattern P.query) (atom : Atom)
    {α : Type} {input : α ↪ List Bool} {u w sh : α → ℚ}
    (hu : ComputableInPolyTime u input encRat) (hw : ComputableInPolyTime w input encRat)
    (hsh : ComputableInPolyTime sh input encRat) :
    ComputableInPolyTime (fun a => rawGround pt atom (u a) (w a) (sh a)) input encRawFact :=
  (computableInPolyTime_rawGround pt atom).comp (hu.prod (hw.prod hsh))

/-- The exogenous facts of the other atoms. -/
def edgeBlock (ot : List (ℕ × List (ℕ × ℚ × ℚ))) (p : List (ℚ × ℚ) × ℚ) : List (ℕ × List ℚ) :=
  ot.flatMap fun bt => p.1.map fun e => (bt.1, bt.2.map fun c => val c e.1 e.2 p.2)

theorem computableInPolyTime_edgeBlock (ot : List (ℕ × List (ℕ × ℚ × ℚ))) :
    ComputableInPolyTime (edgeBlock ot)
      (encPair (encList (encPair encRat encRat)) encRat) (encList encRawFact) := by
  unfold edgeBlock val
  fun_prop

theorem rawInst_eq {P : Param} (pt : Pattern P.query) (φ : CNF ℕ) (r : ℕ) (s : Bool) :
    rawInst pt φ r s =
      ((xsOf φ).map (fun u => rawGround pt pt.ax u 0 (shOf s)) ++
          (0 :: (ybOf φ ++ fbOf r)).map (fun w => rawGround pt pt.ay 0 w (shOf s)),
        (rawGround pt pt.ax 0 0 (shOf s) :: edgeBlock (othersT pt) (edgesOf φ r, shOf s),
          rawGround pt pt.ay 0 0 (shOf s))) := rfl

theorem computableInPolyTime_rawInst {P : Param} (pt : Pattern P.query) :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ × Bool => rawInst pt p.1 p.2.1 p.2.2)
      (encPair encCNF (encPair encUnary encBool)) encRawInst := by
  have := computableInPolyTime_xsOf
  have := computableInPolyTime_ybOf
  have := computableInPolyTime_fbOf
  have he := computableInPolyTime_edgesOf
  have hb : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ × Bool => edgeBlock (othersT pt) (edgesOf p.1 p.2.1, shOf p.2.2))
      (encPair encCNF (encPair encUnary encBool)) (encList encRawFact) := by
    refine (computableInPolyTime_edgeBlock (othersT pt)).comp ?_
    refine ComputableInPolyTime.prod ?_ ?_
    · have h2 : ComputableInPolyTime (fun p : CNF ℕ × ℕ × Bool => (p.1, p.2.1))
          (encPair encCNF (encPair encUnary encBool)) (encPair encCNF encUnary) := by fun_prop
      exact he.comp h2
    · fun_prop
  simp only [rawInst_eq]
  fun_prop

end Problem
