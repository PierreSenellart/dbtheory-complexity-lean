import Spec
import CslibFrontier.Computability.Complexity.Problems.NAEThreeSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime

namespace NormalBoundHardness

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-- The distinct variables of `φ`, in order of first occurrence. -/
def vlist (φ : CNF ℕ) : List ℕ := φ.vars.eraseDupsBy (fun a b => decide (a = b))

/-- Number of slots (one per distinct variable, plus a dummy slot). -/
def slots (φ : CNF ℕ) : ℕ := (vlist φ).length + 1

def clauseVec (φ : CNF ℕ) (C : Clause ℕ) (pol : Bool) : List Bool :=
  (vlist φ).flatMap (fun v => [C.any (fun l => decide (l = (v, pol))),
    C.any (fun l => decide (l = (v, !pol)))]) ++ [false, false]

def pairVec (m j : ℕ) : List Bool :=
  (List.range m).flatMap (fun k => [decide (k = j), decide (k = j)])

def unitVec (m j : ℕ) (p : Bool) : List Bool :=
  (List.range m).flatMap (fun k => [decide (k = j) && p, decide (k = j) && !p])

@[fun_prop] theorem hvlist : ComputableInPolyTime vlist encCNF (encList encNat) := by
  unfold vlist
  fun_prop

@[fun_prop] theorem hslots : ComputableInPolyTime slots encCNF encUnary := by
  unfold slots
  fun_prop

@[fun_prop] theorem hclauseVec : ComputableInPolyTime (fun p : (CNF ℕ × Clause ℕ) × Bool =>
    clauseVec p.1.1 p.1.2 p.2) (encPair (encPair encCNF (encList (encPair encNat encBool))) encBool)
    encBits := by
  unfold clauseVec
  fun_prop

@[fun_prop] theorem hpairVec : ComputableInPolyTime (fun p : ℕ × ℕ => pairVec p.1 p.2)
    (encPair encUnary encUnary) encBits := by
  have h : ComputableInPolyTime (fun p : ℕ × ℕ => pairVec p.1 p.2)
    (encPair encUnary encUnary) (encList encBool) := by
    unfold pairVec
    fun_prop
  exact (bits_encList_polyTime encBool).2.comp h

@[fun_prop] theorem hunitVec : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => unitVec p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encUnary) encBool) encBits := by
  have h : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => unitVec p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encUnary) encBool) (encList encBool) := by
    unfold unitVec
    fun_prop
  exact (bits_encList_polyTime encBool).2.comp h

def capDCs (m : ℕ) : List Spec.RawDC :=
  (List.range m).map (fun j => (List.replicate (m + m) false, unitVec m j true, 1, 1)) ++
    (List.range m).map (fun j => (List.replicate (m + m) false, unitVec m j false, 1, 1))

def pairDCs (m : ℕ) : List Spec.RawDC :=
  (List.range m).map (fun j => (pairVec m j, List.replicate (m + m) true, 0, 1))

def clauseDCs (φ : CNF ℕ) : List Spec.RawDC :=
  φ.map (fun C => (clauseVec φ C true, List.replicate (slots φ + slots φ) true, 0, 1)) ++
    φ.map (fun C => (clauseVec φ C false, List.replicate (slots φ + slots φ) true, 0, 1))

def rawConstraints (φ : CNF ℕ) : List Spec.RawDC :=
  capDCs (slots φ) ++ pairDCs (slots φ) ++ clauseDCs φ

def rawF (φ : CNF ℕ) : Spec.Raw := (slots φ + slots φ, rawConstraints φ, 2, 1)

section comp
variable {α : Type} {enc : α ↪ List Bool}

@[fun_prop] theorem hunitVec' {a b : α → ℕ} {c : α → Bool}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hc : ComputableInPolyTime c enc encBool) :
    ComputableInPolyTime (fun x => unitVec (a x) (b x) (c x)) enc encBits :=
  hunitVec.comp ((ha.prod hb).prod hc)

@[fun_prop] theorem hpairVec' {a b : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => pairVec (a x) (b x)) enc encBits :=
  hpairVec.comp (ha.prod hb)

@[fun_prop] theorem hclauseVec' {a : α → CNF ℕ} {b : α → Clause ℕ} {c : α → Bool}
    (ha : ComputableInPolyTime a enc encCNF)
    (hb : ComputableInPolyTime b enc (encList (encPair encNat encBool)))
    (hc : ComputableInPolyTime c enc encBool) :
    ComputableInPolyTime (fun x => clauseVec (a x) (b x) (c x)) enc encBits :=
  hclauseVec.comp ((ha.prod hb).prod hc)

end comp

@[fun_prop] theorem hcapDCs : ComputableInPolyTime capDCs encUnary (encList Spec.encRawDC) := by
  unfold capDCs Spec.encRawDC
  fun_prop

@[fun_prop] theorem hpairDCs : ComputableInPolyTime pairDCs encUnary (encList Spec.encRawDC) := by
  unfold pairDCs Spec.encRawDC
  fun_prop

@[fun_prop] theorem hclauseDCs : ComputableInPolyTime clauseDCs encCNF (encList Spec.encRawDC) := by
  unfold clauseDCs Spec.encRawDC
  fun_prop

@[fun_prop] theorem hrawF : ComputableInPolyTime rawF encCNF Spec.encRaw := by
  unfold rawF rawConstraints Spec.encRaw
  fun_prop

end NormalBoundHardness
