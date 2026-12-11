import Spec
import Proof.CRPQ
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# The reduction on numbers, and its polynomial-time certificate

The patterns of the reduction, written directly on the codes of the letters. All the data that
depends only on the machine (the codes of the cells and of the sets of cells used by the
patterns) is gathered in a tuple of tables, passed as an argument (`Proof.Num.Tabs`).
-/

namespace Proof

namespace Num

open Turing.MultiTapeTM Spec

/-- The tables: the codes of all cells, the cells that cannot follow each cell, the cells that
cannot start a row, the cells that cannot end a row, the cells that cannot be below each cell, the
accepting cells, the default first-row cells (by input head symbol), the explicit first-row cells
(by key), and the number of cells. -/
abbrev Tabs := List ℕ × List (ℕ × List ℕ) × List ℕ × List ℕ × List (ℕ × List ℕ) × List ℕ ×
  List (List ℕ) × List (List ℕ) × ℕ

abbrev encCodes : List ℕ ↪ List Bool := encList encNat
abbrev encTab : List (ℕ × List ℕ) ↪ List Bool := encList (encPair encNat encCodes)
abbrev encTabs : Tabs ↪ List Bool :=
  encPair encCodes (encPair encTab (encPair encCodes (encPair encCodes (encPair encTab
    (encPair encCodes (encPair (encList encCodes) (encPair (encList encCodes) encUnary)))))))
abbrev encSeg : (List ℕ × List ℕ) ↪ List Bool := encPair encCodes encCodes
abbrev encPat : List (List ℕ × List ℕ) ↪ List Bool := encList encSeg
abbrev encPats : List (List (List ℕ × List ℕ)) ↪ List Bool := encList encPat
abbrev encCM : (List ℕ × ℕ) ↪ List Bool := encPair encCodes encUnary

/-! ### Letters -/

def bits (m : ℕ) : List ℕ := (List.range m).flatMap fun j => [3 + 4 * j, 3 + 4 * j + 1]
def bitPair (j : ℕ) : List ℕ := [3 + 4 * j, 3 + 4 * j + 1]
def cbit (p : ℕ × Bool) : ℕ := 3 + 4 * p.1 + (if p.2 then 1 else 0)
def alph (p : List ℕ × ℕ) : List ℕ :=
  [0, 1, 2] ++ bits p.2 ++ (List.range p.2).map (fun j => 3 + 4 * j + 2) ++ p.1
def notIn (p : (List ℕ × ℕ) × List ℕ) : List ℕ := (alph p.1).filter fun y => decide (y ∉ p.2)

theorem bits_pt : ComputableInPolyTime bits encUnary encCodes := by
  unfold bits; polytime
theorem bitPair_pt : ComputableInPolyTime bitPair encUnary encCodes := by
  unfold bitPair; polytime
theorem cbit_pt : ComputableInPolyTime cbit (encPair encUnary encBool) encNat := by
  unfold cbit; polytime
theorem alph_pt : ComputableInPolyTime alph encCM encCodes := by
  unfold alph; have := bits_pt; polytime
theorem notIn_pt : ComputableInPolyTime notIn (encPair encCM encCodes) encCodes := by
  unfold notIn; have := alph_pt; polytime

/-! ### Local errors -/

def f1 (p : List ℕ × ℕ) : List (List (List ℕ × List ℕ)) :=
  [[([0], []), (notIn (p, bitPair 0), [])],
   [(bitPair (p.2 - 1), []), (notIn (p, p.1), [])],
   [(p.1, []), (notIn (p, bitPair 0 ++ [2, 1]), [])],
   [([2], []), (notIn (p, bitPair 0), [])]] ++
  (List.range (p.2 - 1)).map fun j => [(bitPair j, []), (notIn (p, bitPair (j + 1)), [])]

theorem f1_pt : ComputableInPolyTime f1 encCM encPats := by
  unfold f1; have := notIn_pt; have := bitPair_pt; polytime

def f23 (p : List ℕ × ℕ) : List (List (List ℕ × List ℕ)) :=
  [[([0, 2], bits p.2), ((List.range p.2).map (fun j => cbit (j, true)), [])],
   [((List.range p.2).map (fun j => cbit (j, false)), bits p.2), (p.1, []), ([2, 1], [])]]

theorem f23_pt : ComputableInPolyTime f23 encCM encPats := by
  unfold f23; have := bits_pt; have := cbit_pt; polytime

def f4a (p : (List ℕ × ℕ) × ℕ × Bool) : List (List ℕ × List ℕ) :=
  (List.range p.2.1).map (fun j => ([cbit (j, true)], [])) ++
    [([cbit p.2], bits p.1.2), (p.1.1, bits p.1.2), ([cbit p.2], [])]

def f4b (p : (List ℕ × ℕ) × (ℕ × ℕ) × Bool) : List (List ℕ × List ℕ) :=
  [([cbit (p.2.1.1, false)], bits p.1.2), ([cbit (p.2.1.2, p.2.2)], bits p.1.2),
    (p.1.1, bits p.1.2), ([cbit (p.2.1.2, !p.2.2)], [])]

def f4c (p : List ℕ × ℕ) : List (List ℕ × List ℕ) :=
  (List.range p.2).map (fun j => ([cbit (j, true)], [])) ++ [(p.1, []), (bitPair 0, [])]

def f4 (p : List ℕ × ℕ) : List (List (List ℕ × List ℕ)) :=
  ((List.range p.2).flatMap fun i => [f4a (p, i, false), f4a (p, i, true)]) ++
  ((List.range p.2).flatMap fun i => (List.range i).flatMap fun j =>
    [f4b (p, (j, i), false), f4b (p, (j, i), true)]) ++
  [f4c p]

theorem f4a_pt : ComputableInPolyTime f4a (encPair encCM (encPair encUnary encBool)) encPat := by
  unfold f4a; have := bits_pt; have := cbit_pt; polytime
theorem f4b_pt : ComputableInPolyTime f4b
    (encPair encCM (encPair (encPair encUnary encUnary) encBool)) encPat := by
  unfold f4b; have := bits_pt; have := cbit_pt; polytime
theorem f4c_pt : ComputableInPolyTime f4c encCM encPat := by
  unfold f4c; have := bitPair_pt; have := cbit_pt; polytime
theorem f4_pt : ComputableInPolyTime f4 encCM encPats := by
  unfold f4; have := f4a_pt; have := f4b_pt; have := f4c_pt; polytime

def f56 (p : (List (ℕ × List ℕ) × List ℕ × List ℕ) × ℕ) : List (List (List ℕ × List ℕ)) :=
  p.1.1.map (fun q => [([q.1], bits p.2), (q.2, [])]) ++
  [[([0, 2], bits p.2), (p.1.2.1, [])], [(p.1.2.2, []), ([2, 1], [])]]

theorem f56_pt : ComputableInPolyTime f56
    (encPair (encPair encTab (encPair encCodes encCodes)) encUnary) encPats := by
  unfold f56; have := bits_pt; polytime

/-- The local errors. -/
def F (p : Tabs × ℕ) : List (List (List ℕ × List ℕ)) :=
  f1 (p.1.1, p.2) ++ f23 (p.1.1, p.2) ++ f4 (p.1.1, p.2) ++
    f56 ((p.1.2.1, p.1.2.2.1, p.1.2.2.2.1), p.2)

theorem F_pt : ComputableInPolyTime F (encPair encTabs encUnary) encPats := by
  unfold F; have := f1_pt; have := f23_pt; have := f4_pt; have := f56_pt; polytime

/-! ### Vertical errors -/

def gPat (p : (List ℕ × ℕ) × (ℕ × (ℕ × List ℕ)) × Bool) : List (List ℕ × List ℕ) :=
  if p.2.1.1 = 0 then
    [([cbit (0, p.2.2)], bits p.1.2), ([p.2.1.2.1], notIn (p.1, [2])), ([2], notIn (p.1, [2])),
      ([cbit (0, p.2.2)], bits p.1.2), (p.2.1.2.2, [])]
  else
    [(bitPair 0, bits p.1.2), ([cbit (p.2.1.1, p.2.2)], bits p.1.2),
      ([p.2.1.2.1], notIn (p.1, [2])), ([2], notIn (p.1, [2])),
      ([cbit (p.2.1.1, p.2.2)], bits p.1.2), (p.2.1.2.2, [])]

theorem gPat_pt : ComputableInPolyTime gPat
    (encPair encCM (encPair (encPair encUnary (encPair encNat encCodes)) encBool)) encPat := by
  unfold gPat; have := bits_pt; have := cbit_pt; have := notIn_pt; have := bitPair_pt; polytime

/-- The patterns of `Lⱼ`. -/
def L (p : Tabs × ℕ × ℕ) : List (List (List ℕ × List ℕ)) :=
  F (p.1, p.2.1) ++
    p.1.2.2.2.2.1.flatMap (fun q => [gPat ((p.1.1, p.2.1), (p.2.2, q), false),
      gPat ((p.1.1, p.2.1), (p.2.2, q), true)]) ++
    [[([3 + 4 * p.2.2 + 2], [])]]

theorem L_pt : ComputableInPolyTime L (encPair encTabs (encPair encUnary encUnary)) encPats := by
  unfold L
  have hF := F_pt; have hg := gPat_pt
  refine ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' ?_ ?_) ?_
  · polytime
  · apply ComputableInPolyTime.flatMapWithInput (encA := encPair encNat encCodes)
    · polytime
    · polytime
  · polytime

/-! ### The pattern `K` -/

/-- The index of the first input symbol. -/
def hIdxW (w : List Bool) : ℕ := if w.isEmpty then 0 else if w.headD false then 2 else 1

/-- The index of the input symbol at position `p`. -/
def sIdxW (p : List Bool × ℕ) : ℕ :=
  if p.2 = 0 then 0 else if p.2 = p.1.length + 1 then 1 else
    if p.2 ≤ p.1.length then (if p.1.getD (p.2 - 1) false then 3 else 2) else 4

/-- The key of the explicit cells at input position `p`. -/
def keyW (p : List Bool × ℕ) : ℕ := hIdxW p.1 * 10 + (if p.2 = 1 then 5 else 0) + sIdxW p

/-- Bits and default cells. -/
def c0bits (p : Tabs × List Bool × ℕ) : List ℕ := bits p.2.2 ++ p.1.2.2.2.2.2.2.1.getD (hIdxW p.2.1) []

/-- The explicit unit at input position `q`. -/
def initUnit (p : (Tabs × List Bool × ℕ) × ℕ) : List (List ℕ × List ℕ) :=
  (List.range p.1.2.2).map (fun j => ([cbit (j, (2 ^ (p.1.2.2 - 1) + p.2).testBit j)], [])) ++
    [(p.1.1.2.2.2.2.2.2.2.1.getD (keyW (p.1.2.1, p.2)) [],
      if p.2 + 1 = p.1.2.1.length + 2 then c0bits p.1 else [])]

/-- The pattern `K`. -/
def Kp (p : Tabs × List Bool × ℕ) : List (List ℕ × List ℕ) :=
  [([0], c0bits p)] ++ (List.range (p.2.1.length + 2)).flatMap (fun q => initUnit (p, q)) ++
    [([2], [2] ++ bits p.2.2 ++ p.1.1), (p.1.2.2.2.2.2.1, []), ([1], [])]

theorem hIdxW_pt : ComputableInPolyTime hIdxW encBits encUnary := by
  unfold hIdxW; polytime
theorem sIdxW_pt : ComputableInPolyTime sIdxW (encPair encBits encUnary) encUnary := by
  unfold sIdxW; polytime
theorem keyW_pt : ComputableInPolyTime keyW (encPair encBits encUnary) encUnary := by
  unfold keyW; have := hIdxW_pt; have := sIdxW_pt; polytime

abbrev encTWM : (Tabs × List Bool × ℕ) ↪ List Bool := encPair encTabs (encPair encBits encUnary)

theorem c0bits_pt : ComputableInPolyTime c0bits encTWM encCodes := by
  unfold c0bits; have := bits_pt; have := hIdxW_pt; polytime

theorem initUnit_pt : ComputableInPolyTime initUnit (encPair encTWM encUnary) encPat := by
  unfold initUnit
  have := cbit_pt; have := keyW_pt; have := c0bits_pt
  refine ComputableInPolyTime.listAppend' ?_ ?_
  · polytime
  · polytime

theorem Kp_pt : ComputableInPolyTime Kp encTWM encPat := by
  unfold Kp
  have := initUnit_pt; have := c0bits_pt; have := bits_pt
  refine ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' ?_ ?_) ?_
  · polytime
  · apply ComputableInPolyTime.flatMapWithInput (encA := encUnary)
    · polytime
    · polytime
  · polytime

theorem segTrans_pt : ComputableInPolyTime (fun p : ℕ × List (List ℕ × List ℕ) => Proof.segTrans p.1 p.2)
    (encPair encNat encPat) (encList (encPair encNat (encPair encNat encNat))) := by
  unfold Proof.segTrans
  polytime

open Spec in
theorem patsNFA_pt : ComputableInPolyTime (fun p : ℕ × List (List (List ℕ × List ℕ)) => Proof.patsNFA p.1 p.2)
    (encPair encUnary encPats) encNFA := by
  unfold Proof.patsNFA
  apply encNFA_mk_polyTime
  · polytime
  · polytime
  · polytime
  · have := segTrans_pt
    polytime

open Spec in
theorem allNFA_pt : ComputableInPolyTime Proof.allNFA encUnary encNFA := by
  unfold Proof.allNFA
  apply encNFA_mk_polyTime <;> polytime

def patsNFA' (p : ℕ × List (List (List ℕ × List ℕ))) : Problem.NFA := Proof.patsNFA p.1 p.2

open Spec in
theorem patsNFA'_pt : ComputableInPolyTime patsNFA' (encPair encUnary encPats) encNFA := patsNFA_pt

def mN (K c n : ℕ) : ℕ := n ^ K + n + c + 4
def RN (m n : ℕ) : ℕ := (m + 1) * (n + 2) + m + 10

def instN (K c : ℕ) (p : Tabs × List Bool) : Problem.Instance :=
  Proof.deltaInstance (4 * (mN K c p.2.length + p.1.2.2.2.2.2.2.2.2) + 7)
    (patsNFA' (RN (mN K c p.2.length) p.2.length, [Kp (p.1, p.2, mN K c p.2.length)]))
    ((List.range (mN K c p.2.length)).map fun j =>
      patsNFA' (RN (mN K c p.2.length) p.2.length, L (p.1, mN K c p.2.length, j)))

theorem mN_pt (K c : ℕ) : ComputableInPolyTime (mN K c) encUnary encUnary := by
  unfold mN; polytime
theorem RN_pt : ComputableInPolyTime (fun p : ℕ × ℕ => RN p.1 p.2) (encPair encUnary encUnary) encUnary := by
  unfold RN; polytime

open Spec in
theorem instN_pt (K c : ℕ) : ComputableInPolyTime (instN K c) (encPair encTabs encBits) Spec.enc := by
  unfold instN Proof.deltaInstance Proof.deltaQuery
  have hK := Kp_pt; have hL := L_pt; have hP := patsNFA'_pt; have hA := allNFA_pt
  have hm := mN_pt K c; have hR := RN_pt
  show ComputableInPolyTime _ _ encInstance
  apply encInstance_mk_polyTime
  · polytime
  · apply encCRPQ_mk_polyTime
    · polytime
    · refine ComputableInPolyTime.cons' ?_ (ComputableInPolyTime.cons' ?_ (ComputableInPolyTime.cons' ?_ ?_))
      · apply encAtom_mk_polyTime <;> polytime
      · apply encAtom_mk_polyTime <;> polytime
      · apply encAtom_mk_polyTime <;> polytime
      · simp only [List.map_map, Function.comp_def]
        apply ComputableInPolyTime.mapWithInput (encA := encUnary)
        · polytime
        · apply encAtom_mk_polyTime <;> polytime
  · polytime

end Num

end Proof
