import Spec
import Proof.LowerProg
import Proof.UpperPoly
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max

/-!
# Polynomial-time construction of the simulating program
-/

namespace FCProof.Lower

open Turing Turing.MultiTapeTM Problem Spec FCProof

section Blocks

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem vnum_poly (NB : ℕ) {b j : γ → ℕ} (hb : ComputableInPolyTime b encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => vnum NB (b x) (j x)) encIn encNat := by
  unfold vnum
  have : ComputableInPolyTime (fun x => j x * NB + b x + 1) encIn encUnary := by fun_prop
  exact ComputableInPolyTime.unary_to_binary.comp this

theorem blk_poly (NB b : ℕ) {m : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun x => blk NB (m x) b) encIn (encList encNat) := by
  unfold blk
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (by fun_prop) ?_
  exact vnum_poly NB (ComputableInPolyTime.const b) (by fun_prop)

theorem bargs_poly (NB : ℕ) (bs : List ℕ) {m : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun x => bargs NB (m x) bs) encIn (encList encNat) := by
  unfold bargs
  exact ComputableInPolyTime.flatMapConst bs fun b _ => blk_poly NB b hm

theorem eqBitA_poly {v : γ → ℕ} {bit : γ → Bool} (hv : ComputableInPolyTime v encIn encNat)
    (hbit : ComputableInPolyTime bit encIn encBool) :
    ComputableInPolyTime (fun x => eqBitA (v x) (bit x)) encIn encAtom := by
  unfold eqBitA
  fun_prop

theorem copyA_poly {v u : γ → ℕ} (hv : ComputableInPolyTime v encIn encNat)
    (hu : ComputableInPolyTime u encIn encNat) :
    ComputableInPolyTime (fun x => copyA (v x) (u x)) encIn encAtom := by
  unfold copyA
  fun_prop

theorem constA_poly (NB b : ℕ) {m c : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary)
    (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun x => constA NB (m x) b (c x)) encIn (encList encAtom) := by
  unfold constA
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (by fun_prop) ?_
  exact eqBitA_poly (vnum_poly NB (ComputableInPolyTime.const b) (by fun_prop))
    (ComputableInPolyTime.binary_testBit (by fun_prop) (by fun_prop))

theorem trivA_poly (NB b : ℕ) {m : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun x => trivA NB (m x) b) encIn (encList encAtom) := by
  unfold trivA
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (by fun_prop) ?_
  have := vnum_poly (encIn := encPair encIn encUnary) NB (ComputableInPolyTime.const b)
    (j := fun p => p.2) (by fun_prop)
  fun_prop

end Blocks


noncomputable section

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable {γ : Type} {encIn : γ ↪ List Bool}

theorem relA_poly (R : Rel k State) (bs : List ℕ) {m : γ → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun x => relA k State (m x) R bs) encIn encAtom := by
  unfold relA
  have := bargs_poly (NB k) bs hm
  fun_prop

theorem mkRule_poly' {r : γ → ℕ} (bs : List ℕ) {m : γ → ℕ} {body : γ → List Atom}
    (hr : ComputableInPolyTime r encIn encNat)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hbody : ComputableInPolyTime body encIn (encList encAtom)) :
    ComputableInPolyTime (fun x => (⟨r x, bargs (NB k) (m x) bs, body x⟩ : Rule)) encIn encRule := by
  have := bargs_poly (NB k) bs hm
  fun_prop

theorem mkRule_poly (R : Rel k State) (bs : List ℕ) {m : γ → ℕ} {body : γ → List Atom}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hbody : ComputableInPolyTime body encIn (encList encAtom)) :
    ComputableInPolyTime (fun x => mkRule k State (m x) R bs (body x)) encIn encRule :=
  mkRule_poly' bs (ComputableInPolyTime.const _) hm hbody

variable (tm : MultiTapeTM k Bool State)

theorem initCtlRule_poly {m O : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary)
    (hO : ComputableInPolyTime O encIn encNat) :
    ComputableInPolyTime (fun x => initCtlRule tm (m x) (O x)) encIn encRule := by
  unfold initCtlRule
  refine mkRule_poly _ _ hm ?_
  have h0 := constA_poly (NB k) 0 hm (ComputableInPolyTime.const 0)
  have h1 := constA_poly (NB k) 2 hm (ComputableInPolyTime.const 1)
  have h2 : ComputableInPolyTime (fun x => (List.finRange k).flatMap fun i : Fin k =>
      constA (NB k) (m x) (hB i.val) (O x)) encIn (encList encAtom) :=
    ComputableInPolyTime.flatMapConst _ fun i _ => constA_poly (NB k) (hB i.val) hm hO
  fun_prop

theorem initCellRules_poly {m : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun x => initCellRules k State (m x)) encIn (encList encRule) := by
  unfold initCellRules
  refine ComputableInPolyTime.mapConst _ fun i _ => mkRule_poly _ _ hm ?_
  have h0 := constA_poly (NB k) 0 hm (ComputableInPolyTime.const 0)
  have h1 := trivA_poly (NB k) 4 hm
  fun_prop

/-- The relation number of `inSym (inputAt x j)`, by cases. -/
def rIn (x : List Bool) (j : ℕ) : ℕ :=
  if j = 0 ∨ x.length < j then rnum (Rel.inSym none : Rel k State)
  else if x.getD (j - 1) false then rnum (Rel.inSym (some true) : Rel k State)
  else rnum (Rel.inSym (some false) : Rel k State)

theorem rIn_eq (x : List Bool) (j : ℕ) :
    rIn (k := k) (State := State) x j = rnum (Rel.inSym (inputAt x j) : Rel k State) := by
  unfold rIn inputAt
  by_cases h0 : j = 0
  · simp [h0]
  · by_cases h1 : x.length < j
    · simp [h0, h1, List.getElem?_eq_none (show x.length ≤ j - 1 by omega)]
    · have hj : j - 1 < x.length := by omega
      simp only [h0, h1, or_self, if_false, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj, Option.getD_some]
      cases x[j - 1] <;> simp

theorem inSymRules_poly {x : γ → List Bool} {m : γ → ℕ}
    (hx : ComputableInPolyTime x encIn encBits) (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun y => inSymRules k State (x y) (m y)) encIn (encList encRule) := by
  unfold inSymRules mkRule
  simp_rw [← rIn_eq]
  have hlen : ComputableInPolyTime (fun y => (x y).length + 2) encIn encUnary := by fun_prop
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (by fun_prop) ?_
  have hx' : ComputableInPolyTime (fun p : γ × ℕ => x p.1) (encPair encIn encUnary) encBits := by
    fun_prop
  have hj : ComputableInPolyTime (fun p : γ × ℕ => p.2) (encPair encIn encUnary) encUnary := by
    fun_prop
  have hm' : ComputableInPolyTime (fun p : γ × ℕ => m p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  have hr : ComputableInPolyTime (fun p : γ × ℕ => rIn (k := k) (State := State) (x p.1) p.2)
      (encPair encIn encUnary) encNat := by
    unfold rIn
    have hget := ComputableInPolyTime.bitsGetDWithInput hx'
      (ComputableInPolyTime.unary_sub' hj (ComputableInPolyTime.const 1)) false
    have hlen' : ComputableInPolyTime (fun p : γ × ℕ => (x p.1).length) (encPair encIn encUnary)
      encUnary := by fun_prop
    fun_prop
  exact mkRule_poly' [2] hr hm' (constA_poly (NB k) 2 hm'
    (ComputableInPolyTime.unary_to_binary.comp hj))

def mvNat (n j : ℕ) (d : SignType) : ℕ :=
  if d = 1 then min (n + 1) (j + 1) else if d = -1 then min (n + 1) (j - 1) else min (n + 1) j

theorem mvNat_eq (n j : ℕ) (d : SignType) : mvNat n j d = moveInputPosNat n j d := by
  unfold mvNat moveInputPosNat
  rcases d with _ | _ | _ <;> simp <;> omega

theorem moveInRules_poly {x : γ → List Bool} {m : γ → ℕ}
    (hx : ComputableInPolyTime x encIn encBits) (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun y => moveInRules k State (x y) (m y)) encIn (encList encRule) := by
  unfold moveInRules
  simp_rw [← mvNat_eq]
  refine ComputableInPolyTime.flatMapConst _ fun d _ => ?_
  have hlen : ComputableInPolyTime (fun y => (x y).length + 2) encIn encUnary := by fun_prop
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (by fun_prop) ?_
  have hj : ComputableInPolyTime (fun p : γ × ℕ => p.2) (encPair encIn encUnary) encUnary := by
    fun_prop
  have hm' : ComputableInPolyTime (fun p : γ × ℕ => m p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  have hn : ComputableInPolyTime (fun p : γ × ℕ => (x p.1).length) (encPair encIn encUnary)
      encUnary := by fun_prop
  have hmv : ComputableInPolyTime (fun p : γ × ℕ => mvNat (x p.1).length p.2 d)
      (encPair encIn encUnary) encUnary := by
    unfold mvNat
    split_ifs
    · exact ComputableInPolyTime.unary_min' (by fun_prop) (by fun_prop)
    · exact ComputableInPolyTime.unary_min' (by fun_prop)
        (ComputableInPolyTime.unary_sub' hj (ComputableInPolyTime.const 1))
    · exact ComputableInPolyTime.unary_min' (by fun_prop) hj
  refine mkRule_poly _ _ hm' ?_
  have h2 := constA_poly (NB k) 2 hm' (ComputableInPolyTime.unary_to_binary.comp hj)
  have h3 := constA_poly (NB k) 3 hm' (ComputableInPolyTime.unary_to_binary.comp hmv)
  fun_prop

theorem succRules_poly {m : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun y => succRules k State (m y)) encIn (encList encRule) := by
  unfold succRules
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (by fun_prop) ?_
  have hm' : ComputableInPolyTime (fun p : γ × ℕ => m p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  refine mkRule_poly _ _ hm' ?_
  have hb0 : ComputableInPolyTime (fun p : γ × ℕ => succBody0 (NB k) (m p.1) p.2)
      (encPair encIn encUnary) (encList encAtom) := by
    unfold succBody0
    refine ComputableInPolyTime.mapWithInput (encA := encUnary) (by fun_prop) ?_
    have hv := vnum_poly (encIn := encPair (encPair encIn encUnary) encUnary) (NB k)
      (b := fun _ => 0) (j := fun q => q.2) (ComputableInPolyTime.const 0) (by fun_prop)
    have e1 := eqBitA_poly hv (ComputableInPolyTime.const true)
    have e2 := eqBitA_poly hv (ComputableInPolyTime.const false)
    have e3 := copyA_poly hv hv
    fun_prop
  have hb1 : ComputableInPolyTime (fun p : γ × ℕ => succBody1 (NB k) (m p.1) p.2)
      (encPair encIn encUnary) (encList encAtom) := by
    unfold succBody1
    refine ComputableInPolyTime.mapWithInput (encA := encUnary) (by fun_prop) ?_
    have hv0 := vnum_poly (encIn := encPair (encPair encIn encUnary) encUnary) (NB k)
      (b := fun _ => 0) (j := fun q => q.2) (ComputableInPolyTime.const 0) (by fun_prop)
    have hv1 := vnum_poly (encIn := encPair (encPair encIn encUnary) encUnary) (NB k)
      (b := fun _ => 1) (j := fun q => q.2) (ComputableInPolyTime.const 1) (by fun_prop)
    have e1 := eqBitA_poly hv1 (ComputableInPolyTime.const true)
    have e2 := eqBitA_poly hv1 (ComputableInPolyTime.const false)
    have e3 := copyA_poly hv1 hv0
    fun_prop
  fun_prop

theorem neqRules_poly {m : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun y => neqRules k State (m y)) encIn (encList encRule) := by
  unfold neqRules
  refine ComputableInPolyTime.flatMapWithInput (encA := encUnary) (by fun_prop) ?_
  have hm' : ComputableInPolyTime (fun p : γ × ℕ => m p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  refine ComputableInPolyTime.mapConst _ fun b _ => mkRule_poly _ _ hm' ?_
  have t0 := trivA_poly (NB k) 0 hm'
  have t1 := trivA_poly (NB k) 1 hm'
  have hv0 := vnum_poly (encIn := encPair encIn encUnary) (NB k)
    (b := fun _ => 0) (j := fun q => q.2) (ComputableInPolyTime.const 0) (by fun_prop)
  have hv1 := vnum_poly (encIn := encPair encIn encUnary) (NB k)
    (b := fun _ => 1) (j := fun q => q.2) (ComputableInPolyTime.const 1) (by fun_prop)
  have e1 := eqBitA_poly hv0 (ComputableInPolyTime.const b)
  have e2 := eqBitA_poly hv1 (ComputableInPolyTime.const (!b))
  fun_prop

theorem moveAtoms_poly (a : Action k Bool State) (i : Fin k) {m : γ → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun y => moveAtoms (m y) a i) encIn (encList encAtom) := by
  unfold moveAtoms
  split_ifs
  · have := relA_poly (k := k) (State := State) .succ [hB i, h'B k i] hm
    fun_prop
  · have := relA_poly (k := k) (State := State) .succ [h'B k i, hB i] hm
    fun_prop
  · exact ComputableInPolyTime.const []

theorem transBody_poly (d : TData k State) {m : γ → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun y => transBody tm (m y) d) encIn (encList encAtom) := by
  unfold transBody
  have h1 := relA_poly (k := k) (State := State) (.ctl (some d.1) d.2.2.2) (ctlBs k) hm
  have h2 := relA_poly (k := k) (State := State) .succ [0, 1] hm
  have h3 := relA_poly (k := k) (State := State) (.inSym d.2.1) [2] hm
  have h4 : ComputableInPolyTime (fun y => (List.finRange k).map (fun i =>
      relA k State (m y) (.cell i (d.2.2.1 i)) [0, hB i])) encIn (encList encAtom) :=
    ComputableInPolyTime.mapConst _ fun i _ => relA_poly (k := k) (State := State) _ _ hm
  have h5 := relA_poly (k := k) (State := State) (.moveIn (d.act tm).inputTape) [2, 3] hm
  have h6 : ComputableInPolyTime (fun y => (List.finRange k).flatMap (moveAtoms (m y) (d.act tm)))
      encIn (encList encAtom) :=
    ComputableInPolyTime.flatMapConst _ fun i _ => moveAtoms_poly _ i hm
  fun_prop

theorem transRules_poly {m : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun y => transRules tm (m y)) encIn (encList encRule) := by
  unfold transRules
  refine ComputableInPolyTime.flatMapConst _ fun d _ => ?_
  have h1 : ComputableInPolyTime (fun y => transCtlRule tm (m y) d) encIn encRule :=
    mkRule_poly _ _ hm (transBody_poly tm d hm)
  have h2 : ComputableInPolyTime (fun y => (List.finRange k).map (transCellRule tm (m y) d))
      encIn (encList encRule) :=
    ComputableInPolyTime.mapConst _ fun i _ => mkRule_poly _ _ hm (transBody_poly tm d hm)
  fun_prop

theorem inertiaRules_poly {m : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun y => inertiaRules k State (m y)) encIn (encList encRule) := by
  unfold inertiaRules
  refine ComputableInPolyTime.mapConst _ fun e _ => mkRule_poly _ _ hm ?_
  have h1 := relA_poly (k := k) (State := State) (.cell e.1 e.2.1) [0, 4] hm
  have h2 := relA_poly (k := k) (State := State) (.ctl (some e.2.2.1) e.2.2.2) (ctlBs k) hm
  have h3 := relA_poly (k := k) (State := State) .neq [4, hB e.1] hm
  have h4 := relA_poly (k := k) (State := State) .succ [0, 1] hm
  fun_prop

theorem ansRule_poly {m : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun y => ansRule k State (m y)) encIn encRule := by
  unfold ansRule
  refine mkRule_poly _ _ hm ?_
  have h1 := relA_poly (k := k) (State := State) (.ctl none (.one true)) (ctlBs k) hm
  fun_prop

theorem rules_poly {x : γ → List Bool} {m O : γ → ℕ}
    (hx : ComputableInPolyTime x encIn encBits) (hm : ComputableInPolyTime m encIn encUnary)
    (hO : ComputableInPolyTime O encIn encNat) :
    ComputableInPolyTime (fun y => rules tm (x y) (m y) (O y)) encIn (encList encRule) := by
  unfold rules
  have h1 := initCtlRule_poly tm hm hO
  have h2 := initCellRules_poly (k := k) (State := State) hm
  have h3 := inSymRules_poly (k := k) (State := State) hx hm
  have h4 := moveInRules_poly (k := k) (State := State) hx hm
  have h5 := succRules_poly (k := k) (State := State) hm
  have h6 := neqRules_poly (k := k) (State := State) hm
  have h7 := transRules_poly tm hm
  have h8 := inertiaRules_poly (k := k) (State := State) hm
  have h9 := ansRule_poly (k := k) (State := State) hm
  fun_prop

theorem inst_poly {x : γ → List Bool} {m O : γ → ℕ}
    (hx : ComputableInPolyTime x encIn encBits) (hm : ComputableInPolyTime m encIn encUnary)
    (hO : ComputableInPolyTime O encIn encNat) :
    ComputableInPolyTime (fun y => inst tm (x y) (m y) (O y)) encIn Spec.enc := by
  unfold inst prog Spec.enc
  have h1 := rules_poly tm hx hm hO
  have h2 : ComputableInPolyTime (fun y => (allRels : List (Rel k State)).map
      fun R => (rnum R, m y * R.nb)) encIn (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapConst _ fun R _ => ?_
    have : ComputableInPolyTime (fun y => m y * R.nb) encIn encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    fun_prop
  fun_prop

end

end FCProof.Lower
