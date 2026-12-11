import Spec
import Proof.HardSem
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# The reduction from `TQBFCNF` is polynomial-time
-/

namespace Hard

open Turing.MultiTapeTM Problem Spec Cslib.Complexity Cslib.Logic.PL

theorem enc_eq_encInstance : (Spec.enc : Instance ↪ List Bool) = encInstance := by
  ext T : 1
  exact enc_apply T

/-! ### Finite sets -/

theorem encFinsetNat_apply (s : Finset ℕ) :
    encFinsetNat s = encList encNat (s.sort (· ≤ ·)) := rfl

section Finsets

variable {γ : Type} {encIn : γ ↪ List Bool}

@[fun_prop]
theorem fs_singleton {f : γ → ℕ} (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun x => ({f x} : Finset ℕ)) encIn encFinsetNat :=
  (show ComputableInPolyTime (fun x => [f x]) encIn (encList encNat) by fun_prop).of_enc_eq
    fun x => by rw [encFinsetNat_apply]; simp

@[fun_prop]
theorem fs_range {f : γ → ℕ} (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x => Finset.range (f x)) encIn encFinsetNat :=
  (show ComputableInPolyTime (fun x => (List.range (f x)).map (fun k => k)) encIn
    (encList encNat) by fun_prop).of_enc_eq
    fun x => by rw [encFinsetNat_apply]; simp

theorem fs_empty : ComputableInPolyTime (fun _ : γ => (∅ : Finset ℕ)) encIn encFinsetNat :=
  ComputableInPolyTime.const _

theorem sort_zero_succ (k : ℕ) : (({0, k + 1} : Finset ℕ).sort (· ≤ ·)) = [0, k + 1] := by
  have h := (List.toFinset_sort (r := (· ≤ ·)) (l := [0, k + 1]) (by simp)).mpr (by simp)
  simpa using h

@[fun_prop]
theorem fs_cellResets {k : γ → ℕ} {b : γ → Bool} (hk : ComputableInPolyTime k encIn encUnary)
    (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun x => Sweep.cellResets (k x) (b x)) encIn encFinsetNat :=
  (show ComputableInPolyTime (fun x => if b x then [0, k x + 1] else [0]) encIn
    (encList encNat) by fun_prop).of_enc_eq
    fun x => by
      unfold Sweep.cellResets
      split_ifs <;> rw [encFinsetNat_apply] <;> simp [sort_zero_succ]

end Finsets

/-! ### The QBF machine -/

abbrev X := List (ℕ × ℕ) × CNF ℕ

theorem p_roundVars : ComputableInPolyTime (fun x : X => QBF.roundVars x.1) encPrenexCNF
    (encList encNat) := by
  unfold QBF.roundVars; fun_prop

theorem p_qexList : ComputableInPolyTime (fun x : X => qexList x.1) encPrenexCNF
    (encList encBool) := by
  unfold qexList; fun_prop

theorem p_nQ : ComputableInPolyTime (fun x : X => nQ x.1) encPrenexCNF encUnary := by
  unfold nQ; fun_prop

theorem p_nL : ComputableInPolyTime (fun x : X => nL x.2) encPrenexCNF encUnary := by
  unfold nL; fun_prop

theorem p_qvar : ComputableInPolyTime (fun p : X × ℕ => qvar p.1.1 p.2)
    (encPair encPrenexCNF encUnary) encNat := by
  unfold qvar
  exact ComputableInPolyTime.listGetDWithInput
    (p_roundVars.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _) 0

theorem p_qex : ComputableInPolyTime (fun p : X × ℕ => qex p.1.1 p.2)
    (encPair encPrenexCNF encUnary) encBool := by
  unfold qex
  exact ComputableInPolyTime.listGetDWithInput
    (p_qexList.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _) true

theorem p_lastpos : ComputableInPolyTime (fun p : X × ℕ => lastpos p.1.1 p.2)
    (encPair encPrenexCNF encNat) (encOption encUnary) := by
  unfold lastpos lastposUpTo
  have h1 : ComputableInPolyTime (fun p : X × ℕ => (List.range (nQ p.1.1)).reverse)
      (encPair encPrenexCNF encNat) (encList encUnary) := by
    have := p_nQ.comp (ComputableInPolyTime.fst encPrenexCNF encNat)
    fun_prop
  have h2 : ComputableInPolyTime (fun q : (X × ℕ) × ℕ => qvar q.1.1.1 q.2 == q.1.2)
      (encPair (encPair encPrenexCNF encNat) encUnary) encBool := by
    have := p_qvar.comp ((ComputableInPolyTime.fst encPrenexCNF encNat).comp
      (ComputableInPolyTime.fst _ encUnary) |>.prod (ComputableInPolyTime.snd _ encUnary))
    fun_prop
  exact ComputableInPolyTime.findWithInput h1 h2

abbrev encLitIn : X × (ℕ × (ℕ × Bool)) ↪ List Bool :=
  encPair encPrenexCNF (encPair encUnary (encPair encUnary encBool))

theorem p_lit : ComputableInPolyTime (fun p : X × (ℕ × (ℕ × Bool)) =>
    lit p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) encLitIn encBool := by
  unfold lit
  have hl : ComputableInPolyTime (fun q : (X × (ℕ × (ℕ × Bool))) × (ℕ × Bool) =>
      lastpos q.1.1.1 q.2.1) (encPair encLitIn (encPair encNat encBool)) (encOption encUnary) :=
    p_lastpos.comp (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
  fun_prop

section Compose

variable {γ : Type} {encIn : γ ↪ List Bool}

@[fun_prop]
theorem c_nQ {f : γ → X} (hf : ComputableInPolyTime f encIn encPrenexCNF) :
    ComputableInPolyTime (fun y => nQ (f y).1) encIn encUnary := p_nQ.comp hf

@[fun_prop]
theorem c_nL {f : γ → X} (hf : ComputableInPolyTime f encIn encPrenexCNF) :
    ComputableInPolyTime (fun y => nL (f y).2) encIn encUnary := p_nL.comp hf

@[fun_prop]
theorem c_qex {f : γ → X} {q : γ → ℕ} (hf : ComputableInPolyTime f encIn encPrenexCNF)
    (hq : ComputableInPolyTime q encIn encUnary) :
    ComputableInPolyTime (fun y => qex (f y).1 (q y)) encIn encBool := p_qex.comp (hf.prod hq)

@[fun_prop]
theorem c_lit {f : γ → X} {k j : γ → ℕ} {b : γ → Bool}
    (hf : ComputableInPolyTime f encIn encPrenexCNF) (hk : ComputableInPolyTime k encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun y => lit (f y).1 (f y).2 (k y) (j y) (b y)) encIn encBool :=
  p_lit.comp (hf.prod (hk.prod (hj.prod hb)))

end Compose

abbrev encCellIn : X × (ℕ × (ℕ × (Bool × Bool))) ↪ List Bool :=
  encPair encPrenexCNF (encPair encUnary (encPair encUnary (encPair encBool encBool)))

theorem p_qcell : ComputableInPolyTime (fun p : X × (ℕ × (ℕ × (Bool × Bool))) =>
    qcell p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) encCellIn (encPair encBool encBool) := by
  unfold qcell sc upL upV upBase clBase doneBase
  fun_prop

theorem p_qfin : ComputableInPolyTime (fun p : X × (ℕ × Bool) =>
    qfin p.1.1 p.1.2 p.2.1 p.2.2) (encPair encPrenexCNF (encPair encUnary encBool)) encUnary := by
  unfold qfin sc upL upV cCl cUp cDone Sweep.bnat
  unfold upBase clBase doneBase
  fun_prop

section Compose2

variable {γ : Type} {encIn : γ ↪ List Bool}

@[fun_prop]
theorem c_qcell {f : γ → X} {c j : γ → ℕ} {a b : γ → Bool}
    (hf : ComputableInPolyTime f encIn encPrenexCNF) (hc : ComputableInPolyTime c encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) (ha : ComputableInPolyTime a encIn encBool)
    (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun y => qcell (f y).1 (f y).2 (c y) (j y) (a y) (b y)) encIn
      (encPair encBool encBool) :=
  p_qcell.comp (hf.prod (hc.prod (hj.prod (ha.prod hb))))

@[fun_prop]
theorem c_qfin {f : γ → X} {c : γ → ℕ} {a : γ → Bool}
    (hf : ComputableInPolyTime f encIn encPrenexCNF) (hc : ComputableInPolyTime c encIn encUnary)
    (ha : ComputableInPolyTime a encIn encBool) :
    ComputableInPolyTime (fun y => qfin (f y).1 (f y).2 (c y) (a y)) encIn encUnary :=
  p_qfin.comp (hf.prod (hc.prod ha))

end Compose2

theorem machine_tCell (ps : List (ℕ × ℕ)) (ψ : CNF ℕ) (c k : ℕ) (a bit : Bool) :
    (machine ps ψ).tCell c k a bit =
      ⟨2 + ((c * (nQ ps + 1) + k) * 2 + Sweep.bnat a), .top,
        .and (.atom 0 .eq 1 1) (.atom (k + 1) (if bit then .eq else .gt) (nQ ps + 1) 1),
        {2 + (((c * (nQ ps + 1) + k) * 2 + Sweep.bnat a) * 2 + Sweep.bnat bit)},
        Sweep.cellResets k (qcell ps ψ c (k + 1) a bit).2,
        if k + 1 < nQ ps + 1 then
          2 + ((c * (nQ ps + 1) + (k + 1)) * 2 + Sweep.bnat (qcell ps ψ c (k + 1) a bit).1)
        else 2 + ((qfin ps ψ c (qcell ps ψ c (k + 1) a bit).1 * (nQ ps + 1) + 0) * 2 +
          Sweep.bnat false)⟩ := rfl

def cellT (p : X × (ℕ × (ℕ × (Bool × Bool)))) : Transition :=
  (machine p.1.1 p.1.2).tCell p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

set_option maxHeartbeats 1000000 in
theorem p_tCell : ComputableInPolyTime cellT encCellIn encTransition := by
  unfold cellT
  simp only [machine_tCell]
  have hx : ComputableInPolyTime (fun p : X × (ℕ × (ℕ × (Bool × Bool))) => p.1) encCellIn encPrenexCNF :=
    ComputableInPolyTime.fst _ _
  have hc : ComputableInPolyTime (fun p : X × (ℕ × (ℕ × (Bool × Bool))) => p.2.1) encCellIn encUnary := by
    fun_prop
  have hk : ComputableInPolyTime (fun p : X × (ℕ × (ℕ × (Bool × Bool))) => p.2.2.1) encCellIn encUnary := by
    fun_prop
  have ha : ComputableInPolyTime (fun p : X × (ℕ × (ℕ × (Bool × Bool))) => p.2.2.2.1) encCellIn encBool := by
    fun_prop
  have hb : ComputableInPolyTime (fun p : X × (ℕ × (ℕ × (Bool × Bool))) => p.2.2.2.2) encCellIn encBool := by
    fun_prop
  have hcell := c_qcell hx hc (hk.unary_add' (ComputableInPolyTime.const 1)) ha hb
  have hsrc : ComputableInPolyTime (fun p : X × (ℕ × (ℕ × (Bool × Bool))) =>
      2 + ((p.2.1 * (nQ p.1.1 + 1) + p.2.2.1) * 2 + Sweep.bnat p.2.2.2.1)) encCellIn encNat := by
    unfold Sweep.bnat; fun_prop
  have hguard : ComputableInPolyTime (fun p : X × (ℕ × (ℕ × (Bool × Bool))) =>
      ClockCond.and (.atom 0 .eq 1 1)
        (.atom (p.2.2.1 + 1) (if p.2.2.2.2 then .eq else .gt) (nQ p.1.1 + 1) 1))
      encCellIn encClockCond := by
    fun_prop
  have hlab : ComputableInPolyTime (fun p : X × (ℕ × (ℕ × (Bool × Bool))) =>
      ({2 + (((p.2.1 * (nQ p.1.1 + 1) + p.2.2.1) * 2 + Sweep.bnat p.2.2.2.1) * 2 +
        Sweep.bnat p.2.2.2.2)} : Finset ℕ)) encCellIn encFinsetNat := by
    unfold Sweep.bnat; fun_prop
  have hres : ComputableInPolyTime (fun p : X × (ℕ × (ℕ × (Bool × Bool))) =>
      Sweep.cellResets p.2.2.1 (qcell p.1.1 p.1.2 p.2.1 (p.2.2.1 + 1) p.2.2.2.1 p.2.2.2.2).2)
      encCellIn encFinsetNat := by
    have := (ComputableInPolyTime.snd encBool encBool).comp hcell
    exact fs_cellResets hk this
  have hdst : ComputableInPolyTime (fun p : X × (ℕ × (ℕ × (Bool × Bool))) =>
      if p.2.2.1 + 1 < nQ p.1.1 + 1 then
          2 + ((p.2.1 * (nQ p.1.1 + 1) + (p.2.2.1 + 1)) * 2 +
            Sweep.bnat (qcell p.1.1 p.1.2 p.2.1 (p.2.2.1 + 1) p.2.2.2.1 p.2.2.2.2).1)
        else 2 + ((qfin p.1.1 p.1.2 p.2.1
          (qcell p.1.1 p.1.2 p.2.1 (p.2.2.1 + 1) p.2.2.2.1 p.2.2.2.2).1 * (nQ p.1.1 + 1) + 0) * 2 +
          Sweep.bnat false)) encCellIn encNat := by
    have h1 := (ComputableInPolyTime.fst encBool encBool).comp hcell
    have h2 := c_qfin hx hc h1
    unfold Sweep.bnat
    fun_prop
  exact encTransition_mk_polyTime hsrc encPred_top_polyTime hguard hlab hres hdst

attribute [irreducible] cellT

def cellsX (x : X) : List Transition :=
  (List.range (doneBase x.1 x.2 + 2)).flatMap fun c =>
    (List.range (nQ x.1 + 1)).flatMap fun k => [false, true].flatMap fun a =>
      [false, true].map fun bit => cellT (x, (c, (k, (a, bit))))

theorem cells_eq (x : X) : (machine x.1 x.2).cells = cellsX x := by
  unfold cellsX cellT; rfl

theorem p_cellsX : ComputableInPolyTime cellsX encPrenexCNF (encList encTransition) := by
  have h4 : ComputableInPolyTime (fun y : X × (ℕ × (ℕ × Bool)) =>
      [false, true].map fun bit => cellT (y.1, (y.2.1, (y.2.2.1, (y.2.2.2, bit)))))
      (encPair encPrenexCNF (encPair encUnary (encPair encUnary encBool)))
      (encList encTransition) := by
    apply ComputableInPolyTime.mapConst
    intro i _
    have ht : ComputableInPolyTime (fun y : X × (ℕ × (ℕ × Bool)) =>
        (y.1, (y.2.1, (y.2.2.1, (y.2.2.2, i)))))
        (encPair encPrenexCNF (encPair encUnary (encPair encUnary encBool))) encCellIn := by
      fun_prop
    exact p_tCell.comp ht
  have h3 : ComputableInPolyTime (fun y : X × (ℕ × ℕ) =>
      [false, true].flatMap fun a => [false, true].map fun bit =>
        cellT (y.1, (y.2.1, (y.2.2, (a, bit)))))
      (encPair encPrenexCNF (encPair encUnary encUnary)) (encList encTransition) := by
    apply ComputableInPolyTime.flatMapConst
    intro i _
    have ht : ComputableInPolyTime (fun y : X × (ℕ × ℕ) => (y.1, (y.2.1, (y.2.2, i))))
        (encPair encPrenexCNF (encPair encUnary encUnary))
        (encPair encPrenexCNF (encPair encUnary (encPair encUnary encBool))) := by
      fun_prop
    have := h4.comp ht
    simp only [Function.comp_def] at this
    exact this
  have h2 : ComputableInPolyTime (fun y : X × ℕ =>
      (List.range (nQ y.1.1 + 1)).flatMap fun k => [false, true].flatMap fun a =>
        [false, true].map fun bit => cellT (y.1, (y.2, (k, (a, bit)))))
      (encPair encPrenexCNF encUnary) (encList encTransition) := by
    apply ComputableInPolyTime.flatMapWithInput
    · have := p_nQ.comp (ComputableInPolyTime.fst encPrenexCNF encUnary)
      fun_prop
    · have ht : ComputableInPolyTime (fun q : (X × ℕ) × ℕ => (q.1.1, (q.1.2, q.2)))
          (encPair (encPair encPrenexCNF encUnary) encUnary)
          (encPair encPrenexCNF (encPair encUnary encUnary)) := by
        fun_prop
      have := h3.comp ht
      simp only [Function.comp_def] at this
      exact this
  unfold cellsX
  apply ComputableInPolyTime.flatMapWithInput
  · unfold doneBase; fun_prop
  · exact h2

def nX (x : X) : ℕ := nQ x.1 + 1

def CX (x : X) : ℕ := doneBase x.1 x.2 + 2

def accLabX (x : X) : ℕ := 2 + CX x * nX x * 4

def tInitX (x : X) : Transition := ⟨0, .top, .top, {0}, Finset.range (nX x + 1), 1⟩

def tStartX (x : X) : Transition :=
  ⟨1, .top, .atom 0 .eq (nX x) 1, {1}, {0}, 2 + ((cDn 0 * nX x + 0) * 2 + Sweep.bnat false)⟩

def loopSt (x : X) : ℕ := 2 + ((cDone x.1 x.2 true * nX x + 0) * 2 + Sweep.bnat false)

def tLoopX (x : X) (r : Finset ℕ) : Transition :=
  ⟨loopSt x, .top, .top, {accLabX x}, r, loopSt x⟩

def instX (x : X) : Instance :=
  ⟨2 + CX x * nX x * 2, accLabX x + 1, nX x + 1,
    [tInitX x, tStartX x] ++ cellsX x ++ [tLoopX x {0}, tLoopX x ∅], 0, ∅⟩

theorem toInstance_eq (x : X) : (machine x.1 x.2).toInstance = instX x := by
  rw [instX, ← cells_eq]
  rfl

theorem p_nX : ComputableInPolyTime nX encPrenexCNF encUnary := by unfold nX; fun_prop

attribute [irreducible] nX

theorem p_CX : ComputableInPolyTime CX encPrenexCNF encUnary := by
  unfold CX doneBase; fun_prop

theorem p_accLabX : ComputableInPolyTime accLabX encPrenexCNF encUnary := by
  unfold accLabX; have := p_nX; have := p_CX; fun_prop

theorem p_tInitX : ComputableInPolyTime tInitX encPrenexCNF encTransition := by
  unfold tInitX
  have := p_nX
  exact encTransition_mk_polyTime (by fun_prop) encPred_top_polyTime
    (ComputableInPolyTime.const _) (by fun_prop) (by fun_prop) (by fun_prop)

theorem p_tStartX : ComputableInPolyTime tStartX encPrenexCNF encTransition := by
  have e : tStartX = fun x => ⟨1, .top, .atom 0 .eq (nX x) 1, {1}, {0}, 2⟩ := by
    funext x; simp [tStartX, cDn, Sweep.bnat]
  rw [e]
  have h := p_nX
  have hg : ComputableInPolyTime (fun x : X => ClockCond.atom 0 .eq (nX x) 1) encPrenexCNF
      encClockCond :=
    encClockCond_atom_polyTime (ComputableInPolyTime.const _) (ComputableInPolyTime.const _)
      (ComputableInPolyTime.unary_to_binary.comp h) (ComputableInPolyTime.const _)
  exact encTransition_mk_polyTime (ComputableInPolyTime.const _) encPred_top_polyTime
    hg (ComputableInPolyTime.const _) (ComputableInPolyTime.const _)
    (ComputableInPolyTime.const _)

set_option maxHeartbeats 4000000 in
theorem p_loopSt : ComputableInPolyTime loopSt encPrenexCNF encUnary := by
  have e : loopSt = fun x => 2 + (((doneBase x.1 x.2 + 1) * nX x + 0) * 2 + 0) := by
    funext x; simp [loopSt, cDone, Sweep.bnat]
  rw [e]
  unfold doneBase
  have := p_nX
  fun_prop

theorem p_tLoopX (r : Finset ℕ) : ComputableInPolyTime (fun x => tLoopX x r) encPrenexCNF
    encTransition := by
  unfold tLoopX
  have h1 := ComputableInPolyTime.unary_to_binary.comp p_loopSt
  have h2 := ComputableInPolyTime.unary_to_binary.comp p_accLabX
  exact encTransition_mk_polyTime h1 encPred_top_polyTime
    (ComputableInPolyTime.const _) (fs_singleton h2) (ComputableInPolyTime.const _) h1

attribute [irreducible] CX accLabX tInitX tStartX loopSt tLoopX cellsX

theorem p_instX : ComputableInPolyTime instX encPrenexCNF encInstance := by
  unfold instX
  have htr : ComputableInPolyTime (fun x : X =>
      [tInitX x, tStartX x] ++ cellsX x ++ [tLoopX x {0}, tLoopX x ∅])
      encPrenexCNF (encList encTransition) := by
    have hc := ComputableInPolyTime.cons encTransition
    have ha := ComputableInPolyTime.listAppend encTransition
    have hnil : ComputableInPolyTime (fun _ : X => ([] : List Transition)) encPrenexCNF
      (encList encTransition) := ComputableInPolyTime.const _
    have h1 := hc.comp (p_tLoopX ∅ |>.prod hnil)
    have h2 := hc.comp (p_tLoopX {0} |>.prod h1)
    have h3 := hc.comp (p_tStartX.prod hnil)
    have h4 := hc.comp (p_tInitX.prod h3)
    have h5 := ha.comp (h4.prod p_cellsX)
    have h6 := ha.comp (h5.prod h2)
    exact h6
  have := p_nX
  have := p_CX
  have := p_accLabX
  exact encInstance_mk_polyTime (by fun_prop) (by fun_prop) (by fun_prop) htr (by fun_prop)
    (ComputableInPolyTime.const _)

set_option maxHeartbeats 4000000 in
theorem p_red : ComputableInPolyTime red encPrenexCNF Spec.enc := by
  rw [enc_eq_encInstance]
  have e : red = fun x => if closedB x then instX x else trivInst := by
    funext x; unfold red; rw [toInstance_eq]
  rw [e]
  have hc : ComputableInPolyTime closedB encPrenexCNF encBool := by
    unfold closedB
    have h1 : ComputableInPolyTime (fun q : (X × List (ℕ × Bool)) × (ℕ × Bool) =>
        q.1.1.1.any fun p => p.1 == q.2.1 || p.2 == q.2.1)
        (encPair (encPair encPrenexCNF (encList (encPair encNat encBool))) (encPair encNat encBool))
        encBool := by
      apply ComputableInPolyTime.anyWithInput
      · fun_prop
      · fun_prop
    have h2 : ComputableInPolyTime (fun q : X × List (ℕ × Bool) =>
        q.2.all fun l => q.1.1.any fun p => p.1 == l.1 || p.2 == l.1)
        (encPair encPrenexCNF (encList (encPair encNat encBool))) encBool := by
      apply ComputableInPolyTime.allWithInput
      · fun_prop
      · exact h1
    apply ComputableInPolyTime.allWithInput
    · fun_prop
    · exact h2
  exact ComputableInPolyTime.ite hc p_instX (ComputableInPolyTime.const _)


/-- **`PSPACE`-hardness.** -/
theorem pspaceHard : PSPACEHard Spec.enc {T | IsYes T} := by
  intro α enc A hA
  obtain ⟨g, hg, hgA⟩ := TQBFCNF_pspaceHard enc Aᶜ (compl_mem_PSPACE hA)
  refine ⟨fun a => red (g a), p_red.comp hg, fun a => ?_⟩
  have h1 := hgA a
  have h2 := red_correct (g a)
  simp only [Set.mem_compl_iff] at h1
  simp only [Set.mem_setOf_eq]
  tauto

end Hard
