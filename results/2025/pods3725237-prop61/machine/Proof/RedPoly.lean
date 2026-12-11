import Proof.Poly

/-! # The reduction is computable in polynomial time -/

namespace Proof

open Problem Turing Turing.MultiTapeTM

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State] (tm : MultiTapeTM k Bool State)

/-- The situation of an initial configuration. -/
def sit0 (o : Option Bool) : TM.Sit k State := ⟨some tm.q₀, o, fun _ => none, .e⟩

theorem sitOf_init (w : List Bool) : TM.sitOf (tm.initCfg w) = sit0 tm w[0]? := by
  simp only [TM.sitOf, sit0, Cfg.inputSymbol_eq_inputAt]
  simp [MultiTapeNTM.initCfg, Cfg.init, inputAt, Cfg.workTapeSymbols, TM.OV.ofList]
  rfl

/-- The code of the first-row tile away from the input. -/
noncomputable def Ftout (p : Bool × Bool) : List Bool :=
  TM.tileCode (some ⟨fun _ => none, fun _ => false, none, false,
    sit0 tm (if p.1 then none else some p.2)⟩ : TM.Tile k State)

/-- The code of a first-row tile on the input. -/
noncomputable def Fpre (p : Bool × Bool × Bool × Bool × Bool) : List Bool :=
  TM.tileCode (some ⟨fun _ => none, fun _ => p.1, some (if p.2.1 then none else some p.2.2.1), p.1,
    sit0 tm (if p.2.2.2.1 then none else some p.2.2.2.2)⟩ : TM.Tile k State)

theorem getElem?_zero_eq (w : List Bool) :
    w[0]? = if decide (w = []) then none else some (w.headD false) := by
  cases w <;> simp

theorem code_tout (w : List Bool) :
    TM.tileCode (TM.toutT tm w) = Ftout tm (decide (w = []), w.headD false) := by
  simp only [TM.toutT, Ftout, sitOf_init, getElem?_zero_eq]

theorem codes_pre (w : List Bool) (N : ℕ) (hN : 1 ≤ N) (hgeo : w.length + 4 ≤ 2 ^ (N - 1)) :
    (TM.preT tm (2 ^ N) (2 ^ (N - 1)) w).map TM.tileCode =
      (List.range (w.length + 2)).map fun p => Fpre tm (decide (p = 1),
        decide (p = 0 ∨ w.length < p), w.getD (p - 1) false, decide (w = []), w.headD false) := by
  have hW : 2 ^ N = 2 * 2 ^ (N - 1) := by
    rw [← pow_succ']; congr 1; omega
  simp only [TM.preT, List.map_map]
  apply List.map_congr_left
  intro p hp
  simp only [List.mem_range] at hp
  simp only [Function.comp]
  rw [TM.tileAt_inner _ (by omega) (by omega)]
  simp only [Fpre, TM.nwAt, sitOf_init, getElem?_zero_eq]
  congr 3
  · funext i
    simp only [MultiTapeNTM.initCfg, Cfg.init]
    exact decide_eq_decide.2 (by constructor <;> intro h <;> omega)
  · rw [if_pos (by omega)]
    congr 1
    simp only [inputAt]
    rw [show 2 ^ (N - 1) - 1 + p + 1 - 2 ^ (N - 1) = p by omega]
    by_cases h0 : p = 0
    · simp [h0]
    · rw [if_neg h0]
      by_cases h1 : w.length < p
      · rw [List.getElem?_eq_none (by omega)]; simp [h0, h1]
      · rw [List.getElem?_eq_getElem (by omega)]
        simp [h0, h1, List.getElem?_eq_getElem (show p - 1 < w.length by omega)]
  · simp only [MultiTapeNTM.initCfg, Cfg.init]
    exact decide_eq_decide.2 (by constructor <;> intro h <;> simp at h ⊢ <;> omega)

/-- The automata `L_j`, in computational form. -/
noncomputable def LF (N j : ℕ) : NFAData :=
  LC (TM.sys tm none).badQuadCodes ((TM.sys tm none).codes (TM.sys tm none).allT)
    ((TM.sys tm none).codes (TM.sys tm none).nonwallT)
    ((TM.sys tm none).codes (TM.sys tm none).badCells)
    ((TM.sys tm none).badPairs.map fun p => ((TM.sys tm none).code p.1, (TM.sys tm none).code p.2))
    N j

/-- The automaton `K`, in computational form. -/
noncomputable def KF (ct : List Bool) (N : ℕ) (pcs : List (List Bool)) : NFAData :=
  KC (TM.tileCode (none : TM.Tile k State)) ct ((TM.sys tm none).codes (TM.sys tm none).nonwallT)
    ((TM.sys tm none).codes (TM.sys tm none).accT) N pcs

/-- The codes of the first-row tiles on the input. -/
noncomputable def pcsF (w : List Bool) : List (List Bool) :=
  (List.range (w.length + 2)).map fun p => Fpre tm (decide (p = 1),
    decide (p = 0 ∨ w.length < p), w.getD (p - 1) false, decide (w = []), w.headD false)

/-- The computational form of the reduction. -/
noncomputable def redC (K C : ℕ) (w : List Bool) : Instance :=
  ⟨KF tm (Ftout tm (decide (w = []), w.headD false)) (Nof K C w.length) (pcsF tm w),
    (List.range (Nof K C w.length)).map (LF tm (Nof K C w.length))⟩

theorem KNFA_sys_eq (w : List Bool) (N : ℕ) (pcs : List (List Bool)) :
    (TM.sys tm (TM.toutT tm w)).KNFA N (2 ^ (N - 1) - 1) pcs =
      KC (TM.tileCode (none : TM.Tile k State)) (TM.tileCode (TM.toutT tm w))
        ((TM.sys tm none).codes (TM.sys tm none).nonwallT)
        ((TM.sys tm none).codes (TM.sys tm none).accT) N pcs :=
  KNFA_eq _ N pcs

theorem Lj_sys_eq (w : List Bool) (N j : ℕ) :
    (TM.sys tm (TM.toutT tm w)).Lj N j =
      LC (TM.sys tm none).badQuadCodes ((TM.sys tm none).codes (TM.sys tm none).allT)
        ((TM.sys tm none).codes (TM.sys tm none).nonwallT)
        ((TM.sys tm none).codes (TM.sys tm none).badCells)
        ((TM.sys tm none).badPairs.map fun p => ((TM.sys tm none).code p.1, (TM.sys tm none).code p.2))
        N j := by
  rw [Sys.Lj, GNFA_eq, FNFA_eq]
  rfl

theorem red_eq (K C : ℕ) (hC : 4 ≤ C) (w : List Bool) : red tm K C w = redC tm K C w := by
  have hgeo := le_two_pow_Nof K C w.length hC
  rw [red, Sys.inst, redC, Instance.mk.injEq]
  constructor
  · rw [KNFA_sys_eq, code_tout, KF, pcsF]
    congr 1
    exact codes_pre tm w _ (by unfold Nof; omega) hgeo
  · apply List.map_congr_left
    intro j _
    exact Lj_sys_eq tm w _ j

theorem red_polyTime' (K C : ℕ) (hC : 4 ≤ C) :
    ComputableInPolyTime (red tm K C) encBits Spec.enc := by
  have e : red tm K C = redC tm K C := funext (red_eq tm K C hC)
  rw [e]
  have hK : ComputableInPolyTime (fun p : List Bool × ℕ × List (List Bool) => KF tm p.1 p.2.1 p.2.2)
      (encPair encBits (encPair encUnary (encList encBits))) Spec.encNFA := by
    unfold KF; exact KC_polyTime _ _ _
  have hL : ComputableInPolyTime (fun p : ℕ × ℕ => LF tm p.1 p.2) (encPair encUnary encUnary)
      Spec.encNFA := by unfold LF; exact LC_polyTime _ _ _ _ _
  have hF1 : ComputableInPolyTime (Ftout tm) (encPair encBool encBool) encBits := by polytime
  have hF2 : ComputableInPolyTime (Fpre tm)
      (encPair encBool (encPair encBool (encPair encBool (encPair encBool encBool)))) encBits := by
    polytime
  have hN : ComputableInPolyTime (fun w : List Bool => Nof K C w.length) encBits encUnary := by
    unfold Nof; polytime
  have hpcs : ComputableInPolyTime (pcsF tm) encBits (encList encBits) := by
    unfold pcsF; polytime
  have hct : ComputableInPolyTime (fun w : List Bool => Ftout tm (decide (w = []), w.headD false))
      encBits encBits := by
    polytime
  have hp : ComputableInPolyTime (fun w : List Bool => (Ftout tm (decide (w = []), w.headD false),
      (Nof K C w.length, pcsF tm w))) encBits (encPair encBits (encPair encUnary (encList encBits))) := by
    polytime
  have hL' : ComputableInPolyTime (fun w : List Bool => (List.range (Nof K C w.length)).map
      (LF tm (Nof K C w.length))) encBits (encList Spec.encNFA) := by
    apply ComputableInPolyTime.mapWithInput (encA := encUnary)
    · polytime
    · have hN' : ComputableInPolyTime (fun p : List Bool × ℕ => (Nof K C p.1.length, p.2))
          (encPair encBits encUnary) (encPair encUnary encUnary) := by
        unfold Nof; polytime
      exact ComputableInPolyTime.comp' (f := fun p : ℕ × ℕ => LF tm p.1 p.2)
        (g := fun p : List Bool × ℕ => (Nof K C p.1.length, p.2)) hL hN'
  have h1 := ComputableInPolyTime.comp'
    (f := fun p : List Bool × ℕ × List (List Bool) => KF tm p.1 p.2.1 p.2.2)
    (g := fun w : List Bool => (Ftout tm (decide (w = []), w.headD false),
      (Nof K C w.length, pcsF tm w))) hK hp
  exact Spec.encInstance_mk_polyTime h1 hL'

end Proof
