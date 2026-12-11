import Proof.Machine.Defs

/-!
# Rows of configurations satisfy the tile constraints
-/

set_option linter.unusedSectionVars false

namespace ProofMachine

open Turing ProofTiling

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State] (tm : MultiTapeTM k Bool State)
variable {x : List Bool}

theorem isymAt_read (z : ℕ) (hz : z < x.length + 2) :
    (isymAt x (z : ℤ)).read = (if z = 0 then none else if z = x.length + 1 then none
      else x[z - 1]?) := by
  unfold isymAt
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;> simp_all [ISym.read] <;> try omega
  · rw [List.getElem?_eq_getElem (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show z - 1 < x.length by omega)]

theorem inputSymbol_eq (cfg : Cfg k Bool State x) :
    cfg.inputSymbol = (isymAt x (cfg.inputPos.val : ℤ)).read := by
  have hlt := cfg.inputPos.isLt
  rw [Cfg.inputSymbol_eq_inputAt, isymAt_read _ hlt]
  unfold inputAt
  split_ifs with h1 h2
  · rfl
  · rw [h2]; simp
  · rfl

theorem isymAt_eq_out_iff (z : ℤ) : isymAt x z = .out ↔ (z < 0 ∨ z > x.length + 1) := by
  unfold isymAt
  split_ifs with h1 h2 h3 <;> simp <;> omega

theorem isymAt_eq_lend_iff (z : ℤ) : isymAt x z = .lend ↔ z = 0 := by
  unfold isymAt
  split_ifs with h1 h2 h3 <;> simp_all <;> omega

theorem isymAt_eq_rend_iff (z : ℤ) : isymAt x z = .rend ↔ z = x.length + 1 := by
  unfold isymAt
  split_ifs with h1 h2 h3 <;> simp_all <;> omega

section Rep

variable {c W : ℕ}

theorem rep_ok (cfg : Cfg k Bool State x) (a : ℕ) : Ok (rep c W cfg a) := by
  refine ⟨fun i hi => ?_, fun hi => ?_⟩
  · simp only [rep, decide_eq_true_eq] at hi ⊢
    simp [Cfg.workTapeSymbols, hi]
  · simp only [rep, decide_eq_true_eq] at hi ⊢
    rw [inputSymbol_eq, hi]

theorem rep_H (cfg : Cfg k Bool State x) (a : ℕ) (ha : a + 1 < W) :
    H (rep c W cfg a) (rep c W cfg (a + 1)) := by
  refine ⟨rep_ok cfg a, rep_ok cfg (a + 1), rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · funext i; simp only [rep, decide_eq_decide]; push_cast; omega
  · simp only [rep, decide_eq_decide]; push_cast; omega
  · funext i; simp only [rep, decide_eq_decide]; push_cast; simp only [true_and]; omega
  · simp only [rep, decide_eq_decide]; push_cast; simp only [true_and]; omega

theorem rep_EL (cfg : Cfg k Bool State x) : EL (rep c W cfg 0) := by
  refine ⟨by simp [rep], ?_⟩
  funext i; simp [rep]

theorem rep_ER (cfg : Cfg k Bool State x) (hW : 1 ≤ W) : ER (rep c W cfg (W - 1)) := by
  refine ⟨by simp [rep]; omega, ?_⟩
  funext i; simp [rep]; omega

/-- Heads well inside the row. -/
def Bnd (c : ℕ) (cfg : Cfg k Bool State x) : Prop := ∀ i, |cfg.workTapePos i| + 2 ≤ (c : ℤ)

theorem input_move (n j : ℕ) (hj : j ≤ n + 1) (z : ℤ) (d : SignType) :
    (min ((n : ℤ) + 1) (max 0 ((j : ℤ) + (d : ℤ))) = z) ↔
      (((j : ℤ) = z - 1 ∧ d = .pos ∧ ¬ (z < 0 ∨ z > n + 1)) ∨
        ((j : ℤ) = z ∧ (d = 0 ∨ (d = .neg ∧ z = 0) ∨ (d = .pos ∧ z = n + 1))) ∨
        ((j : ℤ) = z + 1 ∧ d = .neg ∧ ¬ (z < 0 ∨ z > n + 1))) := by
  rcases d with _ | _ | _ <;>
    simp only [SignType.zero_eq_zero, SignType.neg_eq_neg_one, SignType.pos_eq_one,
      SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one] <;>
    simp <;> omega

theorem rep_V (cfg : Cfg k Bool State x) (hc : x.length + 4 ≤ c) (hW : W = 2 * c)
    (hb : Bnd c cfg) (a : ℕ) (ha : a < W) :
    V tm (rep c W cfg a) (rep c W (tm.step cfg) a) := by
  rcases hq : cfg.state with _ | q
  · rw [MultiTapeTM.step_of_halt hq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try funext i) <;> simp [rep, nst, nov, nifl, ncnt, nfl, hq]
  · rw [MultiTapeTM.step_of_state hq]
    set act := tm.tr q cfg.inputSymbol cfg.workTapeSymbols with hact
    have hj := cfg.inputPos.isLt
    refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
    · simp [rep, nst, hq, hact]
    · simp only [rep, nov, hq, Action.apply_output, ← hact]
      exact OutView.ofList_append_toList _ _
    · simp only [rep, nifl, hq, ← hact, Action.apply_inputPos, decide_eq_decide,
        decide_eq_true_eq]
      simp only [ne_eq, isymAt_eq_out_iff, isymAt_eq_lend_iff, isymAt_eq_rend_iff]
      have h1 := val_moveInputPos_eq cfg.inputPos act.inputTape
      rw [h1]
      generalize act.inputTape = d
      rcases d with _ | _ | _ <;>
        simp only [SignType.zero_eq_zero, SignType.neg_eq_neg_one, SignType.pos_eq_one,
          SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one] <;>
        simp <;> omega
    · funext i
      simp only [rep, ncnt, hq, ← hact, decide_eq_true_eq]
      rw [Action.apply_workTapes_eq_ite]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rfl
    · funext i
      simp only [rep, nfl, hq, ← hact, Action.apply_workTapePos]
      congr 1
      apply propext
      have h1 := hb i
      have h3 := le_abs_self (cfg.workTapePos i)
      have h4 := neg_abs_le (cfg.workTapePos i)
      rcases (act.workTapes i).2 with _ | _ | _ <;>
        simp only [SignType.zero_eq_zero, SignType.neg_eq_neg_one, SignType.pos_eq_one,
          SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one] <;>
        simp <;> omega

end Rep

end ProofMachine
