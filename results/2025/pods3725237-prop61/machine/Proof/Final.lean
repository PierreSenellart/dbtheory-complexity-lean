import Proof.Window
import Spec

/-! # The reduction from any problem in `EXPSPACE` -/

namespace Proof

open Problem Turing Cslib.Complexity Turing.MultiTapeTM

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State] (tm : MultiTapeTM k Bool State)

/-- The number of address bits on inputs of length `n`. -/
def Nof (K C n : ℕ) : ℕ := n ^ K + n + C

/-- The reduction, on the encoded input. -/
noncomputable def red (K C : ℕ) (w : List Bool) : Instance :=
  (TM.sys tm (TM.toutT tm w)).inst (Nof K C w.length) (2 ^ (Nof K C w.length - 1) - 1)
    (TM.preT tm (2 ^ Nof K C w.length) (2 ^ (Nof K C w.length - 1)) w)

theorem two_pow_Nof (K C n : ℕ) (hC : 4 ≤ C) : 2 ^ Nof K C n = 2 * 2 ^ (Nof K C n - 1) := by
  rw [← pow_succ']; congr 1; unfold Nof; omega

theorem le_two_pow_Nof (K C n : ℕ) (hC : 4 ≤ C) : n + 4 ≤ 2 ^ (Nof K C n - 1) := by
  have h1 : n + 3 ≤ Nof K C n - 1 := by unfold Nof; omega
  have h2 : n + 4 ≤ 2 ^ (n + 3) := by
    have := Nat.lt_two_pow_self (n := n + 3); omega
  exact h2.trans (Nat.pow_le_pow_right (by norm_num) h1)

theorem red_isYes_iff (K C : ℕ) (hC : 4 ≤ C) (w : List Bool)
    (hwin : ∀ t, TM.InWin (2 ^ Nof K C w.length) (2 ^ (Nof K C w.length - 1))
      (tm.runFrom (tm.initCfg w) t)) :
    IsYes 5 (red tm K C w) ↔ ¬ ∃ T, (tm.runFrom (tm.initCfg w) T).state = none ∧
      (tm.runFrom (tm.initCfg w) T).output = [false] := by
  have hgeo := le_two_pow_Nof K C w.length hC
  have hW := two_pow_Nof K C w.length hC
  have hN : 2 ≤ Nof K C w.length := by unfold Nof; omega
  rw [← TM.valid_iff tm _ hN hgeo hwin]
  unfold red
  set N := Nof K C w.length
  set Z0 := 2 ^ (N - 1)
  have hpre : TM.preT tm (2 ^ N) Z0 w =
      TM.tileAt (2 ^ N) Z0 (tm.initCfg w) (Z0 - 1 + 0) ::
        (List.range (w.length + 1)).map fun p => TM.tileAt (2 ^ N) Z0 (tm.initCfg w) (Z0 - 1 + (p + 1)) := by
    simp only [TM.preT, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl
  rw [hpre]
  apply Sys.isYes_inst_iff
  · exact hN
  · omega
  · simp; omega
  · exact Option.some_ne_none _
  · change TM.tileAt _ _ _ _ ≠ none
    rw [TM.tileAt_inner _ (by omega) (by omega)]; exact Option.some_ne_none _
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
    simp at hj
    change TM.tileAt _ _ _ _ ≠ none
    rw [TM.tileAt_inner _ (by omega) (by omega)]; exact Option.some_ne_none _
  · refine ⟨some ⟨fun _ => none, fun _ => false, none, false, ⟨none, none, fun _ => none, .o false⟩⟩,
      (TM.sys_acc tm _ _).2 ⟨rfl, rfl⟩, Option.some_ne_none _⟩

end Proof
