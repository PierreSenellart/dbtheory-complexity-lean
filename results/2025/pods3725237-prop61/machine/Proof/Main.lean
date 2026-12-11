import Proof.RedPoly

namespace Proof

open Problem Turing Cslib.Complexity Turing.MultiTapeTM

theorem two_pow_ge (K C n c1 c2 : ℕ) (hC : C = c1 + c2 + 4) :
    c1 * 2 ^ n ^ K + c2 + 1 ≤ 2 ^ (Nof K C n - 1) := by
  have h1 : 2 ^ (Nof K C n - 1) = 2 ^ (n ^ K) * 2 ^ (n + C - 1) := by
    rw [← pow_add]; congr 1; unfold Nof; omega
  have h2 : C ≤ 2 ^ (n + C - 1) := by
    have := Nat.lt_two_pow_self (n := n + C - 1); omega
  have h3 : 1 ≤ 2 ^ n ^ K := Nat.one_le_two_pow
  rw [h1]
  calc c1 * 2 ^ n ^ K + c2 + 1 ≤ 2 ^ n ^ K * C := by subst hC; nlinarith
    _ ≤ 2 ^ n ^ K * 2 ^ (n + C - 1) := Nat.mul_le_mul_left _ h2

end Proof

open Proof Problem Turing Cslib.Complexity Turing.MultiTapeTM in
theorem main_aux : MainStatement := by
  refine ⟨5, ?_⟩
  intro α enc A hA
  obtain ⟨K, hK⟩ := mem_EXPSPACE_iff.1 hA
  obtain ⟨c1, c2, t, kk, State, hfin, tm, htm⟩ := hK
  have := Fintype.ofFinite State
  classical
  set C := c1 + c2 + 4 with hC
  refine ⟨fun a => red tm K C (enc a), ?_, fun a => ?_⟩
  · have h1 := red_polyTime' tm K C (by omega)
    have h2 : ComputableInPolyTime (fun a => enc a) enc encBits := by polytime
    exact h1.comp h2
  · obtain ⟨⟨u, hu, hout⟩, -, hspace⟩ := htm a
    have hwin : ∀ t', TM.InWin (2 ^ Nof K C (enc a).length) (2 ^ (Nof K C (enc a).length - 1))
        (tm.runFrom (tm.initCfg (enc a)) t') := by
      intro t' i
      have h1 := TM.abs_pos_lt_space tm hspace t' i
      have h2 := two_pow_ge K C (enc a).length c1 c2 hC
      have h3 := two_pow_Nof K C (enc a).length (by omega)
      dsimp only at h1
      have h1' := abs_le.1 (show |(tm.runFrom (tm.initCfg (enc a)) t').workTapePos i| ≤
        ((c1 * 2 ^ (enc a).length ^ K + c2 : ℕ) : ℤ) - 1 by omega)
      rw [h3]
      have h2' : ((c1 * 2 ^ (enc a).length ^ K + c2 + 1 : ℕ) : ℤ) ≤
          ((2 ^ (Nof K C (enc a).length - 1) : ℕ) : ℤ) := by exact_mod_cast h2
      push_cast at h1' h2' ⊢
      constructor <;> omega
    change a ∈ A ↔ IsYes 5 (red tm K C (enc a))
    rw [red_isYes_iff tm K C (by omega) (enc a) hwin]
    have hout' : (tm.runFrom (tm.initCfg (enc a)) u).output = [indicator A a] := hout
    constructor
    · rintro ha ⟨T, hT, hT'⟩
      have e1 := MultiTapeTM.runFrom_eq_of_halt tm (tm.initCfg (enc a)) (le_max_left T u) hT
      have e2 := MultiTapeTM.runFrom_eq_of_halt tm (tm.initCfg (enc a)) (le_max_right T u) hu
      have : [indicator A a] = [false] := by rw [← hout', ← hT', ← e1, e2]
      simp [indicator, ha] at this
    · intro h
      by_contra ha
      exact h ⟨u, hu, by rw [hout']; simp [indicator, ha]⟩
