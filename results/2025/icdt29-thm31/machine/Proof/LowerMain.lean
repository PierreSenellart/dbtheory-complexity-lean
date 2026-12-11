import Proof.LowerRun
import Proof.LowerWF
import Proof.LowerPoly
import CslibFrontier.Computability.Complexity.Classes.EXP

/-!
# FC-Datalog model checking is `EXP`-hard (Lemma 3.3)

Every problem in `EXP` is decided by a fixed multi-tape machine within time `c₁ 2 ^ (n ^ K) + c₂`;
the reduction maps an instance `a` to the program simulating this machine on `enc a`, with
counters of polynomial width.
-/

namespace FCProof.Lower

open Turing Turing.MultiTapeTM Problem Spec FCProof Cslib.Complexity

theorem time_lt (p c₁ c₂ : ℕ) : c₁ * 2 ^ p + c₂ < 2 ^ (p + c₁ + c₂ + 1) := by
  have h1 : c₁ < 2 ^ c₁ := Nat.lt_two_pow_self
  have h2 : c₂ < 2 ^ c₂ := Nat.lt_two_pow_self
  have h3 : c₁ * 2 ^ p < 2 ^ (p + c₁ + c₂) := by
    calc c₁ * 2 ^ p < 2 ^ c₁ * 2 ^ p := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      _ = 2 ^ (p + c₁) := by rw [← pow_add, add_comm]
      _ ≤ 2 ^ (p + c₁ + c₂) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : c₂ < 2 ^ (p + c₁ + c₂) :=
    h2.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [pow_succ]
  omega

theorem polyTimeHard : PolyTimeHard @EXP Spec.enc {i | IsYes i} := by
  intro α enc A hA
  obtain ⟨K, c₁, c₂, s, hdec⟩ := mem_EXP_iff.mp hA
  obtain ⟨g, ⟨k, State, hfin, tm, htm⟩, hg⟩ := decidableInTimeAndSpace_iff.mp hdec
  have := Fintype.ofFinite State
  classical
  let pOf : ℕ → ℕ := fun n => n ^ K + c₁ + c₂ + 1
  let mOf : ℕ → ℕ := fun n => pOf n + n + 2
  let G : List Bool → Instance := fun x => inst tm x (mOf x.length) (2 ^ pOf x.length)
  refine ⟨fun a => G (enc a), ?_, fun a => ?_⟩
  · have henc : ComputableInPolyTime (fun a => enc a) enc encBits := .of_eq fun _ => rfl
    have hp : ComputableInPolyTime (fun x : List Bool => pOf x.length) encBits encUnary := by
      simp only [pOf]; fun_prop
    have hm : ComputableInPolyTime (fun x : List Bool => mOf x.length) encBits encUnary := by
      simp only [mOf]; fun_prop
    have hO : ComputableInPolyTime (fun x : List Bool => 2 ^ pOf x.length) encBits encNat :=
      ComputableInPolyTime.binary_two_pow.comp hp
    have hG : ComputableInPolyTime G encBits Spec.enc :=
      inst_poly tm ComputableInPolyTime.id' hm hO
    exact hG.comp henc
  · -- correctness of the reduction
    set x := enc a
    set T := c₁ * 2 ^ (x.length ^ K) + c₂
    obtain ⟨hhalt, hout⟩ := (htm a).runFrom_of_le (le_refl T)
    change _ = [g a] at hout
    have hm0 : 0 < mOf x.length := by simp only [mOf]; omega
    have hTO : T < 2 ^ pOf x.length := time_lt _ _ _
    have hOT : 2 ^ pOf x.length + T < 2 ^ mOf x.length := by
      have : 2 ^ (pOf x.length + 1) ≤ 2 ^ mOf x.length :=
        Nat.pow_le_pow_right (by norm_num) (by simp only [mOf]; omega)
      rw [pow_succ] at this
      omega
    have hx : x.length + 2 ≤ 2 ^ mOf x.length :=
      (Nat.lt_two_pow_self (n := x.length + 2)).le.trans
        (Nat.pow_le_pow_right (by norm_num) (by simp only [mOf]; omega))
    have hacc := accepts_iff (tm := tm) (x := x) (T := T) hm0 hTO hOT hx hhalt
    change a ∈ A ↔ IsYes (inst tm x (mOf x.length) (2 ^ pOf x.length))
    rw [hg a]
    simp only [IsYes, inst]
    rw [hacc]
    unfold cfg
    rw [hout]
    simp only [List.cons.injEq, and_true]
    exact ⟨fun h => ⟨prog_wf hm0, h⟩, fun h => h.2⟩

end FCProof.Lower
