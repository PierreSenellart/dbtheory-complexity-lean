import Proof.SimComplete
import Proof.SimWF
import Proof.SimPoly
import Proof.Abstract
import CslibFrontier.Computability.Complexity.Classes.EXP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Hardness: every problem in `EXP` reduces to `MA^L_dec`

A problem decided by `tm` within `c₁ 2 ^ (n ^ d) + c₂` steps reduces to `MA^L_dec` by the map
sending `a` to the simulation instance of `tm` on `enc a` with `m = n ^ d + c₁ + c₂ + 1` bits.
-/

namespace ProofSim

open Problem Turing Turing.MultiTapeTM Spec Cslib.Complexity

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]

theorem accept_iff (tm : MultiTapeTM k Bool State) (m : ℕ) (x : List Bool) (J : Set Fact) :
    Derives (simProg tm m x) J (symF m (FSym.acc (k := k) (State := State))) [] ↔
      ∃ t < 2 ^ m, (run tm x t).state = none ∧ OutView.ofList (run tm x t).output = .one true := by
  constructor
  · intro h
    exact (derives_intd h (.inl .acc) rfl).2
  · rintro ⟨t, ht, hst, ho⟩
    exact derives_acc ht hst ho

theorem isYes_simInst (q : Param) (tm : MultiTapeTM k Bool State) (m : ℕ) (x : List Bool) :
    IsYes q (simInst tm m x) ↔
      ∃ t < 2 ^ m, (run tm x t).state = none ∧ OutView.ofList (run tm x t).output = .one true := by
  unfold IsYes
  have hrep := ProofDL.repair_iff q.schema (simProg tm m x) ([] : List Fact).toFinset (by simp) []
  simp only [simInst] at hrep ⊢
  rw [hrep]
  constructor
  · rintro ⟨-, -, -, J, -, hJ⟩
    exact (accept_iff tm m x _).mp hJ
  · intro h
    refine ⟨wf_simProg q.lang q.schema, by simp, by simp [simProg, symF, arityF], ∅, by simp, ?_⟩
    exact (accept_iff tm m x _).mpr h

theorem time_bound (c₁ c₂ e : ℕ) : c₁ * 2 ^ e + c₂ < 2 ^ (e + c₁ + c₂ + 1) := by
  have h₁ : c₁ < 2 ^ c₁ := Nat.lt_two_pow_self
  have h₂ : c₂ < 2 ^ c₂ := Nat.lt_two_pow_self
  rw [pow_succ, pow_add, pow_add]
  set X := 2 ^ e
  set Y := 2 ^ c₁
  set Z := 2 ^ c₂
  have hX : 1 ≤ X := Nat.one_le_two_pow
  have hY : 1 ≤ Y := Nat.one_le_two_pow
  have hZ : 1 ≤ Z := Nat.one_le_two_pow
  have a1 : c₁ * X ≤ Y * X := Nat.mul_le_mul_right _ h₁.le
  have a2 : Y * X ≤ X * Y * Z := by
    rw [mul_comm Y X]; exact Nat.le_mul_of_pos_right _ (by omega)
  have a3 : Z ≤ X * Y * Z := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  omega

end ProofSim

namespace ProofDL

open Problem Turing Turing.MultiTapeTM Spec Cslib.Complexity ProofSim

theorem hard (q : Param) : PolyTimeHard @EXP Spec.enc {i | IsYes q i} := by
  intro α enc' A hA
  obtain ⟨d, c₁, c₂, s, hdec⟩ := mem_EXP_iff.mp hA
  obtain ⟨g, ⟨K, State, hfin, tm, htm⟩, hg⟩ := decidableInTimeAndSpace_iff.mp hdec
  have := Fintype.ofFinite State
  classical
  let M : ℕ → ℕ := fun n => n ^ d + c₁ + c₂ + 1
  refine ⟨fun a => simInst tm (M (enc' a).length) (enc' a), ?_, fun a => ?_⟩
  · have hM : ComputableInPolyTime M encUnary encUnary := by
      show ComputableInPolyTime (fun n => n ^ d + c₁ + c₂ + 1) encUnary encUnary
      polytime
    have hlen : ComputableInPolyTime (fun a => M (enc' a).length) enc' encUnary :=
      hM.comp (ComputableInPolyTime.encoding_length enc')
    have hw : ComputableInPolyTime (fun a => enc' a) enc' encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    exact (cert_simInst tm).comp (g := fun a => (M (enc' a).length, enc' a)) (by fun_prop)
  · show a ∈ A ↔ IsYes q (simInst tm (M (enc' a).length) (enc' a))
    rw [isYes_simInst, hg a]
    set n := (enc' a).length
    have hT : c₁ * 2 ^ n ^ d + c₂ ≤ 2 ^ M n - 1 := by
      have := time_bound c₁ c₂ (n ^ d)
      simp only [M]; omega
    obtain ⟨hhalt, hout⟩ := (htm a).runFrom_of_le hT
    have hpos : 0 < 2 ^ M n := by positivity
    constructor
    · intro hga
      refine ⟨2 ^ M n - 1, by omega, hhalt, ?_⟩
      simp only [run]
      rw [hout, hga]; rfl
    · rintro ⟨t, ht, hst, ho⟩
      have heq := MultiTapeTM.runFrom_eq_of_halt tm (tm.initCfg (enc' a))
        (show t ≤ 2 ^ M n - 1 by omega) hst
      rw [OutView.ofList_eq_one_iff] at ho
      simp only [run] at ho
      rw [heq, ho] at hout
      simp only [encBool_apply, List.cons.injEq, and_true] at hout
      exact hout.symm

end ProofDL
