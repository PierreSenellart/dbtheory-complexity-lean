import Proof.Defs
import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.Complexity

namespace Thm16

abbrev encI : List (List Bool) × ℕ × ℕ ↪ List Bool := encPair encBoolTable (encPair encUnary encUnary)

theorem pt_edge : ComputableInPolyTime (fun x : List (List Bool) × ℕ × ℕ => edge x.1 x.2.1 x.2.2)
    encI encBool := by
  unfold edge
  fun_prop

theorem pt_edgeV : ComputableInPolyTime (fun x : List (List Bool) × ℕ × ℕ => edgeV x.1 x.2.1 x.2.2)
    encI encBool := by
  unfold edgeV
  have h1 : ComputableInPolyTime (fun x : List (List Bool) × ℕ × ℕ => edge x.1 x.2.2 (x.2.1 - x.1.length)) encI encBool := by
    unfold edge; fun_prop
  have := pt_edge
  fun_prop

theorem pt_inC : ComputableInPolyTime (fun x : List (List Bool) × ℕ × ℕ => inC x.1 x.2.1 x.2.2)
    encI encBool := by
  unfold inC
  have hV := pt_edgeV
  have hE := pt_edge
  fun_prop

end Thm16

namespace Thm16

theorem pt_kk : ComputableInPolyTime kk encUnary encUnary := by unfold kk; fun_prop
theorem pt_nb : ComputableInPolyTime nb encUnary encUnary := by unfold nb; fun_prop
theorem pt_mm : ComputableInPolyTime mm encUnary encUnary := by
  unfold mm; have := pt_kk; have := pt_nb; fun_prop
theorem pt_pp : ComputableInPolyTime pp encUnary encUnary := by
  unfold pp; have := pt_mm; fun_prop

theorem pt_entry : ComputableInPolyTime (fun x : List (List Bool) × ℕ × ℕ => entry x.1 x.2.1 x.2.2)
    encI encBool := by
  unfold entry
  have h := pt_inC
  have hk := pt_kk
  have hm := pt_mm
  have hp := pt_pp
  have hn : ComputableInPolyTime (fun x : List (List Bool) × ℕ × ℕ => x.1.length) encI encUnary := by
    fun_prop
  have h1 : ComputableInPolyTime (fun x : List (List Bool) × ℕ × ℕ =>
      (x.2.1 % 2 == 0 && (decide (x.2.2 < mm x.1.length) && inC x.1 (x.2.1 / 2) (x.2.2 / kk x.1.length)))) encI encBool := by
    have := h.comp (show ComputableInPolyTime (fun x : List (List Bool) × ℕ × ℕ => (x.1, x.2.1 / 2, x.2.2 / kk x.1.length)) encI encI by fun_prop)
    simp only [Function.comp_def] at this
    fun_prop
  have h2 : ComputableInPolyTime (fun x : List (List Bool) × ℕ × ℕ =>
      ((x.2.1 - 4 * x.1.length - 1) % 2 == 0 &&
      x.2.2 == mm x.1.length + pp x.1.length - 1 - (x.2.1 - 4 * x.1.length - 1) / 2)) encI encBool := by
    fun_prop
  fun_prop

theorem pt_query : ComputableInPolyTime query encBoolTable encBoolTable := by
  unfold query
  have h := pt_entry
  have hp := pt_pp
  have hm := pt_mm
  refine mapWithInput (range.comp (by unfold NN MM; fun_prop)) ?_
  refine mapWithInput (range.comp (by unfold WW; fun_prop)) ?_
  fun_prop

theorem pt_post (q : Problem.Param) : ComputableInPolyTime (post q) (encPair encBoolTable encNat) encNat := by
  have hp := pt_pp
  have hm := pt_mm
  have hk := pt_kk
  have hn : ComputableInPolyTime (fun x : List (List Bool) × ℕ => x.1.length) (encPair encBoolTable encNat) encUnary := by
    fun_prop
  have hK1 : ComputableInPolyTime (fun x : List (List Bool) × ℕ => K1 q x.1.length) (encPair encBoolTable encNat) encNat := by
    unfold K1 MM; cases q <;> simp only [isMax] <;> fun_prop
  have hK2 : ComputableInPolyTime (fun x : List (List Bool) × ℕ => K2 q x.1.length) (encPair encBoolTable encNat) encNat := by
    unfold K2 MM; cases q <;> simp only [isMax] <;> fun_prop
  have hz : ComputableInPolyTime (fun x : List (List Bool) × ℕ => 2 ^ kk x.1.length - 1) (encPair encBoolTable encNat) encNat := by
    fun_prop
  have hP : ComputableInPolyTime (fun x : List (List Bool) × ℕ => 2 ^ pp x.1.length - 1) (encPair encBoolTable encNat) encNat :=
    binary_sub' (binary_two_pow.comp (hp.comp hn)) (const 1)
  have h2m : ComputableInPolyTime (fun x : List (List Bool) × ℕ => 2 ^ mm x.1.length) (encPair encBoolTable encNat) encNat :=
    binary_two_pow.comp (hm.comp hn)
  have hQ : ComputableInPolyTime (fun x : List (List Bool) × ℕ => x.2 / (2 ^ pp x.1.length - 1)) (encPair encBoolTable encNat) encNat :=
    binary_div' (by fun_prop) hP
  have hS : ComputableInPolyTime (fun x : List (List Bool) × ℕ => (K1 q x.1.length * 2 ^ mm x.1.length - x.2 / (2 ^ pp x.1.length - 1)) /
      (K1 q x.1.length - K2 q x.1.length)) (encPair encBoolTable encNat) encNat :=
    binary_div' (binary_sub' (binary_mul' hK1 h2m) hQ) (binary_sub' hK1 hK2)
  have hzn : ComputableInPolyTime (fun x : List (List Bool) × ℕ => (2 ^ kk x.1.length - 1) ^ x.1.length) (encPair encBoolTable encNat) encNat :=
    binary_pow' hz hn
  exact binary_mod' (binary_div' hS hzn) hz

end Thm16
