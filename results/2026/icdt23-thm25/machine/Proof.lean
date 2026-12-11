import Spec
import Proof.PolyTime
import CslibFrontier.Computability.Complexity.Classes.EXP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Theorem 25: uniform one-boundedness of full-deds is EXPTIME-hard

Following the proof of Theorem 25 (Oriol, ICDT 2026), every problem in `EXP` is reduced to
full-tgd fact entailment, and an instance `⟨t, D, a⟩` of the latter to the full-ded
`t₂ = D ∧ LHS(t) → RHS(t) ∨ a` (`Proof.ded`), which is uniformly one-bounded exactly when
`⟨t, D⟩ ⊨ a` (`Proof.isYes_ded_of_entails`, `Proof.not_isYes_ded`).

The paper takes the EXPTIME-hardness of full-tgd fact entailment from Gottlob and Papadimitriou,
and uses its Proposition 31 (whose proof is published separately) to assume that the database
has a fact that is not obtained in one chase step. Here both are replaced by a direct
construction: for a machine `tm` deciding a problem in exponential time, a single full tgd
whose chase over a database built from the input simulates the run of `tm`, column by column,
with times and columns written in binary (`Proof.lhsAtoms`, `Proof.DB`). The fact at column
`half m` and time `1` is never obtained in one step, which is what Proposition 31 provides.

* `Proof.isYes_theDed_iff`: the full-ded is uniformly one-bounded exactly when the machine
  accepts.
* `Proof.pt_instOf`: the full-ded is computed in polynomial time.
-/

open Turing Turing.MultiTapeTM Cslib.Complexity Proof

theorem exp_bound (c₁ c₂ p n : ℕ) : c₁ * 2 ^ p + c₂ + 2 ≤ 2 ^ (p + c₁ + c₂ + n + 4) := by
  have h1 : c₁ < 2 ^ c₁ := Nat.lt_two_pow_self
  have h2 : c₂ + 2 < 2 ^ (c₂ + 2) := Nat.lt_two_pow_self
  have h3 : c₁ * 2 ^ p ≤ 2 ^ (p + c₁ + c₂ + 2) := by
    calc c₁ * 2 ^ p ≤ 2 ^ c₁ * 2 ^ p := Nat.mul_le_mul_right _ h1.le
      _ = 2 ^ (c₁ + p) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (p + c₁ + c₂ + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ (c₂ + 2) ≤ 2 ^ (p + c₁ + c₂ + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : 2 ^ (p + c₁ + c₂ + n + 4) = 2 ^ (n + 1) * (2 * 2 ^ (p + c₁ + c₂ + 2)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have h6 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  rw [h5]
  nlinarith

theorem main : MainStatement := by
  intro α enc A hA
  obtain ⟨kk, hk⟩ := mem_EXP_iff.mp hA
  obtain ⟨c₁, c₂, s, hdec⟩ := hk
  obtain ⟨g, ⟨k, State, hfin, tm, htm⟩, hg⟩ := decidableInTimeAndSpace_iff.mp hdec
  have : Fintype State := Fintype.ofFinite State
  let mOf : List Bool → ℕ := fun x => x.length ^ kk + c₁ + c₂ + x.length + 5
  have hm : ComputableInPolyTime mOf encBits encUnary := by fun_prop
  refine ⟨fun a => instOf tm (enc a) (mOf (enc a)), ?_, fun a => ?_⟩
  · have henc : ComputableInPolyTime (fun a => enc a) enc encBits := .of_eq fun _ => rfl
    exact comp' (F := fun x => instOf tm x (mOf x)) (pt_instOf tm hm) henc
  · -- the run of the decider on `enc a`
    set x := enc a with hx
    set n := x.length with hn
    set T := c₁ * 2 ^ n ^ kk + c₂ with hT
    set m := mOf x with hmx
    have hrun : ∀ J, T ≤ J → (run tm x J).Halted ∧ (run tm x J).output = [g a] := fun J hJ =>
      (htm a).runFrom_of_le hJ
    have hTm : T + 2 ≤ half m := by
      have := exp_bound c₁ c₂ (n ^ kk) n
      simp only [half, hmx, mOf, ← hn]
      rw [show n ^ kk + c₁ + c₂ + n + 5 - 1 = n ^ kk + c₁ + c₂ + n + 4 by omega]
      exact this
    have hnm : n + 3 < half m := by
      simp only [half, hmx, mOf, ← hn]
      calc n + 3 < 2 ^ (n + 3) := Nat.lt_two_pow_self
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos : ∀ τ j, |(run tm x τ).workTapePos j| ≤ T := by
      intro τ j
      rcases le_total τ T with h | h
      · exact (MultiTapeTM.abs_workTapePos_runFrom_le x τ j).trans (by exact_mod_cast h)
      · have : run tm x τ = run tm x T :=
          MultiTapeTM.runFrom_eq_of_halt tm _ h (hrun T le_rfl).1
        rw [this]
        exact MultiTapeTM.abs_workTapePos_runFrom_le x T j
    have hF : Fit tm x m := by
      refine ⟨by simp [hmx, mOf], hnm, fun τ j => ?_⟩
      have := hpos τ j
      have : ((T : ℤ) + 2) ≤ (half m : ℤ) := by exact_mod_cast hTm
      omega
    have h2 := two_pow_eq hF.one_le
    have hacc : AcceptsWithin tm x m ↔ g a = true := by
      constructor
      · rintro ⟨τ, -, hs, ho⟩
        have heq : run tm x τ = run tm x T := by
          rcases le_total τ T with h | h
          · exact (MultiTapeTM.runFrom_eq_of_halt tm _ h hs).symm
          · exact MultiTapeTM.runFrom_eq_of_halt tm _ h (hrun T le_rfl).1
        rw [heq, (hrun T le_rfl).2] at ho
        simpa using ho
      · intro hga
        refine ⟨T, by omega, (hrun T le_rfl).1, ?_⟩
        rw [(hrun T le_rfl).2, hga]
    show a ∈ A ↔ Problem.IsYes (instOf tm x m)
    rw [instOf_eq tm hF, isYes_theDed_iff hF, hacc, hg]
