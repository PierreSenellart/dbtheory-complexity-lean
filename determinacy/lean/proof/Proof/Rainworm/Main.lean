import Proof.Rainworm.Spec
import Proof.Rainworm.Proof.Comp
import CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Universal

/-!
# Lemma 20: whether the rainworm creeps forever is undecidable

The paper says this "is easy to prove, using textbook techniques". We reduce the halting
problem to it. Fix the universal finite-state `TM0` machine `M₀'` of the library (it halts on
`input n` iff the `n`-th partial recursive code halts on `0`). For each code `c`,
`RW.Sim.delta M₀' (input (encode c))` is a rainworm that first writes the input, one cell per
cycle, and then simulates one step of `M₀'` per cycle (`RW.Sim.isYes_iff`). The map
`c ↦ ∆` is computable (`RW.Sim.primrec_varList`, `RainwormSpec.computable_toFinset`).
-/

open Rainworm Turing Turing.TM0.Universal

attribute [local instance] RainwormSpec.denumerableInstr RainwormSpec.primcodableInstr RainwormSpec.primcodable

noncomputable section

open Classical in
/-- The reduction from the halting problem. -/
def rainwormRed (c : Nat.Partrec.Code) : Instance :=
  RW.Sim.delta M₀' (input (Encodable.encode c))

open Classical in
theorem computable_rainwormRed : Computable rainwormRed := by
  have hl : Primrec fun c : Nat.Partrec.Code =>
      RW.Sim.fixList M₀' ++ RW.Sim.varList (Λ := (S₀ : Set (TM1to0.Λ' M₁)))
        (input (Encodable.encode c)) :=
    Primrec.list_append.comp (Primrec.const _)
      (RW.Sim.primrec_varList.comp (primrec_input.comp Primrec.encode))
  exact RainwormSpec.computable_toFinset.comp hl.to_comp

theorem rainwormRed_iff (c : Nat.Partrec.Code) : IsYes (rainwormRed c) ↔ ¬ (c.eval 0).Dom := by
  classical
  unfold rainwormRed
  rw [RW.Sim.isYes_iff, eval_dom_iff, Denumerable.ofNat_encode]

end

theorem rainworm_main : RainwormMainStatement := by
  intro h
  have hn : ComputablePred (fun c : Nat.Partrec.Code => ¬ (c.eval 0).Dom) :=
    ComputablePred.computable_of_manyOneReducible
      ⟨rainwormRed, computable_rainwormRed, fun c => (rainwormRed_iff c).symm⟩ h
  exact ComputablePred.halting_problem 0 (hn.not.of_eq fun _ => not_not)
