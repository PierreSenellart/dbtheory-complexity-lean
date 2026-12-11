import Proof.CQ3.Spec
import Proof.Rainworm.Main
import Proof.L2.B
import Proof.Comp

/-!
# Theorem 5: CQfDP.3 is undecidable

Reduction from the halting problem: a code `c` is mapped to the CQfDP.3 instance of the green
graph rules `TList ∆` of the rainworm `∆ = rainwormRed c`.
-/

open Rainworm Turing Turing.TM0.Universal L2 Green

attribute [local instance] RainwormSpec.denumerableInstr RainwormSpec.primcodableInstr
  RainwormSpec.primcodable

noncomputable section

/-- The reduction. -/
def cqRed (c : Nat.Partrec.Code) : CQ3.Instance :=
  instOf (TList (RainwormSpec.instrList (rainwormRed c)))

theorem cqRed_iff (c : Nat.Partrec.Code) : CQ3.IsYes (cqRed c) ↔ ¬ (c.eval 0).Dom := by
  classical
  have hd : (c.eval 0).Dom ↔ TM0.Halts M₀' (input (Encodable.encode c)) := by
    rw [← TM0.eval_dom_iff, eval_dom_iff, Denumerable.ofNat_encode]
  have hmem : ∀ i, i ∈ RainwormSpec.instrList (rainwormRed c) ↔ i ∈ rainwormRed c := by
    intro i; rw [← List.mem_toFinset, (RainwormSpec.instrList_spec _).2]
  have hpf : IsPartialFunction (rainwormRed c) := RW.Sim.pf _ _
  constructor
  · intro hY hdom
    have hh := hd.1 hdom
    have hnc : ¬ CreepsForever (rainwormRed c) :=
      fun h => ((RW.Sim.creeps_iff_not_halts _ _).1 h) hh
    rw [RW.creeps_iff hpf] at hnc
    simp only [not_forall, not_exists] at hnc
    obtain ⟨w, hw, hst⟩ := hnc
    exact not_isYes_of_halt ⟨hpf, hw, hst⟩ hmem hY
  · intro hn
    have hh : ¬ TM0.Halts M₀' (input (Encodable.encode c)) := fun h => hn (hd.2 h)
    apply isYes_instOf
    apply finLeads2_of (Δ := rainwormRed c)
    · intro i hi
      simp only [TList, List.mem_cons, List.mem_append, List.mem_map]
      exact Or.inr (Or.inl ⟨i, (hmem i).2 hi, rfl⟩)
    · simp [TList]
    · intro r hr
      simp only [TList, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inr hr)
    · exact long_trails _ _ hh

end

attribute [local instance] CQ3Spec.primcodable

theorem computable_cqRed : Computable cqRed := by
  have h1 : Computable fun c => RainwormSpec.instrList (rainwormRed c) :=
    RainwormSpec.primrec_instrList.to_comp.comp computable_rainwormRed
  exact (Comp.primrec_instOf_TList.to_comp.comp h1).of_eq fun c => rfl

theorem cq3_main : CQ3MainStatement := by
  intro h
  have hn : ComputablePred (fun c : Nat.Partrec.Code => ¬ (c.eval 0).Dom) :=
    ComputablePred.computable_of_manyOneReducible
      ⟨cqRed, computable_cqRed, fun c => (cqRed_iff c).symm⟩ h
  exact ComputablePred.halting_problem 0 (hn.not.of_eq fun _ => not_not)
