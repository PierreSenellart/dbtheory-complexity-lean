import Proof.TMBase

/-!
# The machine Root

Root erases its input and outputs the empty ID, which represents the whole set `⟦I⟧`
(the root of the ultrametric tree). It takes `|I| + 1` steps.
-/

namespace Proof

open Turing Problem

/-- The program of Root: pop the input until it is empty. -/
def rootProg : Unit → TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) := fun _ =>
  TM2.Stmt.pop () (fun _ x => x)
    (TM2.Stmt.branch (fun s => s.isSome) (TM2.Stmt.goto fun _ => ()) TM2.Stmt.halt)

/-- The machine Root. -/
def rootTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := rootProg

/-- Root, with its alphabets. -/
def Root : TM2ComputableAux Bool Bool where
  tm := rootTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool

theorem root_runs (I : List Bool) (v : Option Bool) :
    Runs rootProg ⟨some (), v, fun _ => I⟩ ⟨none, none, fun _ => []⟩ (I.length + 1) := by
  induction I generalizing v with
  | nil =>
    apply Runs.single
    simp [rootProg, TM2.step, TM2.stepAux]
  | cons b I ih =>
    refine Runs.of_eq (Runs.step ?_ (ih (some b))) (by simp)
    simp [rootProg, TM2.step, TM2.stepAux]
    rfl

theorem root_outputs (I : List Bool) :
    Nonempty (TM2OutputsInTime Root.tm (I.map Root.inputAlphabet.symm) (some [])
      (I.length + 1)) := by
  have h := root_runs I none
  refine ⟨⟨⟨I.length + 1, ?_⟩, le_rfl⟩⟩
  have hi : initList Root.tm (I.map Root.inputAlphabet.symm) =
      (⟨some (), none, fun _ => I⟩ : TM2.Cfg (fun _ : Unit => Bool) Unit (Option Bool)) :=
    initList_eq _ _ _ rfl rfl (by simp [Root]; exact (List.map_id I).symm) (fun k hk => absurd rfl hk)
  have hh : haltList Root.tm [] =
      (⟨none, none, fun _ => []⟩ : TM2.Cfg (fun _ : Unit => Bool) Unit (Option Bool)) :=
    haltList_eq _ _ _ rfl rfl rfl (fun k hk => absurd rfl hk)
  simp only [Option.map_some]
  rw [hi, hh]
  exact h

end Proof
