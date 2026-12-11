import Proof.ChecksLin

/-!
# Soundness of the walk: an accepting walk witnesses a yes-instance
-/

namespace FCD

open Spec Problem

variable {l : List Token}

/-- A step of the walk between bounded states. -/
def StepB (l : List Token) (σ σ' : St) : Prop := Bounded l σ' ∧ Step l σ σ'

theorem inv_reach (hg : GrammarOK l) (hn : 0 < l.length) {σ σ' : St} (hi : Inv l σ)
    (h : Relation.ReflTransGen (StepB l) σ σ') : Inv l σ' := by
  induction h with
  | refl => exact hi
  | tail _ hs ih => exact inv_step hg hn ih hs.1 hs.2

/-- **Soundness.** -/
theorem walk_sound (hg : GrammarOK l) (hn : 0 < l.length) {σ0 σ : St} (hb : Bounded l σ0)
    (hs : Src l σ0) (hr : Relation.ReflTransGen (StepB l) σ0 σ) (ht : Tgt l σ) :
    IsYes (viewInst l) := by
  have hi := inv_src hg hn hb hs
  obtain ⟨hD, -, hT, hL, hW, -⟩ := hs
  refine ⟨(wfb_iff hg hn hD).mp hW, linear_of hg hn hD hT hL, ?_⟩
  exact inv_tgt hg hn (inv_reach hg hn hi hr) ht

end FCD
