import Proof.Lift
import Proof.Gadget

/-!
# The reduction, on databases

For a self-join-free query with two atoms attacking each other, the database obtained by
lifting the gadget of a deterministic-reachability instance has a repair falsifying `q`
exactly when a marked target is reachable from a marked source along forced arcs.
-/

namespace Problem

theorem core {A : Type} [Finite A] (E : A → A → Prop) (src tgt : A → Prop) {q : Query}
    (hsjf : q.SelfJoinFree) (tc : TwoCycle q) (V : Vals (Gadget.Node A)) (𝔇 : NDatabase)
    (h𝔇 : ∀ r t, 𝔇 r t ≠ 0 ↔ ∃ j e, tc.Allowed (Gadget.R0 E src tgt) (Gadget.S0 E tgt) j e ∧
      (q.atom j).rel = r ∧ tc.tup V j e = t) :
    (∃ D', 𝔇.IsRepair q D' ∧ ¬ Sat q D') ↔ Gadget.Reach E src tgt := by
  constructor
  · rintro ⟨D', hr, hns⟩
    by_contra hR
    exact hns (TwoCycle.lift_mutual hsjf h𝔇
      (fun pickA pickB hA hB hA' hB' => Gadget.mutual_of_not_reach pickA pickB hA hB hA' hB' hR)
      D' hr)
  · intro hR
    obtain ⟨chA, chB, hA, hB, hno⟩ := Gadget.choice_of_reach hR
    exact TwoCycle.lift_choice hsjf h𝔇 chA chB hA hB hno

end Problem
