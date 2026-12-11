import Proof.MemFinal
import Proof.HardRed

/-!
# Theorem 3.4 (1): `WhyMinimal_PT[Dat]` is PTIME-complete in data complexity

* Membership (`WhyMin.Mem.mem_PTIME`): for every class `PT` and Datalog query `Q`, an FO(LFP)
  definition, read back into PTIME by Immerman–Vardi. It rests on the characterization
  `WhyMin.isYes_iff` (Proposition 4.1 and Lemma 4.3 of the paper).
* Hardness (`WhyMin.Hard.hard`): for every class `PT`, an ordered first-order reduction from
  CVP to `WhyMinimal_PT[Q⋆]` for a fixed Datalog query `Q⋆` (Lemmas 4.4 and 4.5).
-/

theorem main : MainStatement :=
  ⟨fun q => WhyMin.Mem.mem_PTIME q, fun c => ⟨WhyMin.Hard.qStar c, rfl, WhyMin.Hard.hard c⟩⟩
