import Spec
import Proof.Member
import Proof.Hard

/-!
# Theorem 3.4(1): `WhyMinimal_PT[Dat]` is `PTIME`-complete in data complexity

* Membership (`Problem.Member.mem_P`): for every class `PT` and Datalog query `Q`, by Lemma 4.3
  (`Problem.inWhyMin_iff`, proved uniformly for ALL, NR and UN, which also gives Proposition 4.1)
  and a polynomial-time Datalog evaluator.
* Hardness (`Problem.Hard.logSpaceHard`): for every class `PT`, a fixed Datalog query in the style
  of Lemma 4.4 whose problem is `P`-hard under logspace reductions.
-/

theorem main : MainStatement :=
  ⟨Problem.Member.mem_P, fun c => ⟨Problem.Hard.hParam c, rfl, Problem.Hard.logSpaceHard c⟩⟩
