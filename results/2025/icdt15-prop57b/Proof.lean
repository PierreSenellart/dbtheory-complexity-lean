import Spec
import Proof.Mem
import Proof.Hard

/-!
# Proposition 5.7 (second sentence): NP-completeness under the core promise

* Membership (`Proof.Mem.P_mem`, `Proof.Mem.agree`): the problem `Proof.Mem.P`, defined
  on finite structures by an existential second-order sentence that guesses the
  renaming `ρ` (as a partial injection on variables), representatives of the atoms of
  `I_{q₁} ⊕ ρ(I_{q₂})`, and an injection of them into the bound, is in NP and agrees
  with `Spec.problem` under the promise. This is the paper's upper bound: when both
  queries are cores, guessing the cores is unnecessary and one guesses `ρ` and checks
  `|I_{q₁} ⊕ ρ(I_{q₂})| ≤ n`.
* Hardness (`Proof.Hard.hard`): Clique reduces, by an ordered first-order reduction, to
  every problem agreeing with `Spec.problem` under the promise. This is the paper's
  reduction from subgraph isomorphism (overlay with a clique so that both queries are
  cores, bound `n = |e_{q₂}| - |e_{q₁}|`), specialized to cliques, with non-edges
  written explicitly so that `n` is the size of a first-order definable set.
-/

open DescriptiveComplexity

theorem main : MainStatement :=
  ⟨⟨Proof.Mem.P, Proof.Mem.P_mem, Proof.Mem.agree⟩, fun P hP => Proof.Hard.hard P hP⟩
