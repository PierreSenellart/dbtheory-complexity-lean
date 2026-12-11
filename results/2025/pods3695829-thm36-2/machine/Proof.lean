import Spec
import Proof.Hard.Main
import Proof.Mem.Main

/-!
# Theorem 3.6(2): `WhyMultiplicity_NR[Dat]` is PSPACE-complete in data complexity

* Membership (`Mem.mem_PSPACE`): for every Datalog query `Q`, a game of polynomially many moves
  with a polynomial-time winning condition decides `WhyMultiplicity_NR[Q]` on well-formed
  instances: the existential player builds a non-recursive proof tree top-down, choosing rules,
  substitutions into the active domain and splits of the remaining multiplicities, and the
  universal player chooses the branch to continue (the alternating counterpart of the paper's
  recursive nondeterministic algorithm `NRWhyMult[Q]`).
* Hardness (`Hard.pspaceHard`): a polynomial-time reduction from true quantified Boolean formulas
  in alternating prenex CNF to `WhyMultiplicity_NR[Hard.query]` for a fixed Datalog query, along
  the lines of the paper's Lemma 5.3: the proof tree encodes a verifying tree of the formula, the
  multiplicities force the whole verifying tree, and non-recursiveness lets each branch check its
  clauses against the assignment on its path.
-/

theorem main : MainStatement :=
  ⟨fun q => Mem.mem_PSPACE q, ⟨Hard.query, Hard.pspaceHard⟩⟩
