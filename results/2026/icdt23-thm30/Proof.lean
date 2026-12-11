import Proof.HardRed
import Proof.Member

/-!
# Theorem 30

* Membership: for every bound `k`, `wellFormed k ⊓ problem k` is in NP
  (`Problem.Kr.problem_mem_NP`): an existential second-order sentence guesses, for every
  `k`-tuple of positive atoms, the unification closure of the unfolding (with an order
  witnessing that it is generated) and a homomorphism from the tgd to the unfolding, and, for
  every positive atom, a certificate that it does not unify with the negated atom.
* Hardness: for `k = 1` the problem is NP-hard (`Problem.Hard.problem_NP_hard`), by a
  first-order reduction from 3-colorability.
-/

theorem main : MainStatement :=
  ⟨Problem.Kr.problem_mem_NP, ⟨1, Problem.Hard.problem_NP_hard⟩⟩
