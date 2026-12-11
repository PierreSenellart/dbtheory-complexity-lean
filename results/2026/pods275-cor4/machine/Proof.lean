import Spec
import Proof.Main

/-!
# Proof of Corollary 4

Marcinkowski, Ostropolski-Nalewaja, *Bag Semantics Query Containment: The CQ vs. UCQ Case and
Other Stories*, Corollary 4: given Boolean CQs `φ_s`, `φ_b`, whether `(φ_s ∨ φ_s) ≤^nt_∀ φ_b`
is undecidable.

Structure of the proof (following the paper, Theorem 3 with `ε = 1`):

* `Proof/Dioph/*`: Hilbert's tenth problem, as needed here. Mathlib proves that exponentiation
  is Diophantine; we add binomial coefficients, factorials and the product `∏ (1 + k·Q!)`
  (`Binom`, `Fns`), Davis' bounded quantifier theorem (`BQT`), and the DPRM theorem for
  partial recursive functions (`Partrec`), giving a fixed polynomial whose solvability
  encodes the halting problem (`DPRM.halting_poly`).
* `Proof/PolyLists.lean`: polynomials as lists of monomials; the instance
  `P_s = 8AB`, `P_b = 2A² + 2B² + 12AB` of Fact 38 (with `c = 2`, `¢ = 3/2`), for which
  `2 (1 + P_s) ≤ 1 + P_b` everywhere iff `A ≠ B` everywhere.
* `Proof/CQ/*`: CQ-ization. `Query` builds `β_s = Good ∧ Planet(♂) ∧ cq(rep(P_s))` and
  `β_b = η₁ ∧ cq(rep(P_b))`; `Hom`, `Count` compute their homomorphism counts as sums over
  trips (Lemmas 24, 25); `Comb` is the combinatorics of Section 10 (Lemmas 39, 40, 44, 45);
  `Reduction` proves both directions of (17) ⇔ (18) (marsification for the easy one).
* `Proof/Computable.lean`: the reduction is primitive recursive for `Spec.primcodable`.
* `Proof/Main.lean`: assembly with `ComputablePred.halting_problem`.
-/

theorem main : MainStatement := MainProof.main'
