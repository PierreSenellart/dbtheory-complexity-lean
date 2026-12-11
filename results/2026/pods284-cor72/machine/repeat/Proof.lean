import Spec
import Proof.Program

/-!
# Proof of Corollary 7.2 (hardness)

`Problem.mainStatement` (in `Proof/Program.lean`) proves `MainStatement`. Outline:

* `Proof/Shift.lean`: Theorem 7.1 with `γ ≡ 1` — the Shapley value on the shifted database minus
  the Shapley value on the database is the Shapley value of the Boolean query.
* `Proof/Pattern.lean`, `Proof/Construction.lean`: the embedding of `R(x), S(x,y), T(y)` into a
  non-all-hierarchical self-join-free CQ.
* `Proof/CNFInst.lean`, `Proof/Signed.lean`, `Proof/Interp.lean`, `Proof/Cover.lean`,
  `Proof/Assemble.lean`: `#SAT(φ)` as an explicit combination of Shapley values of polynomially
  many databases built from `φ` (Lagrange extrapolation in the number of blocking facts).
* `Proof/Bound.lean`, `Proof/BoundInst.lean`: the queried values have polynomially many bits.
* `Proof/Raw.lean`, `Proof/PolyBuild.lean`, `Proof/RatSum.lean`, `Proof/PolyPost.lean`,
  `Proof/Program.lean`: the oracle program and its polynomial-time certificates, composed with the
  parsimonious Cook–Levin theorem.
-/

theorem main : MainStatement := Problem.mainStatement
