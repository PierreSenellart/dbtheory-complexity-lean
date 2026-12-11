import Spec
import Proof.Membership
import Proof.Hardness

/-!
# Theorem 5.15(1): edit-dist-bounded-fitting-existence is `Σᵖ₂`-complete

* Membership (`Memb.mem_SigmaP2`), following the paper's upper bound: guess a core `q₀` of `q`
  and a core `q'` together with homomorphisms witnessing the existential parts, check in
  polynomial time that `q'` is a well-formed CQ over the symbols of the input, that the guessed
  maps are homomorphisms `q → q₀` and `q' → e` for `e ∈ E⁺`, and that `|q₀ ⊕ q'| ≤ d`; the
  remaining conditions (`q₀` and `q'` are cores, `q' ↛ e` for `e ∈ E⁻`) are in coNP. Guessed
  queries can be renamed to use polynomially small variables (`Memb.complete`).
* Hardness (`Hard.sigmaPHard`), by a reduction from `Σ₂SAT`: the query is a rigid gadget of the
  matrix with both choice atoms `T(x)`, `F(x)` for each existential variable, and the distance
  bound is the number of existential variables, so that a repair within the bound deletes
  exactly one choice atom per existential variable.
-/

theorem main : MainStatement := ⟨Memb.mem_SigmaP2, Hard.sigmaPHard⟩
