import Spec
import Proof.Final

/-!
# Proof of Theorem 6.3 (decision variant of `DiversityImplicit[δ_sum-min]`)

Following the paper's proof (full version, Appendix D.2), by a reduction from SAT:

* `Proof/Param.lean`: the fixed part. `⟦I⟧ = {(α,0) | α} ∪ {(α,1) | α ⊨ φ}`, with the
  prefix ultrametric `u((α,b),(α',b')) = 4^{-ℓ}`, where `ℓ` is the length of the longest common
  prefix (the paper uses `3^{-ℓ}`; base 4 keeps the distance machine's binary output trivial).
  Ball IDs are encoded "residual formula" states; `Proof/Children.lean`, `Proof/Member.lean`
  and `Proof/Dist.lean` give the Turing machines (Children is a transducer that sets the next
  variable), with their polynomial bounds.
* `Proof/RedPoly.lean`: the reduction `φ ↦ (I(φ), k = n + 2, th = (4^{n+1}+2)/(3·4^n))` and
  its polynomial-time certificate.
* `Proof/Diversity.lean`, `Proof/Final.lean`: the paper's diversity argument. A model `α`
  gives the `(n+2)`-set `{(α,0),(α,1)} ∪ {(α with bit i flipped, 0)}`, whose diversity is
  exactly `th`. Without a model, every `(n+2)`-subset has diversity `< th`.
-/

theorem main : MainStatement :=
  ⟨ProofParam.param, Cslib.Complexity.CookLevin.SAT_npHard.trans
    ⟨ProofRed.red, ProofRed.polyTime_red, ProofFinal.red_correct⟩⟩
