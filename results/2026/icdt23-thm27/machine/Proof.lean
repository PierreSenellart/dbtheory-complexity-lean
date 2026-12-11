import Spec
import Proof.Reduction
import Proof.Yes
import Proof.No

/-!
# Theorem 27: deciding `CQ¹¬_HT` membership is NP-hard

The paper derives the theorem from the NP-hardness of uniform one-boundedness of linear full tgds
(Kanellakis) together with Corollary 24 (a query of `CQ¹¬` is in `CQ¹¬_HT` iff its tgd-version
is uniformly one-bounded). We follow the same idea with a direct reduction from 3-colorability:
the tgd-version `P(x) ∧ Γ → P(y)` of the query `Proof.red G` is one-bounded exactly when `G` is
3-colorable, and we prove directly from Definition 4 that `Proof.red G ∈ CQ¹¬_HT` iff `G` is
3-colorable:

* `Proof.isYes_of_mem`: from a 3-coloring, every query `q₁` with neither a homomorphism
  `red G ⇝ q₁` nor a contradiction has a counterexample database, namely the freeze of `q₁`
  closed under one chase step of the tgd-version (the coloring shows that a second chase step adds
  nothing);
* `Proof.mem_of_isYes`: the one-step unfolding of the tgd-version, read as a query `q₁` with the
  head `P(y)` negated, is contained in `red G`, has no contradiction, and a homomorphism
  `red G ⇝ q₁` yields a 3-coloring of `G`.
-/

open Cslib.Complexity

theorem main : MainStatement :=
  ThreeColoring_npHard.trans
    ⟨Proof.red, Proof.red_polyTime, fun _ => ⟨Proof.isYes_of_mem, Proof.mem_of_isYes⟩⟩
