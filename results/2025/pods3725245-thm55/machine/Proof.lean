import Spec
import Proof.Words
import Proof.Layered
import Proof.Gadget
import Proof.Encode
import Proof.Reduction
import Proof.Sort
import Proof.PolyTime

/-!
# Theorem 5.5: `RES_set(L)` is NP-hard for every four-legged language `L`

The proof reduces the library's `VertexCover` (NP-hard) to `RES_set(L)`:

* `Proof.exists_stableLegs` (Lemma 5.5): a four-legged language has stable legs `α, β, γ, δ`
  with body `x`.
* `Proof.Layered.classify`: in a database made of in-legs (labeled `α` or `γ`), x-edges and
  out-legs (labeled `β` or `δ`), every `L`-walk contains the last fact of an in-leg, an x-edge and
  the first fact of an out-leg forming a route not of type `(α, δ)`.
* `Proof.gad_resilience_iff`: the gadget database of a graph `G` with `m` edges has resilience at
  most `k + 4m` iff `G` has a vertex cover of size at most `k` (the gadget of each edge behaves as
  an odd path in the hypergraph of matches, as in Proposition 4.11 of the paper).
* `Proof.red_correct`, `Proof.polyTime_red`: the reduction is correct and polynomial-time.
-/

open Cslib.Complexity

theorem main : MainStatement := by
  intro P
  obtain ⟨x, α, β, γ, δ, hS⟩ := Proof.exists_stableLegs P.fourLegged
  exact VertexCover_npHard.trans
    ⟨Proof.red x α β γ δ, Proof.polyTime_red x α β γ δ,
      fun I => Proof.red_correct P.fourLegged.1 hS I⟩
