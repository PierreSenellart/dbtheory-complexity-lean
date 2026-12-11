import Spec
import Proof.MultiQuery
import Proof.Post
import CslibFrontier.Computability.Complexity.CookLevin.Counting

/-!
# Lemma 21: Shapley values in the positive CNF game are FP^#P-hard

Following the proof in the paper, we reduce a counting problem for CNF formulas to Shapley
values of padded positive CNF formulas, and recover the count by interpolation:

* Every function in `#P` reduces parsimoniously to `#SAT` (the parsimonious Cook–Levin theorem
  of the library, `CookLevin.SharpSAT_sharpPHard`).
* From a CNF formula `ψ` with `n` distinct variables we build the positive CNF instances
  `inst ψ j`, `0 ≤ j ≤ n` (`Proof/Construction.lean`): two positive variables per variable of `ψ`
  with the clause `X_{2i+1} ∨ X_{2i+2}`, the clauses of `ψ` with each literal replaced by the
  corresponding positive variable, and the player `X_{2n+1}` in a clause together with `j` new
  variables, as in the formulas `ϕ̂_j` of the paper.
* `m! · Shapley` of the player in `inst ψ j` is `Σ_S |S|! (2n + j - |S|)!` over the models `S` of
  the clauses without the player (`count_inst`, the paper's equation (12) and the formula that
  follows it). Its `n`-th finite difference in `j`, after division by `j!`, isolates the models
  with exactly `n` elements, which are the satisfying assignments of `ψ` (`alternating_sum`,
  `card_layer`). This replaces the inversion of the paper's full-rank linear system by an
  explicit formula for the one quantity that is needed.
* The oracle program asks for all the bits of the `n + 1` values (`multiQuery`) and applies the
  polynomial-time recovery map `post` (`post_answers`).
-/

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM Lemma21

theorem main : MainStatement := by
  intro α enc f hf
  obtain ⟨red, hred, hfr⟩ := CookLevin.SharpSAT_sharpPHard enc f hf
  have hK : ComputableInPolyTime (fun ψ : CNF ℕ => (dv ψ).length + 1) encCNF encUnary :=
    ComputableInPolyTime.unary_add' polytime_n (ComputableInPolyTime.const 1)
  have hB : ComputableInPolyTime (fun ψ : CNF ℕ =>
      2 * (dv ψ).length + (3 * (dv ψ).length) * (3 * (dv ψ).length) + 1) encCNF encUnary := by
    have h2 := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (encIn := encCNF) 2)
      polytime_n
    have h3 := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (encIn := encCNF) 3)
      polytime_n
    exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' h2
      (ComputableInPolyTime.unary_mul' h3 h3)) (ComputableInPolyTime.const 1)
  have hq := multiQuery (encA := encCNF) (encB := Spec.enc) (g := Problem.count)
    (fun p : CNF ℕ × ℕ => inst p.1 p.2) _ _ polytime_inst hK hB
    (fun ψ _ hj => count_lt ψ hj)
  have hs := hq.map_with (g := fun ψ cs => post (ψ, cs)) polytime_post
  have hs' : ComputableInPolyTimeWithOracle (bitGraph Spec.enc Problem.count) SharpSAT encCNF
      encNat := by
    have e : (fun ψ : CNF ℕ => post (ψ, (List.range ((dv ψ).length + 1)).map
        fun j => Problem.count (inst ψ j))) = SharpSAT := funext post_answers
    rw [← e]
    exact hs
  have h := hs'.preprocess hred
  have e2 : (fun a => SharpSAT (red a)) = f := funext fun a => (hfr a).symm
  rw [e2] at h
  exact h
