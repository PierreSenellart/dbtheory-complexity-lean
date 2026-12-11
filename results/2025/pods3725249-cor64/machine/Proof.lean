import Spec
import Proof.Reduction
import Proof.Count
import CslibFrontier.Computability.Complexity.Classes.Oracle.Function

/-!
# Proof of Corollary 6.4

Every `#P` function reduces by a metric (one-query) reduction to the 0/1 permanent (Valiant's
theorem, in the library), and the 0/1 permanent of an `n`-row table `A` reduces to counting
minimal supports: `msCount w (red A) = n + perm A` (`Proof.msCount_red`), for an acyclic query
built from `A` (Theorem 6.3 of the paper, with a variant of its construction). Composing with
the reversibility hypothesis (`msCount w` is computable in polynomial time with an oracle for the
bits of `count w`; Lemma 5.5) gives `#P`-hardness of `count w`.
-/

open Cslib.Complexity Turing.MultiTapeTM Problem

theorem main : MainStatement := by
  intro w hrev α enc f hf
  have h1 : MetricReducible enc encBoolTable encNat encNat f ZeroOnePermanent :=
    zeroOnePermanent_sharpPMetricComplete.2 enc f hf
  have h2 : MetricReducible encBoolTable Spec.encMS encNat encNat ZeroOnePermanent
      (msCount w) :=
    ⟨Proof.red, fun p => p.2 - p.1.length, Proof.red_polyTime, Proof.post_polyTime, fun A => by
      rw [Proof.msCount_red]; simp⟩
  obtain ⟨r, post, hr, hpost, heq⟩ := h1.trans h2
  have hm : ComputableInPolyTimeWithOracle (bitGraph Spec.enc (count w))
      (fun a => msCount w (r a)) enc encNat :=
    hrev.comp (hr.computableInPolyTimeWithOracle _)
  rw [show f = fun a => post (a, msCount w (r a)) from funext heq]
  exact ComputableInPolyTimeWithOracle.comp_with (hpost.computableInPolyTimeWithOracle _) hm
