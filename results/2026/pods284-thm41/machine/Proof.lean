import Spec
import Proof.Reduction

open Cslib.Complexity Turing.MultiTapeTM

theorem main : MainStatement := by
  intro c
  obtain ⟨W⟩ := Proof.exists_witness c.1.query c.1.notAllHierarchical
  refine ⟨Proof.paramOf c W, Proof.caseOf_paramOf c W, ?_⟩
  intro α enc A' hA'
  obtain ⟨r, post₀, hr, hpost₀, hfg⟩ :=
    bipartitePerfectMatchingCount_sharpPMetricComplete.2 enc A' hA'
  have hP := Proof.permanent_oracle c W
  have h2 := (hP.preprocess hr).map_with (g := fun a z => post₀ (a, z)) hpost₀
  have heq : A' = fun a => post₀ (a, ZeroOnePermanent (r a)) := by
    funext a
    rw [hfg, bipartitePerfectMatchingCount_eq_zeroOnePermanent]
  rw [heq]
  exact h2
