import Spec
import Proof.Final

/-!
# Theorem 6.1: `CQEval[Σ, V, Q]` is NP-hard for the five volume assignments

For each case, the fixed part is `Proof.param V` (schema `{T/5, U/1}`, query
`Q(x₀,…,x₄) ← T(x₀,…,x₄), U(x₀),…,U(x₄)`), and NP-hardness comes from a relativized ordered
first-order reduction from 3-dimensional matching (`Proof.mkRed`); see `Proof/Combin.lean` for
the combinatorial core and `Proof/Interp.lean` for the interpretation.
-/

open DescriptiveComplexity

theorem main : MainStatement := by
  intro c
  cases c
  · exact ⟨Proof.param .elem, rfl, Proof.hard_elem⟩
  · exact ⟨Proof.param .pos, rfl, Proof.hard_pos⟩
  · exact ⟨Proof.param (.elemW Proof.wE), rfl, Proof.hard_elemW⟩
  · exact ⟨Proof.param (.posW Proof.wP), rfl, Proof.hard_posW⟩
  · exact ⟨Proof.param .provenance, rfl, Proof.hard_prov⟩
