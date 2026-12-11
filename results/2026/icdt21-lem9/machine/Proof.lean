import Spec
import Proof.Member
import Proof.Hardness

/-!
# Proof of Lemma 9: satisfiability of CCQ= is coNP-complete

Following the paper, we show that *unsatisfiability* is NP-complete and take complements.

* **Membership** (`Proof.compl_mem_NP`). A well-formed query is satisfiable iff it is satisfied
  by its canonical database: the image of `rel(Φ₁)` under the most general assignment `h0`
  identifying exactly the terms equated by `eq(Φ₁)` (`Proof.sat_of`, `Proof.key`). Hence a
  query is unsatisfiable iff it is ill-formed, or two distinct constants are equated, or the
  two sides of an inequality are equated, or some `Φ₃ⁱ` maps homomorphically into the canonical
  database (`Proof.unsat_cases`). The verifier `Proof.check` checks such a witness: equalities
  are witnessed by paths of equalities of `Φ₁` (short paths by `Proof.short_path`), the
  homomorphism by an assignment of the variables `z̄ᵢ` together with the matched atoms of `Φ₁`.
  It is sound (`Proof.check_sound`), complete with polynomial witnesses (`Proof.complete`), and
  polynomial-time (`Proof.check_poly`).
* **Hardness** (`Proof.npHard`). 3-colorability reduces to unsatisfiability: the query with
  `Φ₁` the triangle on three constants and `Φ₃` the edges of the graph (plus one triangle edge,
  to keep `Φ₃` non-empty) is unsatisfiable iff the graph maps homomorphically to the triangle
  (`Proof.red_correct`); the map is polynomial-time (`Proof.red_poly`).
-/

open Cslib.Complexity

theorem main : MainStatement := by
  have h : NPComplete Spec.enc {i | Problem.IsYes i}ᶜ := ⟨Proof.compl_mem_NP, Proof.npHard⟩
  have h' := h.compl
  rwa [compl_compl] at h'
