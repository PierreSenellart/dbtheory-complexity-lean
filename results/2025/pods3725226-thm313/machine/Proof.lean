import Spec
import Proof.Defs
import Proof.PolyTime
import Proof.Gadget
import Proof.Split

/-!
# Theorem 3.13: D-3GMOP is NP-hard

Following the paper, the proof is a polynomial-time reduction from 3SAT (known to be NP-hard)
to D-3GMOP (`Proof.reduce`). The reduction first splits the occurrences of the variables
(`Proof/Split.lean`, which replaces the paper's Lemma 3.15 by Papadimitriou's occurrence-splitting
construction, producing a formula in which every literal occurs in at most two clauses) and then
builds the weighted graph of the paper's Lemma 3.16 (`Proof/Gadget.lean`, Claims 3.17–3.19).
Its polynomial running time is certified in `Proof/PolyTime.lean`.
-/

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

namespace Proof

theorem varsLt_compact (φ : CNF ℕ) : VarsLt φ.vars.length φ.compact := by
  intro j l hl
  apply CNF.mem_vars_compact_lt
  rw [CNF.mem_vars]
  by_cases hj : j < φ.compact.length
  · exact ⟨_, cl_mem hj, l.2, hl⟩
  · rw [cl_eq_nil (by omega)] at hl; simp at hl

theorem width_compact (φ : CNF ℕ) (h : ∀ c ∈ φ, c.length ≤ 3) :
    ∀ j, (cl φ.compact j).length ≤ 3 := by
  intro j
  by_cases hj : j < φ.compact.length
  · have hm := cl_mem hj
    have : (cl φ.compact j).length ∈ φ.compact.map List.length := List.mem_map_of_mem hm
    rw [CNF.map_length_compact] at this
    obtain ⟨c, hc, he⟩ := List.mem_map.1 this
    rw [← he]; exact h c hc
  · rw [cl_eq_nil (by omega)]; simp

/-- Correctness of the reduction: `φ` is a yes-instance of 3SAT iff `reduce φ` is a yes-instance
of D-3GMOP. -/
theorem reduce_correct (φ : CNF ℕ) : φ ∈ ThreeSAT ↔ reduce φ ∈ {i | Problem.IsYes i} := by
  simp only [Set.mem_ofPred_eq]
  unfold reduce
  split_ifs with h
  · have hw : ∀ c ∈ φ, c.length ≤ 3 := by simpa using h
    have hw' := width_compact φ hw
    have hv := varsLt_compact φ
    simp only [split]
    constructor
    · rintro ⟨-, hs⟩
      apply isYes_of_sat (by omega) (split_varsLt hw' hv) (split_width hw') (split_litDeg hw')
      exact split_sat_of_sat hw' ((CNF.satisfiable_compact φ).2 hs)
    · intro hY
      exact ⟨hw, (CNF.satisfiable_compact φ).1
        (sat_of_split_sat hw' hv (sat_of_isYes (split_varsLt hw' hv) hY))⟩
  · constructor
    · rintro ⟨hw, -⟩; exact absurd (by simpa using hw) h
    · rintro ⟨hv, -⟩; exact absurd hv.2.2.2.2.2.2.2.2.1 (by simp [badInstance])

end Proof

/-- Theorem 3.13 of the paper: the decision problem D-3GMOP is NP-hard. -/
theorem main : MainStatement :=
  ThreeSAT_npHard.trans ⟨Proof.reduce, Proof.reduce_polyTime, Proof.reduce_correct⟩
