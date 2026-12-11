import Spec
import Proof.Equiv

/-!
# Proposition 17, case 2: NP-hardness of bounded repair under `Γ_{A₁ ⊑ A₂}`

Reduction from CNF satisfiability, following the paper's proof (full version, Appendix D):
the points are the clauses `f_j`, the variables `x_k` and the literal points `x_k^T`, `x_k^F`;
`x_k` is adjacent to `x_k^T` and `x_k^F`, and `f_j` to `x_k^T` (resp. `x_k^F`) when `x_k`
occurs positively (resp. negatively) in `f_j`. Adjacent points are at distance `1`, other
distinct points at distance `2` (the paper's shortest-path metric, truncated at `2`, which
does not change which moves have length at most `τ = 1`). The database has one `A₁`-cell
on each `f_j` and one `A₂`-cell on each `x_k`. Formulas without clauses (which would give a
consistent database) are mapped to a fixed yes-instance. See `Proof/Reduction.lean` for the
construction and its polynomial-time certificate and `Proof/Correct.lean`,
`Proof/Equiv.lean` for its correctness.
-/

open Cslib.Complexity Cslib.Logic.PL Proof Problem

theorem mainInst_isYes (φ : CNF ℕ) (hφ : 0 < φ.length) (σ : ℕ → Bool) (hσ : φ.eval σ = true) :
    IsYes (mainInst φ) :=
  ⟨isFiniteMetric φ, by norm_num [mainInst], isOver φ, not_satisfies φ hφ, repair_of_sat φ σ hσ⟩

theorem yesInst_isYes : IsYes yesInst :=
  mainInst_isYes _ (by decide) (fun _ => true) (by decide)

theorem red_correct (φ : CNF ℕ) : φ ∈ SAT ↔ red φ ∈ {i | IsYes i} := by
  simp only [Set.mem_ofPred_eq, mem_SAT, red]
  split_ifs with h
  · have : φ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨fun _ => yesInst_isYes, fun _ => ⟨fun _ => true, rfl⟩⟩
  · have hφ : 0 < φ.length := by omega
    constructor
    · rintro ⟨σ, hσ⟩
      exact mainInst_isYes φ hφ σ hσ
    · rintro ⟨-, -, -, -, E, hE⟩
      exact sat_of_repair φ hE

theorem main : MainStatement :=
  CookLevin.SAT_npHard.trans ⟨red, hred, red_correct⟩
