import Problem
import CslibFrontier.Computability.Complexity.Problems.SharpSAT
import Mathlib

/-!
# The instances of the positive CNF game built from a CNF formula

Let `ψ` be a CNF formula whose distinct variables are `v₀, …, v_{n-1}` (`dv ψ`). Following the
proof of Lemma 21, the formula is made positive and padded:

* each variable `vᵢ` gets two positive variables `X_{2i+1}` ("`vᵢ` is true") and `X_{2i+2}`
  ("`vᵢ` is false"), with the clause `X_{2i+1} ∨ X_{2i+2}` (`pairClauses`);
* a literal `(v, b)` becomes `X_{2i+1}` or `X_{2i+2}` with `i` the index of `v` (`lit`);
* the player is `z = X_{2n+1}`, in a clause `X_{2n+1} ∨ X_{2n+2} ∨ … ∨ X_{2n+1+j}` of its own
  together with the `j` padding variables, as in the formulas `ϕ̂_j` of the paper.

The marginal contribution of `z` to a coalition `C` is `1` exactly when `C` consists of variables
`X_1, …, X_{2n}` and models the other clauses (`count_inst`). Such a model has at least `n`
elements, and its models with exactly `n` elements are the satisfying assignments of `ψ`
(`card_layer`). The `n`-th finite difference in `j` of the values `count (inst ψ j) / j!` isolates
this layer (`alternating_sum`).
-/

open Finset Cslib.Logic.PL Cslib.Complexity

namespace Lemma21

/-- The distinct variables of `ψ`. -/
def dv (ψ : CNF ℕ) : List ℕ := ψ.distinctVars

/-- The positive variable of a literal. -/
def lit (ψ : CNF ℕ) (l : Literal ℕ) : ℕ := 2 * (dv ψ).idxOf l.1 + (if l.2 then 1 else 2)

/-- The clauses `X_{2i+1} ∨ X_{2i+2}`. -/
def pairClauses (n : ℕ) : List (List ℕ) := (List.range n).map fun i => [2 * i + 1, 2 * i + 2]

/-- The clauses not containing the player. -/
def baseClauses (ψ : CNF ℕ) : List (List ℕ) :=
  pairClauses (dv ψ).length ++ ψ.map (fun c => c.map (lit ψ))

/-- The instance with `j` padding variables. -/
def inst (ψ : CNF ℕ) (j : ℕ) : Problem.Instance where
  numVars := 2 * (dv ψ).length + 1 + j
  clauses := List.range' (2 * (dv ψ).length + 1) (j + 1) :: baseClauses ψ
  player := 2 * (dv ψ).length + 1

/-- `S` models the clauses not containing the player. -/
def BaseModels (ψ : CNF ℕ) (S : Finset ℕ) : Prop := ∀ D ∈ baseClauses ψ, ∃ x ∈ D, x ∈ S

instance (ψ : CNF ℕ) : DecidablePred (BaseModels ψ) := by
  intro S; unfold BaseModels; infer_instance

variable (ψ : CNF ℕ)

theorem mem_dv {v : ℕ} : v ∈ dv ψ ↔ v ∈ ψ.vars := CNF.mem_distinctVars

theorem idxOf_lt {v : ℕ} {c : Clause ℕ} {b : Bool} (hc : c ∈ ψ) (hv : (v, b) ∈ c) :
    (dv ψ).idxOf v < (dv ψ).length :=
  List.idxOf_lt_length_iff.2 ((mem_dv ψ).2 (CNF.mem_vars.2 ⟨c, hc, b, hv⟩))

theorem bound_of_mem_base {D : List ℕ} (hD : D ∈ baseClauses ψ) {x : ℕ} (hx : x ∈ D) :
    1 ≤ x ∧ x ≤ 2 * (dv ψ).length := by
  simp only [baseClauses, pairClauses, List.mem_append, List.mem_map, List.mem_range] at hD
  rcases hD with ⟨i, hi, rfl⟩ | ⟨c, hc, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  · obtain ⟨⟨v, b⟩, hl, rfl⟩ := List.mem_map.1 hx
    have := idxOf_lt ψ hc hl
    simp only [lit]
    split <;> omega

theorem baseModels_insert {S : Finset ℕ} {z : ℕ} (hz : 2 * (dv ψ).length < z) :
    BaseModels ψ (insert z S) ↔ BaseModels ψ S := by
  refine forall₂_congr fun D hD => ⟨fun ⟨x, hx, hxS⟩ => ⟨x, hx, ?_⟩,
    fun ⟨x, hx, hxS⟩ => ⟨x, hx, Finset.mem_insert_of_mem hxS⟩⟩
  rcases Finset.mem_insert.1 hxS with rfl | h
  · have := bound_of_mem_base ψ hD hx
    omega
  · exact h

theorem models_inst_iff (j : ℕ) (C : Finset ℕ) :
    Problem.Models (inst ψ j) C ↔
      (∃ x ∈ C, 2 * (dv ψ).length + 1 ≤ x ∧ x ≤ 2 * (dv ψ).length + 1 + j) ∧
        BaseModels ψ C := by
  simp only [Problem.Models, inst, List.forall_mem_cons, BaseModels, List.mem_range'_1]
  refine and_congr_left' ⟨fun ⟨x, hx, hxC⟩ => ⟨x, hxC, by omega⟩,
    fun ⟨x, hxC, hx⟩ => ⟨x, by omega, hxC⟩⟩

theorem wellFormed_inst (j : ℕ) : Problem.WellFormed (inst ψ j) := by
  refine ⟨?_, ?_⟩
  · simp [Problem.players, inst]
  · intro D hD x hx
    simp only [inst, List.mem_cons] at hD
    simp only [Problem.players, inst, Finset.mem_Icc]
    rcases hD with rfl | hD
    · rw [List.mem_range'_1] at hx
      omega
    · have := bound_of_mem_base ψ hD hx
      omega

theorem marginal (j : ℕ) {C : Finset ℕ}
    (hC : C ⊆ (Icc 1 (2 * (dv ψ).length + 1 + j)).erase (2 * (dv ψ).length + 1)) :
    Problem.nu (inst ψ j) (insert (2 * (dv ψ).length + 1) C) - Problem.nu (inst ψ j) C =
      if C ⊆ Icc 1 (2 * (dv ψ).length) ∧ BaseModels ψ C then 1 else 0 := by
  have hins := baseModels_insert ψ (S := C) (z := 2 * (dv ψ).length + 1) (by omega)
  simp only [Problem.nu, models_inst_iff, hins]
  set n := (dv ψ).length
  by_cases hsub : C ⊆ Icc 1 (2 * n)
  · have hno : ¬∃ x ∈ C, 2 * n + 1 ≤ x ∧ x ≤ 2 * n + 1 + j := by
      rintro ⟨x, hx, h⟩
      have := Finset.mem_Icc.1 (hsub hx)
      omega
    have hyes : ∃ x ∈ insert (2 * n + 1) C, 2 * n + 1 ≤ x ∧ x ≤ 2 * n + 1 + j :=
      ⟨2 * n + 1, Finset.mem_insert_self _ _, by omega⟩
    split_ifs <;> simp_all
    obtain ⟨x, hx, h⟩ := ‹∃ x ∈ C, 2 * n < x ∧ x ≤ 2 * n + 1 + j›
    have := hno x hx h.1
    omega
  · obtain ⟨x, hx, hxn⟩ := Finset.not_subset.1 hsub
    have hx' := hC hx
    simp only [Finset.mem_erase, Finset.mem_Icc] at hx' hxn
    have h1 : ∃ x ∈ C, 2 * n + 1 ≤ x ∧ x ≤ 2 * n + 1 + j := ⟨x, hx, by omega⟩
    have h2 : ∃ x ∈ insert (2 * n + 1) C, 2 * n + 1 ≤ x ∧ x ≤ 2 * n + 1 + j :=
      ⟨x, Finset.mem_insert_of_mem hx, by omega⟩
    split_ifs <;> simp_all

/-- The models among the coalitions of variables `X_1, …, X_{2n}`. -/
def models : Finset (Finset ℕ) := (Icc 1 (2 * (dv ψ).length)).powerset.filter (BaseModels ψ)

theorem count_inst (j : ℕ) :
    Problem.count (inst ψ j) =
      ∑ S ∈ models ψ, S.card.factorial * (2 * (dv ψ).length + j - S.card).factorial := by
  set n := (dv ψ).length
  unfold Problem.count
  simp only [wellFormed_inst ψ j, ite_true]
  suffices h : Problem.scaledShapley (inst ψ j) =
      ((∑ S ∈ models ψ, S.card.factorial * (2 * n + j - S.card).factorial : ℕ) : ℤ) by
    rw [h, Int.toNat_natCast]
  unfold Problem.scaledShapley Problem.players
  have hP : (inst ψ j).numVars = 2 * n + 1 + j := rfl
  have hz : (inst ψ j).player = 2 * n + 1 := rfl
  rw [hP, hz]
  rw [Finset.sum_congr rfl fun C hC => by rw [marginal ψ j (Finset.mem_powerset.1 hC)]]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have hfilter : ((Icc 1 (2 * n + 1 + j)).erase (2 * n + 1)).powerset.filter
      (fun C => C ⊆ Icc 1 (2 * n) ∧ BaseModels ψ C) = models ψ := by
    ext C
    simp only [models, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun x hx => ?_, h1, h2⟩
      have := Finset.mem_Icc.1 (h1 hx)
      simp only [Finset.mem_erase, Finset.mem_Icc]
      omega
  rw [hfilter]
  push_cast
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 3
  omega

theorem subset_of_mem_models {S : Finset ℕ} (hS : S ∈ models ψ) :
    S ⊆ Icc 1 (2 * (dv ψ).length) :=
  Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1

theorem pair_mem {S : Finset ℕ} (hS : BaseModels ψ S) {i : ℕ} (hi : i < (dv ψ).length) :
    2 * i + 1 ∈ S ∨ 2 * i + 2 ∈ S := by
  obtain ⟨x, hx, hxS⟩ := hS [2 * i + 1, 2 * i + 2]
    (List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact Or.inl hxS
  · exact Or.inr hxS

/-- Every model hits every pair, so the map `x ↦ (x - 1) / 2` sends it onto `range n`. -/
theorem range_subset_image {S : Finset ℕ} (hS : BaseModels ψ S) :
    range (dv ψ).length ⊆ S.image (fun x => (x - 1) / 2) := by
  intro i hi
  rcases pair_mem ψ hS (Finset.mem_range.1 hi) with h | h
  · exact Finset.mem_image.2 ⟨_, h, by omega⟩
  · exact Finset.mem_image.2 ⟨_, h, by omega⟩

theorem le_card {S : Finset ℕ} (hS : S ∈ models ψ) : (dv ψ).length ≤ S.card := by
  have h := Finset.card_le_card (range_subset_image ψ (Finset.mem_filter.1 hS).2)
  rw [Finset.card_range] at h
  exact h.trans Finset.card_image_le

theorem card_le {S : Finset ℕ} (hS : S ∈ models ψ) : S.card ≤ 2 * (dv ψ).length := by
  have := Finset.card_le_card (subset_of_mem_models ψ hS)
  simpa using this

end Lemma21
