import Proof.Core
import Proof.Enc

/-! # Correctness of the reduction and Theorem 6.1 -/

open Cslib.Logic.PL Cslib.Complexity

namespace Thm61

theorem syntaxOK_iff (φ : CNF ℕ) :
    syntaxOK φ = true ↔ (∀ c ∈ φ, c.length ≤ 3) ∧ ∀ v, φ.vars.count v ≤ 3 := by
  simp only [syntaxOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine and_congr Iff.rfl ⟨fun h v => ?_, fun h v _ => h v⟩
  by_cases hv : v ∈ φ.vars
  · exact h v hv
  · simp [List.count_eq_zero.2 hv]

theorem diversity_nonneg (V : Problem.VolumeAssignment) (Q : Problem.CQ) (D : Problem.Database)
    (S : Finset (List ℕ)) : 0 ≤ Problem.diversity V Q D S := by
  cases V <;> simp only [Problem.diversity] <;> positivity

theorem not_isYes_noI (V : Problem.VolumeAssignment) : ¬ Problem.IsYes (param V) noI := by
  rintro ⟨-, -, S, hS, hcard, -⟩
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by rw [hcard]; simp [noI])
  obtain ⟨h, hh, -⟩ := hS ha
  have := (isHom_iff _ h).1 hh
  simp [noI] at this

theorem isYes_yesI (V : Problem.VolumeAssignment) : Problem.IsYes (param V) yesI := by
  refine ⟨?_, le_rfl, {[0, 1, 2]}, ?_, rfl, ?_⟩
  · intro t ht
    simp only [yesI, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp [param, schema]
  · intro a ha
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha
    subst ha
    exact ⟨id, (isHom_iff _ _).2 (by simp [yesI]), rfl⟩
  · simpa [yesI] using diversity_nonneg _ _ _ _

theorem th_cast (r m : ℕ) : (((((r * m : ℕ) : ℤ) : ℚ)) : ℝ) = ((r * m : ℕ) : ℝ) := by
  push_cast; rfl

theorem red_iff (V : Problem.VolumeAssignment) (r : ℕ) {β : Type} [DecidableEq β]
    (B : List ℕ → Finset β)
    (hdiv : ∀ φ : CNF ℕ, ∀ S : Finset (List ℕ),
      (S : Set (List ℕ)) ⊆ query.answers (facts φ).toFinset →
        Problem.diversity V query (facts φ).toFinset S = ((S.biUnion B).card : ℝ))
    (hcard : ∀ φ : CNF ℕ, (∀ v, φ.vars.count v ≤ 3) →
      ∀ o ∈ occurrences φ, (B (tup (occurrences φ) o)).card = r)
    (hdisj : ∀ φ : CNF ℕ, (∀ v, φ.vars.count v ≤ 3) →
      ∀ o ∈ occurrences φ, ∀ o' ∈ occurrences φ, o ≠ o' →
        (Disjoint (B (tup (occurrences φ) o)) (B (tup (occurrences φ) o')) ↔ ¬ Conf o o'))
    (φ : CNF ℕ) : φ ∈ ThreeSATThree ↔ Problem.IsYes (param V) (red r φ) := by
  change ((∀ c ∈ φ, c.length ≤ 3) ∧ (∀ v, φ.vars.count v ≤ 3) ∧ φ.Satisfiable) ↔ _
  unfold red
  split_ifs with hs he
  · have hφ : φ = [] := List.isEmpty_iff.1 he
    subst hφ
    simp only [isYes_yesI, iff_true]
    exact ⟨by simp, fun v => by simp [CNF.vars], ⟨fun _ => true, rfl⟩⟩
  · obtain ⟨hw, h3⟩ := (syntaxOK_iff φ).1 hs
    have hm : 1 ≤ φ.length := by
      cases φ with
      | nil => simp at he
      | cons _ _ => simp
    rw [and_iff_right hw, and_iff_right h3, ← core B r (hcard φ h3) (hdisj φ h3) h3]
    simp only [Problem.IsYes, param, facts_isOver, hm, true_and]
    refine exists_congr fun S => ?_
    constructor
    · rintro ⟨hS, hc, hle⟩
      refine ⟨hS, hc, ?_⟩
      rw [hdiv φ S hS, th_cast]
      exact_mod_cast hle
    · rintro ⟨hS, hc, hle⟩
      refine ⟨hS, hc, ?_⟩
      rw [hdiv φ S hS, th_cast] at hle
      exact_mod_cast hle
  · have := (syntaxOK_iff φ).not.1 (by simpa using hs)
    simp only [not_isYes_noI, iff_false]
    tauto

end Thm61
