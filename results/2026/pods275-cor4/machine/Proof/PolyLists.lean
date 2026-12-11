import Mathlib
import Proof.CQ.Reduction
import Proof.Dioph.Partrec

/-!
# Polynomials as lists of monomials

From the Diophantine representation of the halting problem to an instance of the polynomial
problem of Theorem 3 (with `c = 2`, `¢ = 3/2`, as in Appendix D / Fact 38).
-/

open CQRed

namespace PolyLists

/-- Product of polynomials. -/
def mulP (P Q : List (List ℕ)) : List (List ℕ) := P.flatMap fun M => Q.map fun N => M ++ N

/-- `k · P`. -/
def repP (k : ℕ) (P : List (List ℕ)) : List (List ℕ) := (List.replicate k P).flatten

/-- Substituting the number `N` for the variable `0`, and shifting the other variables down. -/
def substP (N : ℕ) (P : List (List ℕ)) : List (List ℕ) :=
  P.flatMap fun M => List.replicate (N ^ M.count 0) ((M.filter (· ≠ 0)).map (· - 1))

theorem evalMon_append (Ξ : ℕ → ℕ) (M N : List ℕ) :
    evalMon Ξ (M ++ N) = evalMon Ξ M * evalMon Ξ N := by
  simp [evalMon]

theorem evalP_append (Ξ : ℕ → ℕ) (P Q : List (List ℕ)) :
    evalP Ξ (P ++ Q) = evalP Ξ P + evalP Ξ Q := by
  simp [evalP]

theorem evalP_mulP (Ξ : ℕ → ℕ) (P Q : List (List ℕ)) :
    evalP Ξ (mulP P Q) = evalP Ξ P * evalP Ξ Q := by
  induction P with
  | nil => simp [mulP, evalP]
  | cons M P ih =>
    simp only [mulP, List.flatMap_cons] at ih ⊢
    rw [evalP_append, ih]
    simp only [evalP, List.map_cons, List.sum_cons, List.map_map]
    rw [add_mul]
    congr 1
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro N _
    simp [evalMon_append]

theorem evalP_repP (Ξ : ℕ → ℕ) (k : ℕ) (P : List (List ℕ)) :
    evalP Ξ (repP k P) = k * evalP Ξ P := by
  induction k with
  | zero => simp [repP, evalP]
  | succ k ih =>
    simp only [repP, List.replicate_succ, List.flatten_cons] at ih ⊢
    rw [evalP_append, ih]; ring

theorem count_repP (k : ℕ) (P : List (List ℕ)) (M : List ℕ) :
    (repP k P).count M = k * P.count M := by
  induction k with
  | zero => simp [repP]
  | succ k ih =>
    simp only [repP, List.replicate_succ, List.flatten_cons] at ih ⊢
    rw [List.count_append, ih]; ring

theorem evalMon_shift (N : ℕ) (Ξ : ℕ → ℕ) (M : List ℕ) :
    evalMon (fun i => if i = 0 then N else Ξ (i - 1)) M =
      N ^ M.count 0 * evalMon Ξ ((M.filter (· ≠ 0)).map (· - 1)) := by
  induction M with
  | nil => simp [evalMon]
  | cons i M ih =>
    unfold evalMon at ih ⊢
    by_cases hi : i = 0
    · subst hi
      simp only [List.map_cons, List.prod_cons, if_true, ih, List.count_cons_self, pow_succ,
        List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        if_false]
      ring
    · have h1 : (i :: M).count 0 = M.count 0 := by simp [List.count_cons, hi]
      have h2 : (i :: M).filter (· ≠ 0) = i :: M.filter (· ≠ 0) := by simp [List.filter_cons, hi]
      rw [h1, h2]
      simp only [List.map_cons, List.prod_cons, if_neg hi]
      rw [ih]; ring

theorem evalP_substP (N : ℕ) (Ξ : ℕ → ℕ) (P : List (List ℕ)) :
    evalP Ξ (substP N P) = evalP (fun i => if i = 0 then N else Ξ (i - 1)) P := by
  induction P with
  | nil => simp [substP, evalP]
  | cons M P ih =>
    simp only [substP, List.flatMap_cons] at ih ⊢
    rw [evalP_append, ih]
    simp only [evalP, List.map_cons, List.sum_cons, List.map_replicate, List.sum_replicate,
      smul_eq_mul]
    rw [evalMon_shift]

/-- Every `Poly` is a difference of two ℕ-polynomials given as lists of monomials. -/
theorem poly_syntactic {γ : Type} (e : γ → ℕ) (p : Poly γ) :
    ∃ A B : List (List ℕ), ∀ w : ℕ → ℕ, p (w ∘ e) = (evalP w A : ℤ) - evalP w B := by
  induction p using Poly.induction with
  | H1 i => exact ⟨[[e i]], [], fun w => by simp [evalP, evalMon]⟩
  | H2 n =>
    refine ⟨List.replicate n.toNat [], List.replicate (-n).toNat [], fun w => ?_⟩
    simp [evalP, evalMon]
  | H3 f g hf hg =>
    obtain ⟨Af, Bf, hf⟩ := hf
    obtain ⟨Ag, Bg, hg⟩ := hg
    refine ⟨Af ++ Bg, Bf ++ Ag, fun w => ?_⟩
    simp only [sub_apply, hf, hg, evalP_append]
    push_cast; ring
  | H4 f g hf hg =>
    obtain ⟨Af, Bf, hf⟩ := hf
    obtain ⟨Ag, Bg, hg⟩ := hg
    refine ⟨mulP Af Ag ++ mulP Bf Bg, mulP Af Bg ++ mulP Bf Ag, fun w => ?_⟩
    simp only [mul_apply, hf, hg, evalP_append, evalP_mulP]
    push_cast; ring

/-- The final polynomials: `P_s = 8AB`, `P_b = 2A² + 2B² + 12AB`. -/
def finalS (A B : List (List ℕ)) : List (List ℕ) := repP 8 (mulP A B)

def finalB (A B : List (List ℕ)) : List (List ℕ) :=
  repP 2 (mulP A A) ++ repP 2 (mulP B B) ++ repP 12 (mulP A B)

theorem final_dom (A B : List (List ℕ)) (M : List ℕ) :
    3 * (finalS A B).count M ≤ 2 * (finalB A B).count M := by
  simp only [finalS, finalB, List.count_append, count_repP]
  omega

theorem final_iff (A B : List (List ℕ)) :
    (∀ Ξ, 2 * (1 + evalP Ξ (finalS A B)) ≤ 1 + evalP Ξ (finalB A B)) ↔
      ∀ Ξ, evalP Ξ A ≠ evalP Ξ B := by
  refine forall_congr' fun Ξ => ?_
  simp only [finalS, finalB, evalP_append, evalP_repP, evalP_mulP]
  generalize evalP Ξ A = a
  generalize evalP Ξ B = b
  constructor
  · intro h hab
    rw [hab] at h
    nlinarith
  · intro hab
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · obtain ⟨d, rfl⟩ : ∃ d, b = a + d + 1 := ⟨b - a - 1, by omega⟩
      nlinarith
    · obtain ⟨d, rfl⟩ : ∃ d, a = b + d + 1 := ⟨a - b - 1, by omega⟩
      nlinarith

end PolyLists
