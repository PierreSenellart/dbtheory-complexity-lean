import Mathlib
import Spec
import Proof.Computable

/-! # Assembly: Corollary 4 from the undecidability of the halting problem -/

open Problem CQRed PolyLists Nat.Partrec Function

namespace MainProof

local infixr:65 " ⊗ " => Sum.elim

/-- The halting problem (on input 0) as solvability of `A_c(Ξ) = B_c(Ξ)`. -/
theorem halting_lists : ∃ A0 B0 : List (List ℕ), ∀ c : Code, (c.eval 0).Dom ↔
    ∃ Ξ : ℕ → ℕ, evalP Ξ (substP (Encodable.encode c) A0) =
      evalP Ξ (substP (Encodable.encode c) B0) := by
  obtain ⟨n, p, hp⟩ := DPRM.halting_poly
  let e : Fin2 1 ⊕ Fin n → ℕ := Sum.elim (fun _ => 0) (fun j => j.val + 1)
  obtain ⟨A0, B0, hAB⟩ := poly_syntactic e p
  refine ⟨A0, B0, fun c => ?_⟩
  set N := Encodable.encode c
  have key : ∀ (Ξ : ℕ → ℕ) (t : Fin n → ℕ), (∀ j : Fin n, Ξ j = t j) →
      p ((fun _ => N) ⊗ t) =
        (evalP Ξ (substP N A0) : ℤ) - evalP Ξ (substP N B0) := by
    intro Ξ t ht
    rw [evalP_substP, evalP_substP, ← hAB]
    congr 1
    funext i
    rcases i with _ | j
    · rfl
    · simp [e, ht j]
  rw [hp c]
  constructor
  · rintro ⟨t, ht⟩
    let Ξ : ℕ → ℕ := fun j => if h : j < n then t ⟨j, h⟩ else 0
    refine ⟨Ξ, ?_⟩
    rw [key Ξ t (fun j => by simp [Ξ, j.isLt])] at ht
    omega
  · rintro ⟨Ξ, hΞ⟩
    refine ⟨fun j => Ξ j, ?_⟩
    rw [key Ξ (fun j => Ξ j) (fun j => rfl), hΞ]
    simp

/-- The reduction from the halting problem. -/
def red (A0 B0 : List (List ℕ)) (c : Code) : Instance :=
  mkInstance (finalS (substP (Encodable.encode c) A0) (substP (Encodable.encode c) B0))
    (finalB (substP (Encodable.encode c) A0) (substP (Encodable.encode c) B0))

theorem red_primrec (A0 B0 : List (List ℕ)) :
    @Primrec Code Instance _ Spec.primcodable (red A0 B0) := by
  letI := Spec.primcodable
  have hA : Primrec fun c : Code => substP (Encodable.encode c) A0 :=
    CompRed.substP_primrec.comp Primrec.encode (Primrec.const A0)
  have hB : Primrec fun c : Code => substP (Encodable.encode c) B0 :=
    CompRed.substP_primrec.comp Primrec.encode (Primrec.const B0)
  exact CompRed.mkInstance_primrec.comp (CompRed.finalS_primrec.comp hA hB)
    (CompRed.finalB_primrec.comp hA hB)

theorem red_iff (A0 B0 : List (List ℕ)) (hAB : ∀ c : Code, (c.eval 0).Dom ↔
    ∃ Ξ : ℕ → ℕ, evalP Ξ (substP (Encodable.encode c) A0) =
      evalP Ξ (substP (Encodable.encode c) B0)) (c : Code) :
    IsYes (red A0 B0 c) ↔ ¬ (c.eval 0).Dom := by
  rw [red, reduction_correct _ _ (final_dom _ _), final_iff, hAB c]
  simp

theorem main' : ¬ @ComputablePred Problem.Instance Spec.primcodable Problem.IsYes := by
  letI := Spec.primcodable
  intro h
  obtain ⟨A0, B0, hAB⟩ := halting_lists
  obtain ⟨hd, hc⟩ := h
  have hq : ComputablePred fun c : Code => ¬ (c.eval 0).Dom := by
    refine ⟨fun c => decidable_of_iff _ (red_iff A0 B0 hAB c), ?_⟩
    refine (hc.comp (red_primrec A0 B0).to_comp).of_eq fun c => ?_
    exact decide_eq_decide.mpr (red_iff A0 B0 hAB c)
  have hq' := hq.not
  simp only [not_not] at hq'
  exact ComputablePred.halting_problem 0 hq'

end MainProof
