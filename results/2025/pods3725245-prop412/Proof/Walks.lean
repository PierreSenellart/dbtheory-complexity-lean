import Spec

/-! # `L`-walks for `L = axb|cxd` are chains of three facts -/

namespace PropProof

open Problem (Letter)

/-- An `L`-walk is a chain of three facts labeled `axb` or `cxd`. -/
theorem hasLWalk_iff {V : Type} (T : Set (Spec.Edge V)) :
    Spec.HasLWalk T ↔ ∃ f1 f2 f3 : Spec.Edge V, f1 ∈ T ∧ f2 ∈ T ∧ f3 ∈ T ∧
      f1.2.2 = f2.1 ∧ f2.2.2 = f3.1 ∧
      ((f1.2.1 = .a ∧ f2.2.1 = .x ∧ f3.2.1 = .b) ∨
        (f1.2.1 = .c ∧ f2.2.1 = .x ∧ f3.2.1 = .d)) := by
  constructor
  · rintro ⟨w, ⟨hmem, hchain⟩, hl⟩
    rcases w with _ | ⟨f1, _ | ⟨f2, _ | ⟨f3, _ | ⟨f4, w⟩⟩⟩⟩ <;>
      simp [Problem.L] at hl
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hchain
      refine ⟨f1, f2, f3, hmem _ (by simp), hmem _ (by simp), hmem _ (by simp),
        hchain.1, hchain.2, ?_⟩
      rcases hl with h | h <;> simp [h]
  · rintro ⟨f1, f2, f3, h1, h2, h3, c12, c23, hl⟩
    refine ⟨[f1, f2, f3], ⟨?_, ?_⟩, ?_⟩
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> assumption
    · simp [List.isChain_cons_cons, c12, c23]
    · rcases hl with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;> simp [Problem.L, e1, e2, e3]

end PropProof
