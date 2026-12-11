import Proof.Fold

/-!
# Steps of the error automaton outside the scanners
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]

open Gd Classical

/-- The condition on the parameter guessed on entering a scanner. -/
def entryP : ESc → A → Prop
  | .ix, x => WTDig x
  | .fa, x => ∃ t, WTFirst x t
  | _, _ => True

theorem sem_entryG (s : ESc) (va vs vt : Fin 2 → A) :
    (entryG s).sem (asg3 va vs vt) ↔ entryP s (vt 1) := by
  cases s <;> simp [entryG, entryP, sem, WTDig, WTFirst]

variable (va : Fin 2 → A)

theorem eStep_a0 (v : Fin 2 → A) (ℓ : Lt) (t : St A EQ) :
    t ∈ (ENFA va).step (.a0, v) ℓ ↔
      ℓ = .start ∧ (t.1 = .h ∨ t.1 = .f ∨ t.1 = .fr ∨ (t.1 = .acc ∧ ¬IsLinOrd (WTLe (A := A)))) := by
  obtain ⟨q, vt⟩ := t
  simp only [ENFA, Set.mem_setOf_eq]
  cases ℓ <;> cases q <;> simp [eNext, sem]

theorem eStep_f (v : Fin 2 → A) (ℓ : Lt) (t : St A EQ) :
    t ∈ (ENFA va).step (.f, v) ℓ ↔
      t.1 = .f ∨ (ℓ = .sep ∧ t.1 = .h) ∨
        (ℓ = .cel ∧ ∃ s, fEntry s = true ∧ t.1 = .scan s (eInit0 s) ∧ (∀ z, WTLe (t.2 0) z) ∧
          entryP s (t.2 1)) := by
  obtain ⟨q, vt⟩ := t
  simp only [ENFA, Set.mem_setOf_eq]
  rcases q with _ | _ | _ | _ | _ | ⟨s, d⟩ | ⟨s, d⟩
  · cases ℓ <;> simp [eNext, sem]
  · cases ℓ <;> simp [eNext, sem]
  · cases ℓ <;> simp [eNext, sem]
  · cases ℓ <;> simp [eNext, sem]
  · cases ℓ <;> simp [eNext, sem]
  · rcases ℓ with _ | _ | _ | _ | _ | _ | ⟨b, m⟩
    · simp [eNext, sem]
    · simp [eNext, sem]
    · simp [eNext, sem]
    · simp only [eNext, reduceCtorEq, false_or, or_false, false_and, and_false, true_and, ne_eq,
        not_true_eq_false, not_false_eq_true, EQ.scan.injEq]
      by_cases h : fEntry s = true ∧ d = eInit0 s
      · rw [if_pos h]
        simp only [sem, sem_entryG, asg3_t]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨s, h.1, ⟨rfl, h.2⟩, h1, h2⟩
        · rintro ⟨s', -, ⟨rfl, -⟩, h1, h2⟩; exact ⟨h1, h2⟩
      · rw [if_neg h]
        simp only [sem, false_iff]
        rintro ⟨s', hs', ⟨rfl, rfl⟩, -⟩
        exact h ⟨hs', rfl⟩
    · simp [eNext, sem]
    · simp [eNext, sem]
    · simp [eNext, sem]
  · cases ℓ <;> simp [eNext, sem]

theorem eStep_h (v : Fin 2 → A) (ℓ : Lt) (t : St A EQ) :
    t ∈ (ENFA va).step (.h, v) ℓ ↔
      (ℓ ≠ .cel ∧ t.1 = .acc) ∨
        (ℓ = .cel ∧ ∃ s, hEntry s = true ∧ t.1 = .scan s (eInit0 s) ∧ (∀ z, WTLe (t.2 0) z)) := by
  obtain ⟨q, vt⟩ := t
  simp only [ENFA, Set.mem_setOf_eq]
  rcases q with _ | _ | _ | _ | _ | ⟨s, d⟩ | ⟨s, d⟩
  · cases ℓ <;> simp [eNext, sem]
  · cases ℓ <;> simp [eNext, sem]
  · cases ℓ <;> simp [eNext, sem]
  · cases ℓ <;> simp [eNext, sem]
  · cases ℓ <;> simp [eNext, sem]
  · rcases ℓ with _ | _ | _ | _ | _ | _ | ⟨b, m⟩
    · simp [eNext, sem]
    · simp [eNext, sem]
    · simp [eNext, sem]
    · simp only [eNext, reduceCtorEq, false_or, or_false, false_and, and_false, true_and, ne_eq,
        not_true_eq_false, not_false_eq_true, EQ.scan.injEq]
      by_cases h : hEntry s = true ∧ d = eInit0 s
      · rw [if_pos h]
        simp only [sem, asg3_t]
        constructor
        · rintro h1; exact ⟨s, h.1, ⟨rfl, h.2⟩, h1⟩
        · rintro ⟨s', -, ⟨rfl, -⟩, h1⟩; exact h1
      · rw [if_neg h]
        simp only [sem, false_iff]
        rintro ⟨s', hs', ⟨rfl, rfl⟩, -⟩
        exact h ⟨hs', rfl⟩
    · simp [eNext, sem]
    · simp [eNext, sem]
    · simp [eNext, sem]
  · cases ℓ <;> simp [eNext, sem]

theorem eStep_fr (v : Fin 2 → A) (ℓ : Lt) (t : St A EQ) :
    t ∈ (ENFA va).step (.fr, v) ℓ ↔
      (ℓ ≠ .sep ∧ t.1 = .fr) ∨
        (ℓ = .cel ∧ ∃ s, frEntry s = true ∧ t.1 = .scan s (eInit0 s) ∧ (∀ z, WTLe (t.2 0) z) ∧
          entryP s (t.2 1)) := by
  obtain ⟨q, vt⟩ := t
  simp only [ENFA, Set.mem_setOf_eq]
  rcases q with _ | _ | _ | _ | _ | ⟨s, d⟩ | ⟨s, d⟩
  · cases ℓ <;> simp [eNext, sem]
  · cases ℓ <;> simp [eNext, sem]
  · cases ℓ <;> simp [eNext, sem]
  · cases ℓ <;> simp [eNext, sem]
  · cases ℓ <;> simp [eNext, sem]
  · rcases ℓ with _ | _ | _ | _ | _ | _ | ⟨b, m⟩
    · simp [eNext, sem]
    · simp [eNext, sem]
    · simp [eNext, sem]
    · simp only [eNext, reduceCtorEq, false_or, or_false, false_and, and_false, true_and, ne_eq,
        not_true_eq_false, not_false_eq_true, EQ.scan.injEq]
      by_cases h : frEntry s = true ∧ d = eInit0 s
      · rw [if_pos h]
        simp only [sem, sem_entryG, asg3_t]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨s, h.1, ⟨rfl, h.2⟩, h1, h2⟩
        · rintro ⟨s', -, ⟨rfl, -⟩, h1, h2⟩; exact ⟨h1, h2⟩
      · rw [if_neg h]
        simp only [sem, false_iff]
        rintro ⟨s', hs', ⟨rfl, rfl⟩, -⟩
        exact h ⟨hs', rfl⟩
    · simp [eNext, sem]
    · simp [eNext, sem]
    · simp [eNext, sem]
  · cases ℓ <;> simp [eNext, sem]

theorem eStep_out (s : ESc) (d : Dat) (v : Fin 2 → A) (ℓ : Lt) (t : St A EQ) :
    t ∈ (ENFA va).step (.out s d, v) ℓ ↔ (outNext s d ℓ t.1).sem (asg3 va v t.2) := Iff.rfl

/-- The ends of the scanners without continuation are sinks. -/
theorem out_sink {s : ESc} (hs : s ∈ [.rz, .el, .er, .f0, .fa, .fb, .iy, .hy]) (d : Dat)
    (v : Fin 2 → A) : Sink (M := ENFA va) (.out s d, v) := by
  intro ℓ
  ext ⟨q, vt⟩
  simp only [ENFA, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases ℓ <;> cases q <;> simp [eNext, outNext, sem]

theorem ofBool_sem {V : Type} (b : Bool) (v : V → A) : (ofBool b : Gd V).sem v ↔ b = true :=
  sem_ofBool b v

end Proof
