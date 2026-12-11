import Proof.MemSem

/-!
# Membership in NP under the core promise

`Proof.Mem.P` is the problem defined on finite structures by the existential
second-order sentence of `Proof.MemFormulas` (and equal to `Spec.problem` on infinite
ones, which complexity classes do not see). It is in NP, and it agrees with
`Spec.problem` on the well-formed structures satisfying the promise (`agree`).
-/

namespace Proof.Mem

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

/-- The problem defined by the existential second-order sentence. -/
def Pso : DecisionProblem L where
  Holds A _ := SORealize L A [memBlock] kernel true
  iso_invariant e := sorealize_iso e _ _ _

theorem pso_mem : Pso ∈ NP := ⟨[memBlock], rfl, kernel, fun _ _ _ _ => Iff.rfl⟩

/-- The membership witness: `Pso` on finite structures, `Spec.problem` on infinite ones. -/
def P : DecisionProblem L where
  Holds A _ := (Finite A ∧ Pso A) ∨ (¬Finite A ∧ problem A)
  iso_invariant e := by
    rw [e.toEquiv.finite_iff, Pso.iso_invariant e, problem.iso_invariant e]

theorem P_mem : P ∈ NP := by
  refine (NP.mem_congr_finite fun A _ hA => ?_).mpr pso_mem
  change (Finite A ∧ Pso A) ∨ (¬Finite A ∧ problem A) ↔ Pso A
  exact ⟨fun h => h.elim (fun h => h.2) (fun h => absurd hA h.1), fun h => Or.inl ⟨hA, h⟩⟩

section Bridge

variable {A : Type} [L.Structure A]

/-- The second-order sentence holds iff some relations satisfy the kernel conditions. -/
theorem pso_iff : Pso A ↔ WFS A ∧ ∃ (F : A → A → Prop) (R1 R2 : A → Prop) (G1 G2 : A → A → Prop),
    KSem F R1 R2 G1 G2 := by
  change (∃ σ : memBlock.Assignment A, _) ↔ _
  constructor
  · rintro ⟨σ, hσ⟩
    let := memBlock.structure σ
    have h : A ⊨ kernel := hσ
    rw [kernel, Sentence.Realize, Formula.realize_inf] at h
    exact ⟨realize_wfK.mp h.1, Fr, R1r, R2r, G1r, G2r, realize_kK.mp h.2⟩
  · rintro ⟨hW, F, R1, R2, G1, G2, hK⟩
    let σ : memBlock.Assignment A := fun j => match j with
      | .f => fun (w : Fin 2 → A) => F (w 0) (w 1)
      | .r1 => fun (w : Fin 1 → A) => R1 (w 0)
      | .r2 => fun (w : Fin 1 → A) => R2 (w 0)
      | .g1 => fun (w : Fin 2 → A) => G1 (w 0) (w 1)
      | .g2 => fun (w : Fin 2 → A) => G2 (w 0) (w 1)
    refine ⟨σ, ?_⟩
    let := memBlock.structure σ
    show A ⊨ kernel
    rw [kernel, Sentence.Realize, Formula.realize_inf]
    exact ⟨realize_wfK.mpr hW, realize_kK.mpr hK⟩

/-- On an empty structure, the sentence holds. -/
theorem pso_of_isEmpty [IsEmpty A] : Pso A :=
  pso_iff.mpr ⟨⟨fun p => isEmptyElim p, fun p => isEmptyElim p, fun p => isEmptyElim p,
    fun p => isEmptyElim p, fun p => isEmptyElim p, fun p => isEmptyElim p⟩,
    fun _ _ => False, fun _ => False, fun _ => False, fun _ _ => False, fun _ _ => False,
    ⟨fun _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ _ h => h.elim,
      fun p => isEmptyElim p, fun _ h => h.elim, fun p => isEmptyElim p, fun _ _ h => h.elim,
      fun _ h => h.elim, fun p => isEmptyElim p, fun _ _ h => h.elim, fun _ h => h.elim,
      fun _ _ _ h => h.elim, fun _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩⟩

/-- An empty structure reads only as a yes-instance. -/
theorem isYes_of_isEmpty [IsEmpty A] {ν : A → ℕ} {i : Instance} (h : ReadsWith ν i) :
    IsYes i := by
  have hh1 : i.q1.head = [] := List.eq_nil_iff_forall_not_mem.mpr fun v hv => by
    obtain ⟨k, hk, -⟩ := List.getElem_of_mem hv
    obtain ⟨p, -⟩ := h.head1.2 k hk
    exact isEmptyElim p
  have hh2 : i.q2.head = [] := List.eq_nil_iff_forall_not_mem.mpr fun v hv => by
    obtain ⟨k, hk, -⟩ := List.getElem_of_mem hv
    obtain ⟨p, -⟩ := h.head2.2 k hk
    exact isEmptyElim p
  have hb1 : i.q1.body = [] := List.eq_nil_iff_forall_not_mem.mpr fun α hα => by
    obtain ⟨a, -⟩ := h.body1.2 α hα
    exact isEmptyElim a
  have hb2 : i.q2.body = [] := List.eq_nil_iff_forall_not_mem.mpr fun α hα => by
    obtain ⟨a, -⟩ := h.body2.2 α hα
    exact isEmptyElim a
  refine ⟨⟨by rw [hh1, hh2], by rw [hh1]; exact List.nodup_nil, by rw [hh2]; exact List.nodup_nil,
    fun x hx => by simp [hh1] at hx, fun x hx => by simp [hh2] at hx,
    fun α hα => by simp [hb1, hb2] at hα⟩, ?_⟩
  have := editDist_le i.q1 i.q2
  rw [hb1, hb2] at this
  simp at this
  omega

end Bridge

/-- `P` agrees with `Spec.problem` on the well-formed structures satisfying the promise. -/
theorem agree : wellFormed ⊓ promise ⊓ P = wellFormed ⊓ promise ⊓ problem := by
  ext A _
  simp only [DecisionProblem.min_holds]
  refine and_congr_right fun ⟨hW, hpr⟩ => ?_
  change (Finite A ∧ Pso A) ∨ (¬Finite A ∧ problem A) ↔ problem A
  by_cases hA : Finite A
  · simp only [hA, true_and, not_true_eq_false, false_and, or_false]
    obtain ⟨i, ⟨ν, h⟩, hp⟩ := hpr
    have hprob : problem A ↔ IsYes i :=
      ⟨fun ⟨j, hj, hy⟩ => ((Reads.iff ⟨ν, h⟩ hj).1).mpr hy, fun hy => ⟨i, ⟨ν, h⟩, hy⟩⟩
    rw [hprob]
    rcases isEmpty_or_nonempty A with hE | hN
    · exact ⟨fun _ => isYes_of_isEmpty h, fun _ => pso_of_isEmpty⟩
    · have hc : Clean A := realize_wfSentence.mp hW
      rw [pso_iff]
      exact sem_iff hc h hp
  · simp [hA]

end Proof.Mem
