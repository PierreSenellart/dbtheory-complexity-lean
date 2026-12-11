import Proof.Kernel

/-!
# Membership in NP

On well-formed finite structures the problem is defined by the `Σ₁` sentence of
`Proof.Kernel`: guess `V` and the long divisions certifying that the cut entries of
`V` sum to less than `1`.
-/

namespace DCProof

open FirstOrder Language Structure DescriptiveComplexity Spec

theorem kernel_iff_sIsYes {A : Type} [Spec.L.Structure A] [Finite A]
    (hwf : A ⊨ wfSentence) :
    SIsYes A ↔ SORealize Spec.L A [dcGuessBlock] dcKernel true := by
  rw [sIsYes_iff_sem hwf]
  obtain ⟨hlin, -⟩ := wf_facts hwf
  constructor
  · rintro ⟨V, R, C, Q, T, D, hW, hV1, hV2, hstep, hchain⟩
    let ρ : dcGuessBlock.Assignment A := fun idx => match idx with
      | .vv => fun w : Fin 1 → A => V (w 0)
      | .rr => fun w : Fin 4 → A => R (w 0) (w 1, w 2) (w 3)
      | .cc => fun w : Fin 4 → A => C (w 0) (w 1, w 2) (w 3)
      | .qq => fun w : Fin 3 → A => Q (w 0) (w 1, w 2)
      | .tt => fun w : Fin 3 → A => T (w 0) (w 1, w 2)
      | .dd => fun w : Fin 3 → A => D (w 0) (w 1, w 2)
    refine ⟨ρ, ?_⟩
    let _ : dcSOLang.Structure A := @sumStructure _ _ A _ (dcGuessBlock.structure ρ)
    show A ⊨ dcKernel
    rw [realize_dcKernel]
    have hlin' : IsLinOrd (KLe (M := A)) := hlin
    obtain ⟨h1, h2, h3, h4⟩ := hW
    have hs : KStepAll A := hstep
    have hc : KChainAll A := hchain
    obtain ⟨h7, h8, h9, h10, h11, h12, h13⟩ := (steps_iff hlin').mpr hs
    obtain ⟨h14, h15, h16, h17⟩ := chain_iff.mpr hc
    exact ⟨fun a u ha hu hx => h1 a ha u hu hx, h2, h3, h4, hV1, hV2, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  · rintro ⟨ρ, hρ⟩
    let _ : dcSOLang.Structure A := @sumStructure _ _ A _ (dcGuessBlock.structure ρ)
    have hρ' : A ⊨ dcKernel := hρ
    rw [realize_dcKernel] at hρ'
    have hlin' : IsLinOrd (KLe (M := A)) := hlin
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hρ'
    have hs := (steps_iff hlin').mp ⟨h7, h8, h9, h10, h11, h12, h13⟩
    have hc := chain_iff.mp ⟨h14, h15, h16, h17⟩
    exact ⟨fun x => KV x, fun a s p => KR a s.1 s.2 p, fun a s p => KC a s.1 s.2 p,
      fun a s => KQ a s.1 s.2, fun a s => KT a s.1 s.2, fun a s => KD a s.1 s.2,
      ⟨fun a ha u hu hx => h1 a u ha hu hx, h2, h3, h4⟩, h5, h6, hs, hc⟩

/-- The problem witnessing membership: the `Σ₁` sentence on nonempty finite structures,
the problem itself elsewhere. -/
noncomputable def memProblem : DecisionProblem Spec.L where
  Holds A _ := (Finite A ∧ Nonempty A ∧ SORealize Spec.L A [dcGuessBlock] dcKernel true) ∨
    (¬ (Finite A ∧ Nonempty A) ∧ SIsYes A)
  iso_invariant := by
    intro A B _ _ e
    have hfin : Finite A ↔ Finite B :=
      ⟨fun _ => Finite.of_equiv A e.toEquiv, fun _ => Finite.of_equiv B e.toEquiv.symm⟩
    have hne : Nonempty A ↔ Nonempty B :=
      ⟨fun ⟨a⟩ => ⟨e a⟩, fun ⟨b⟩ => ⟨e.symm b⟩⟩
    have hso := sorealize_iso e [dcGuessBlock] dcKernel true
    have hyes : SIsYes A ↔ SIsYes B := Spec.problem.iso_invariant e
    exact or_congr (and_congr hfin (and_congr hne hso))
      (and_congr (not_congr (and_congr hfin hne)) hyes)

theorem memProblem_mem_NP : memProblem ∈ NP := by
  show SigmaSODefinable 1 memProblem
  refine ⟨[dcGuessBlock], rfl, dcKernel, ?_⟩
  intro A _ hfin hne
  show (Finite A ∧ Nonempty A ∧ _) ∨ (¬ (Finite A ∧ Nonempty A) ∧ _) ↔ _
  constructor
  · rintro (⟨-, -, h⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd ⟨hfin, hne⟩ h
  · intro h
    exact Or.inl ⟨hfin, hne, h⟩

theorem memProblem_agrees :
    Spec.wellFormed ⊓ Spec.promise ⊓ memProblem =
      Spec.wellFormed ⊓ Spec.promise ⊓ Spec.problem := by
  ext A _
  simp only [DecisionProblem.min_holds]
  refine and_congr_right fun ⟨hwf, _⟩ => ?_
  have hwf' : A ⊨ wfSentence := hwf
  show (Finite A ∧ Nonempty A ∧ _) ∨ (¬ (Finite A ∧ Nonempty A) ∧ _) ↔ SIsYes A
  by_cases hfn : Finite A ∧ Nonempty A
  · obtain ⟨hfin, hne⟩ := hfn
    rw [kernel_iff_sIsYes hwf']
    constructor
    · rintro (⟨-, -, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd ⟨hfin, hne⟩ h
    · intro h
      exact Or.inl ⟨hfin, hne, h⟩
  · constructor
    · rintro (⟨h1, h2, -⟩ | ⟨-, h⟩)
      · exact absurd ⟨h1, h2⟩ hfn
      · exact h
    · intro h
      exact Or.inr ⟨hfn, h⟩

theorem membership : ∃ P : DecisionProblem Spec.L, P ∈ NP ∧
    Spec.wellFormed ⊓ Spec.promise ⊓ P = Spec.wellFormed ⊓ Spec.promise ⊓ Spec.problem :=
  ⟨memProblem, memProblem_mem_NP, memProblem_agrees⟩

end DCProof
