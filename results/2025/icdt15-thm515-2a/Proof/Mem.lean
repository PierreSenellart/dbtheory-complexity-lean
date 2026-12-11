import Proof.MemKernel

/-!
# Membership in coNEXPTIME

The complement of the problem is NP over the expansion `memX`: guess the homomorphism of the
most specific candidate into a negative example.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Proof
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity Spec

section Main

variable {A : Type} [Spec.L.Structure A] [LinearOrder A]

theorem RA_iff (ρ : bB.Assignment (memX.Map A)) (p v : memX.Map A) : RA ρ p v ↔ ρ () ![p, v] :=
  Iff.rfl

/-- The relation of a map `g`. -/
def gRel (g : (PosT A → A) → A) : bB.Assignment (memX.Map A) :=
  fun _ w => ∃ f, w 0 = fnP f ∧ w 1 = elP (g f)

theorem RA_gRel (g : (PosT A → A) → A) (p v : memX.Map A) :
    RA (gRel g) p v ↔ ∃ f, p = fnP f ∧ v = elP (g f) := by
  simp [RA, gRel]

variable [Finite A] [Nonempty A]

theorem kernel_iff :
    (∃ ρ : bB.Assignment (memX.Map A),
      @Sentence.Realize Lk (memX.Map A) (bB.structure₁ (L := Proof.ME) ρ) kernel) ↔
      ¬ WF A ∨ ¬ StructWF A ∨ NoFit A := by
  simp only [realize_kernel]
  obtain ⟨a₀⟩ := ‹Nonempty A›
  constructor
  · rintro ⟨ρ, hfun, htot, hb | ⟨k, hk1, hk2, hU⟩ | ⟨E, hE, hH⟩⟩
    · obtain ⟨p, hp⟩ := hb
      rcases (rm_bad p).mp hp with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · obtain ⟨k0, rfl, hk0⟩ := (rm_headPos k).mp hk2
      refine Or.inr (Or.inr (Or.inl ⟨k0, hk0, fun a0 f hpf k' hk' g hag htup => ?_⟩))
      exact hU (elP a0) (fnP f) ((rm_pf _ _).mpr ⟨a0, f, rfl, rfl, hpf⟩) (elP k')
        ((rm_hasEnt _ _).mpr ⟨a0, k', rfl, rfl, hk'⟩)
        ((rm_argTup _ _ _).mpr ⟨f, k', k0, rfl, rfl, rfl, g, hag, htup⟩)
    · obtain ⟨E0, rfl, hE0⟩ := (rm_neg E).mp hE
      have hex : ∀ f : PosT A → A, ∃ a, RA ρ (fnP f) (elP a) := by
        intro f
        obtain ⟨v, hv1, hv2⟩ := htot (fnP f) ((rm_isFn _).mpr rfl)
        obtain ⟨a, rfl⟩ := pt_el ((rm_isEl v).mp hv1)
        exact ⟨a, hv2⟩
      choose g hg using hex
      refine Or.inr (Or.inr (Or.inr ⟨E0, hE0, g, fun a0 f hpf σ hV => ?_⟩))
      have hc := hH (elP a0) (fnP f) (selP σ) ⟨(rm_pf _ _).mpr ⟨a0, f, rfl, rfl, hpf⟩,
        (rm_isSel _).mpr rfl, fun k hk => ?_⟩
      · obtain ⟨E', a', s', h1, h2, h3, hb⟩ := (rm_conc _ _ _).mp hc
        rw [elP_inj h1, elP_inj h2, selP_inj h3]
        exact hb
      · obtain ⟨a1, k0, h1, rfl, hk0⟩ := (rm_hasEnt _ _).mp hk
        rw [← elP_inj h1] at hk0
        rcases hV k0 hk0 with h | ⟨j, hj, hp, hent⟩
        · left
          intro p hp v hv
          obtain ⟨f', k', g', h1', h2', rfl, hag⟩ := (rm_argOf _ _ _).mp hp
          obtain ⟨σ', k'', v', h1'', h2'', rfl, rfl⟩ := (rm_app _ _ _).mp hv
          rw [← fnP_inj h1', ← elP_inj h2'] at hag
          rw [← selP_inj h1'', ← elP_inj h2'']
          rw [h g' hag]
          exact hg g'
        · right
          exact ⟨elP j, (rm_vc2 _ _ _ _ _).mpr ⟨E0, f, k0, σ, j, rfl, rfl, rfl, rfl, rfl, hj, hp,
            hent⟩⟩
  · intro h
    let g₀ : (PosT A → A) → A := fun _ => a₀
    have hfun : ∀ g, ∀ p v v' : memX.Map A, RA (gRel g) p v ∧ RA (gRel g) p v' → v = v' := by
      intro g p v v' ⟨h1, h2⟩
      obtain ⟨f, rfl, rfl⟩ := (RA_gRel g _ _).mp h1
      obtain ⟨f', hf, rfl⟩ := (RA_gRel g _ _).mp h2
      rw [fnP_inj hf]
    have htot : ∀ g, ∀ p : memX.Map A, RelMap meIsFn ![p] →
        ∃ v : memX.Map A, RelMap meIsEl ![v] ∧ RA (gRel g) p v := by
      intro g p hp
      obtain ⟨f, rfl⟩ := pt_fn ((rm_isFn p).mp hp)
      exact ⟨elP (g f), (rm_isEl _).mpr rfl, (RA_gRel g _ _).mpr ⟨f, rfl, rfl⟩⟩
    rcases h with h | h | ⟨k0, hk0, hU⟩ | ⟨E0, hE0, g, hg⟩
    · exact ⟨gRel g₀, hfun g₀, htot g₀, Or.inl ⟨elP a₀, (rm_bad _).mpr (Or.inl h)⟩⟩
    · exact ⟨gRel g₀, hfun g₀, htot g₀, Or.inl ⟨elP a₀, (rm_bad _).mpr (Or.inr h)⟩⟩
    · refine ⟨gRel g₀, hfun g₀, htot g₀, Or.inr (Or.inl ⟨elP k0, (rm_isEl _).mpr rfl,
        (rm_headPos _).mpr ⟨k0, rfl, hk0⟩, fun a F ha k' hk' ht => ?_⟩)⟩
      obtain ⟨a0, f, rfl, rfl, hpf⟩ := (rm_pf _ _).mp ha
      obtain ⟨a1, k1, h1, rfl, hk1⟩ := (rm_hasEnt _ _).mp hk'
      obtain ⟨f', k2, k3, h2, h3, h4, g', hag, htup⟩ := (rm_argTup _ _ _).mp ht
      rw [← elP_inj h1] at hk1
      rw [← fnP_inj h2, ← elP_inj h3] at hag
      rw [← elP_inj h4] at htup
      exact hU a0 f hpf k1 hk1 g' hag htup
    · refine ⟨gRel g, hfun g, htot g, Or.inr (Or.inr ⟨elP E0, (rm_neg _).mpr ⟨E0, rfl, hE0⟩,
        fun a F s ⟨ha, hs, hV⟩ => ?_⟩)⟩
      obtain ⟨a0, f, rfl, rfl, hpf⟩ := (rm_pf _ _).mp ha
      obtain ⟨σ, rfl⟩ := pt_sel ((rm_isSel s).mp hs)
      obtain ⟨b, hb⟩ := hg a0 f hpf σ fun k hk => by
        rcases hV (elP k) ((rm_hasEnt _ _).mpr ⟨a0, k, rfl, rfl, hk⟩) with h' | ⟨j, hj⟩
        · left
          intro p hp
          have := h' (fnP p) ((rm_argOf _ _ _).mpr ⟨f, k, p, rfl, rfl, rfl, hp⟩) (elP (σ k))
            ((rm_app _ _ _).mpr ⟨σ, k, σ k, rfl, rfl, rfl, rfl⟩)
          obtain ⟨f', hf', hv⟩ := (RA_gRel g _ _).mp this
          rw [← fnP_inj hf'] at hv
          exact elP_inj hv
        · right
          obtain ⟨E', f', k', σ', j', h1, h2, h3, h4, rfl, hj', hp, hent⟩ := (rm_vc2 _ _ _ _ _).mp hj
          rw [← elP_inj h1, ← fnP_inj h2, ← elP_inj h3, ← selP_inj h4] at *
          exact ⟨j', hj', hp, hent⟩
      exact (rm_conc _ _ _).mpr ⟨E0, a0, σ, rfl, rfl, rfl, b, hb⟩

end Main

/-- The NP problem over the expanded structures. -/
noncomputable def kProblem : DecisionProblem Proof.ME where
  Holds := fun M _ => SORealize Proof.ME M [bB] kernel true
  iso_invariant := fun e => sorealize_iso e [bB] kernel true

theorem kProblem_mem : kProblem ∈ NP :=
  ⟨[bB], rfl, kernel, fun _ _ _ _ => Iff.rfl⟩

theorem comp_iff {A : Type} [Spec.L.Structure A] [Finite A] :
    (Spec.wellFormed ⊓ Spec.problem)ᶜ A ↔ ¬ WF A ∨ ¬ StructWF A ∨ NoFit A := by
  change ¬ (Spec.wellFormed A ∧ Spec.problem A) ↔ _
  rw [Spec.wellFormed_iff]
  by_cases hW : WF A
  · have hp := problem_iff_struct A hW
    constructor
    · intro h
      by_contra hc
      push Not at hc
      exact h ⟨hW, hp.mpr ⟨hc.2.1, hc.2.2⟩⟩
    · rintro (h | h | h) ⟨-, hq⟩
      · exact h hW
      · exact h (hp.mp hq).1
      · exact (hp.mp hq).2 h
  · exact ⟨fun _ => Or.inl hW, fun _ h => hW h.1⟩

/-- **Membership**: the complement is NP over the exponential expansion. -/
theorem mem : (Spec.wellFormed ⊓ Spec.problem) ∈ coNEXPTIME := by
  show ExpDefinable NP (Spec.wellFormed ⊓ Spec.problem)ᶜ
  refine ⟨memX, kProblem, kProblem_mem, fun A _ _ _ _ => ?_⟩
  rw [comp_iff, ← kernel_iff]
  rfl

end Proof
