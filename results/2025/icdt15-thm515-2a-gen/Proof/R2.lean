import Proof.R2Holds

/-!
# Reduction 2: PHP reduces to the complement of the problem
-/

set_option linter.unusedSectionVars false

namespace Gen

open FirstOrder Language Structure DescriptiveComplexity Spec
open Classical

section

variable {A : Type} [Language.php.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

local notation "M2" => interp2.Map A

theorem wfs2 : WFs (toM2 (A := A) (cst .q)) := by
  refine ⟨fun p hp => by rw [tupSet2] at hp; exact absurd hp (Finset.notMem_empty p),
    fun p hp => by rw [tupSet2] at hp; exact absurd hp (Finset.notMem_empty p), ?_,
    fun e _ => by rw [tupSet2, tupSet2]⟩
  intro f e g e' _ hf _ hg hs
  have hf' := (sFactOf_iff (f : O2 A) (e : O2 A)).mp hf
  have hg' := (sFactOf_iff (g : O2 A) (e' : O2 A)).mp hg
  have hff := T2.isFact_of_exOf hf'.2.2.1
  have hgf := T2.isFact_of_exOf hg'.2.2.1
  rw [show f = toM2 (f : O2 A) from rfl, show g = toM2 (g : O2 A) from rfl] at hs ⊢
  rw [symN_fact hf'.1 hff, symN_fact hg'.1 hgf, nm_ne_inj] at hs
  rw [argSet_eq_iff hf'.1 hff hg'.1 hgf]
  exact bin_eq_of_sym hf'.1 hff hg'.1 hgf hs

theorem condAs2 : CondAs (toM2 (A := A) (cst .q)) := fun p hp => by
  rw [tupSet2] at hp; exact absurd hp (Finset.notMem_empty p)

theorem correct2 : PHP A ↔ ¬ (Spec.wellFormed (interp2.Map A) ∧ Spec.Holds (interp2.Map A)) := by
  have hwf : Spec.wellFormed (interp2.Map A) := realize_wfSentence.mpr wf2
  rw [holds_iff wf2' ((sQry_iff _).mpr rfl)]
  constructor
  · rintro hp ⟨-, -, -, hN⟩
    obtain ⟨h, hh⟩ := phs_of_php hp
    exact hN _ ((sNegEx_iff _).mpr rfl) ⟨h, hh⟩
  · intro hno
    by_contra hp
    apply hno
    refine ⟨hwf, wfs2, condAs2, fun e he ⟨h, hh⟩ => ?_⟩
    rw [(sNegEx_iff e).mp he] at hh
    exact hp (php_of_phs h hh)

end

/-- **Reduction 2**: PHP reduces to the complement of the problem. -/
noncomputable def php_reduction : PHP ≤ᶠᵒ[≤] (Spec.wellFormed ⊓ Spec.problem)ᶜ where
  Tag := T2
  dim := 3
  toInterpretation := interp2
  correct := fun A _ _ _ _ => by
    letI := Fintype.ofFinite A
    change PHP A ↔ ¬ (Spec.wellFormed (interp2.Map A) ∧ Spec.Holds (interp2.Map A))
    exact correct2

end Gen
