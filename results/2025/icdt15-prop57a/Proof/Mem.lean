import Proof.MemKernel

/-!
# Membership in `Σ₂ᵖ`

The `Σ₂` sentence `∃ S1 S2 R G1 G2 W1 W2. ∀ H1 H2. kernel` defines the well-formed
yes-instances on finite structures.
-/

open Problem FirstOrder Language Structure DescriptiveComplexity Spec

namespace EDMem

variable {A : Type} [Language.editDist.Structure A]

/-- Any well-formed finite structure reads some instance. -/
theorem exists_reads' (B : Type) [Language.editDist.Structure B] [Finite B] (hW : WFProp B) :
    ∃ x, Reads B x := by
  have : Fintype B := Fintype.ofFinite B
  let S := FinPresentation.ofStructure (L := Language.editDist) B
  let g := FinPresentation.equivOfStructure (L := Language.editDist) B
  have hW' : WFProp (Fin S.card) :=
    (wellFormed_iff _).mp ((wellFormed.iso_invariant g).mp ((wellFormed_iff B).mpr hW))
  have hd : decode S = some (⟨⟨dList S EDAns1, dBody S EDAtom1⟩, ⟨dList S EDAns2, dBody S EDAtom2⟩,
      (Finset.univ.filter fun b : Fin S.card => EDBnd b).card⟩) := by
    simp only [decode, hW', ite_true]
  obtain ⟨-, hr⟩ := reads_decode (S := S) (by rw [hd]; rfl)
  exact ⟨_, reads_equiv g.symm hr⟩

theorem isYes_iff_struct [Fintype A] (hW : WFProp A) {x : Instance} (hx : Reads A x) :
    IsYes x ↔ StructYes A := by
  obtain ⟨ν₁, ν₂, τ, h1, h2, h3, hq1, hq2, -⟩ := id hx
  unfold IsYes StructYes
  rw [wellFormed_iff_WFc hW h1 h2 h3 hq1 hq2]
  constructor
  · rintro ⟨hWc, hed⟩
    exact ⟨hWc, (editDist_iff hW hWc hx).mp hed⟩
  · rintro ⟨hWc, h⟩
    exact ⟨hWc, (editDist_iff hW hWc hx).mpr h⟩

/-- The assignment of the existential block. -/
def assign1 (S1 S2 : A → Prop) (R G1 G2 W1 W2 : A → A → Prop) : B1.Assignment A :=
  fun (i : Ix1) => match i with
  | .s1 => fun w => S1 (w ⟨0, by simp [B1, ar1]⟩)
  | .s2 => fun w => S2 (w ⟨0, by simp [B1, ar1]⟩)
  | .r => fun w => R (w ⟨0, by simp [B1, ar1]⟩) (w ⟨1, by simp [B1, ar1]⟩)
  | .g1 => fun w => G1 (w ⟨0, by simp [B1, ar1]⟩) (w ⟨1, by simp [B1, ar1]⟩)
  | .g2 => fun w => G2 (w ⟨0, by simp [B1, ar1]⟩) (w ⟨1, by simp [B1, ar1]⟩)
  | .w1 => fun w => W1 (w ⟨0, by simp [B1, ar1]⟩) (w ⟨1, by simp [B1, ar1]⟩)
  | .w2 => fun w => W2 (w ⟨0, by simp [B1, ar1]⟩) (w ⟨1, by simp [B1, ar1]⟩)

/-- The assignment of the universal block. -/
def assign2 (H1 H2 : A → A → Prop) : B2.Assignment A :=
  fun (i : Ix2) => match i with
  | .h1 => fun w => H1 (w ⟨0, by simp [B2]⟩) (w ⟨1, by simp [B2]⟩)
  | .h2 => fun w => H2 (w ⟨0, by simp [B2]⟩) (w ⟨1, by simp [B2]⟩)

/-- **Membership in `Σ₂ᵖ`.** -/
theorem mem_sigma2 : (wellFormed ⊓ problem) ∈ SigmaP 2 := by
  show SigmaSODefinable 2 (wellFormed ⊓ problem)
  refine ⟨[B1, B2], rfl, kernel, fun A _ _ _ => ?_⟩
  have : Fintype A := Fintype.ofFinite A
  rw [DecisionProblem.min_holds, wellFormed_iff]
  show _ ↔ ∃ ρ1 : B1.Assignment A, ∀ ρ2 : B2.Assignment A,
    @Sentence.Realize KL A (kStr ρ1 ρ2) kernel
  simp only [realize_kernel]
  constructor
  · rintro ⟨hW, x, hx, hy⟩
    obtain ⟨hWc, S1, S2, R, G1, G2, W1, W2, hcert, hcore⟩ := (isYes_iff_struct hW hx).mp hy
    refine ⟨assign1 S1 S2 R G1 G2 W1 W2, fun ρ2 => ⟨hW, hWc, hcert, ?_⟩⟩
    exact hcore _ _
  · rintro ⟨ρ1, hρ1⟩
    obtain ⟨hW, hWc, hcert, -⟩ := hρ1 (fun _ _ => False)
    obtain ⟨x, hx⟩ := exists_reads' A hW
    refine ⟨hW, x, hx, (isYes_iff_struct hW hx).mpr ⟨hWc, _, _, _, _, _, _, _, hcert, ?_⟩⟩
    intro H1 H2
    exact (hρ1 (assign2 H1 H2)).2.2.2

end EDMem
