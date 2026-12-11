import Proof.MemSyntax

/-!
# Membership in NP

The `Σ₁` definition of the well-formed yes-instances: one existential block
(`RepairProof.memBlock`) and a first-order kernel (`RepairProof.kernel`), the
well-formedness sentence conjoined with the clauses of `RepairProof.MemSyntax`.
-/

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity Spec

set_option linter.style.longLine false
set_option autoImplicit false

namespace RepairProof

/-- The first-order kernel. -/
noncomputable def kernel : memLang.Sentence :=
  (LHom.sumInl : Spec.L →ᴸ memLang).onSentence wfSentence ⊓
    (linC ⊓ (emb1C ⊓ (emb2C ⊓ (posnC ⊓ (mul2C ⊓ (mul3C ⊓ (sumC ⊓ (nnC ⊓ (thrC ⊓ (symC ⊓
      (triC ⊓ (nsC ⊓ (rep1C ⊓ (rep2C ⊓ satC))))))))))))))

variable {A : Type} [Spec.L.Structure A]

theorem realize_kernel (ρ : memBlock.Assignment A) :
    @Sentence.Realize memLang A (MS ρ) kernel ↔ WF A ∧ KS (guessOf ρ) := by
  have hwf : @Sentence.Realize memLang A (MS ρ)
      ((LHom.sumInl : Spec.L →ᴸ memLang).onSentence wfSentence) ↔ WF A := by
    let := memBlock.structure ρ
    rw [← realize_wfSentence]
    exact LHom.sumInl.realize_onSentence (M := A) wfSentence
  have hinf : ∀ φ ψ : memLang.Sentence, @Sentence.Realize memLang A (MS ρ) (φ ⊓ ψ) ↔
      @Sentence.Realize memLang A (MS ρ) φ ∧ @Sentence.Realize memLang A (MS ρ) ψ :=
    fun φ ψ => @Formula.realize_inf memLang A (MS ρ) Empty φ ψ default
  have hc : ∀ φ : memLang.Sentence, @Sentence.Realize memLang A (MS ρ) φ ↔ RZ ρ φ default :=
    fun _ => Iff.rfl
  rw [kernel]
  simp only [hinf, hwf, hc, rz_linC, rz_emb1C, rz_emb2C, rz_posnC, rz_mul2C, rz_mul3C, rz_sumC,
    rz_nnC, rz_thrC, rz_symC, rz_triC, rz_nsC, rz_rep1C, rz_rep2C, rz_satC]
  rfl

/-- Every guess is read off some assignment. -/
theorem exists_assign (g : Guess A) : ∃ ρ : memBlock.Assignment A, guessOf ρ = g := by
  refine ⟨fun i => match i with
    | .ow => fun xs : Fin 6 → A => g.ow (xs 0, xs 1, xs 2) (xs 3, xs 4, xs 5)
    | .r2 => fun xs : Fin 8 → A => g.r2 (xs 0) (xs 1) (xs 2, xs 3, xs 4) (xs 5, xs 6, xs 7)
    | .c2 => fun xs : Fin 8 → A => g.c2 (xs 0) (xs 1) (xs 2, xs 3, xs 4) (xs 5, xs 6, xs 7)
    | .r3 => fun xs : Fin 9 → A => g.r3 (xs 0) (xs 1) (xs 2) (xs 3, xs 4, xs 5) (xs 6, xs 7, xs 8)
    | .c3 => fun xs : Fin 9 → A => g.c3 (xs 0) (xs 1) (xs 2) (xs 3, xs 4, xs 5) (xs 6, xs 7, xs 8)
    | .s3 => fun xs : Fin 6 → A => g.s3 (xs 0) (xs 1) (xs 2) (xs 3, xs 4, xs 5)
    | .cs => fun xs : Fin 6 → A => g.cs (xs 0) (xs 1) (xs 2) (xs 3, xs 4, xs 5)
    | .f => fun xs : Fin 2 → A => g.f (xs 0) (xs 1)
    | .bij => fun xs : Fin 4 → A => g.bij (xs 0) (xs 1) (xs 2) (xs 3)
    | .dir => fun xs : Fin 1 → A => g.dir (xs 0)
    | .inj => fun xs : Fin 3 → A => g.inj (xs 0) (xs 1) (xs 2), ?_⟩
  cases g
  rfl

/-- **Membership in NP**: the well-formed yes-instances are `Σ₁`-definable. -/
theorem mem_sigma : SigmaSODefinable 1 (Spec.wellFormed ⊓ Spec.problem) := by
  refine ⟨[memBlock], rfl, kernel, ?_⟩
  intro A _ _ _
  change (A ⊨ wfSentence ∧ Spec.Holds A) ↔ ∃ ρ : memBlock.Assignment A, @Sentence.Realize memLang A (MS ρ) kernel
  rw [realize_wfSentence]
  constructor
  · rintro ⟨hwf, hH⟩
    obtain ⟨g, hK⟩ := exists_KS_of_holds hwf hH
    obtain ⟨ρ, rfl⟩ := exists_assign g
    exact ⟨ρ, (realize_kernel ρ).mpr ⟨hwf, hK⟩⟩
  · rintro ⟨ρ, hρ⟩
    obtain ⟨hwf, hK⟩ := (realize_kernel ρ).mp hρ
    exact ⟨hwf, holds_of_KS hwf hK⟩

end RepairProof
