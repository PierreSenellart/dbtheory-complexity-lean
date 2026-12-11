import Proof.Cert
import DescriptiveComplexity.Block
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Decoding

/-!
# Schedulability is in NP

The paper: "Schedulability is straightforwardly in NP, because, if for T and k a schedule
s exists with span(s) ≤ k, then s trivially serves as polynomial-sized witness."

Here NP is `Σ₁` second-order definability. The witness is the relational certificate of
`Spec.Frame.holds_iff_cert`: a strict linear order `lt` of the bound set, a map `tm` from
operations to bound elements (the schedule `s`), and a strict linear order `sl` of the
operations (the serial schedule).
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-- The existential block: the certificate of a conflict-serializable schedule. -/
fo_block schedBlock over Spec.L sc into schedSOLang with ks where
  /-- A strict linear order of the bound set. -/
  lt : 2
  /-- The time of each operation, as an element of the bound set. -/
  tm : 2
  /-- The serial order of the operations. -/
  sl : 2

/-- Formula builder: two elements are attached to a common transaction. -/
noncomputable def sameTxnF {α : Type} (x y : α) : schedSOLang.Formula α :=
  fo%[x, y] ∃ t, ksInTxnSym(x, t) ∧ ksInTxnSym(y, t)

/-- Formula builder: two elements have the same bits. -/
noncomputable def sameObjF {α : Type} (x y : α) : schedSOLang.Formula α :=
  fo%[x, y] ∀ b, ksBitSym(x, b) ↔ ksBitSym(y, b)

/-- Formula builder: two operations conflict. -/
noncomputable def conflictF {α : Type} (x y : α) : schedSOLang.Formula α :=
  fo%[x, y] ksOpSym(x) ∧ ksOpSym(y) ∧ ¬ sameTxnF⟨x, y⟩ ∧ sameObjF⟨x, y⟩ ∧
    (ksWriteSym(x) ∨ ksWriteSym(y))

/-- Kernel clause 0. -/
noncomputable def schedC0 : schedSOLang.Sentence :=
  fo% ∀ x y, ksOpSym(x) → ksOpSym(y) → ¬ x ≐ y → sameTxnF⟨x, y⟩ →
      (ksWriteSym(x) ↔ ksWriteSym(y)) → ¬ sameObjF⟨x, y⟩

/-- Kernel clause 1. -/
noncomputable def schedC1 : schedSOLang.Sentence :=
  fo% ∀ c d, ksLtSym(c, d) → ksBoundSym(c) ∧ ksBoundSym(d)

/-- Kernel clause 2. -/
noncomputable def schedC2 : schedSOLang.Sentence :=
  fo% ∀ c, ¬ ksLtSym(c, c)

/-- Kernel clause 3. -/
noncomputable def schedC3 : schedSOLang.Sentence :=
  fo% ∀ c d e, ksLtSym(c, d) → ksLtSym(d, e) → ksLtSym(c, e)

/-- Kernel clause 4. -/
noncomputable def schedC4 : schedSOLang.Sentence :=
  fo% ∀ c d, ksBoundSym(c) → ksBoundSym(d) → ¬ c ≐ d → ksLtSym(c, d) ∨ ksLtSym(d, c)

/-- Kernel clause 5. -/
noncomputable def schedC5 : schedSOLang.Sentence :=
  fo% ∀ x, ksOpSym(x) → ∃ c, ksBoundSym(c) ∧ ksTmSym(x, c)

/-- Kernel clause 6. -/
noncomputable def schedC6 : schedSOLang.Sentence :=
  fo% ∀ x c d, ksTmSym(x, c) → ksTmSym(x, d) → c ≐ d

/-- Kernel clause 7. -/
noncomputable def schedC7 : schedSOLang.Sentence :=
  fo% ∀ x y c d, ksOpSym(x) → ksOpSym(y) → ksPrecSym(x, y) → ksTmSym(x, c) →
      ksTmSym(y, d) → ksLtSym(c, d)

/-- Kernel clause 8. -/
noncomputable def schedC8 : schedSOLang.Sentence :=
  fo% ∀ x y c d, conflictF⟨x, y⟩ → ksTmSym(x, c) → ksTmSym(y, d) → ¬ c ≐ d

/-- Kernel clause 9. -/
noncomputable def schedC9 : schedSOLang.Sentence :=
  fo% ∀ x y, ksSlSym(x, y) → ksOpSym(x) ∧ ksOpSym(y)

/-- Kernel clause 10. -/
noncomputable def schedC10 : schedSOLang.Sentence :=
  fo% ∀ x, ¬ ksSlSym(x, x)

/-- Kernel clause 11. -/
noncomputable def schedC11 : schedSOLang.Sentence :=
  fo% ∀ x y z, ksSlSym(x, y) → ksSlSym(y, z) → ksSlSym(x, z)

/-- Kernel clause 12. -/
noncomputable def schedC12 : schedSOLang.Sentence :=
  fo% ∀ x y, ksOpSym(x) → ksOpSym(y) → ¬ x ≐ y → ksSlSym(x, y) ∨ ksSlSym(y, x)

/-- Kernel clause 13. -/
noncomputable def schedC13 : schedSOLang.Sentence :=
  fo% ∀ x y, ksOpSym(x) → ksOpSym(y) → ksPrecSym(x, y) → ksSlSym(x, y)

/-- Kernel clause 14. -/
noncomputable def schedC14 : schedSOLang.Sentence :=
  fo% ∀ x x' y, ksOpSym(x) → ksOpSym(x') → ksOpSym(y) → sameTxnF⟨x, x'⟩ → ¬ x ≐ x' →
      ¬ sameTxnF⟨y, x⟩ → ¬ (ksSlSym(x, y) ∧ ksSlSym(y, x'))

/-- Kernel clause 15. -/
noncomputable def schedC15 : schedSOLang.Sentence :=
  fo% ∀ x y c d, conflictF⟨x, y⟩ → ksTmSym(x, c) → ksTmSym(y, d) →
      (ksLtSym(c, d) ↔ ksSlSym(x, y))

/-- The first-order kernel. -/
noncomputable def schedKernel : schedSOLang.Sentence :=
  schedC0 ⊓ (schedC1 ⊓ (schedC2 ⊓ (schedC3 ⊓ (schedC4 ⊓ (schedC5 ⊓ (schedC6 ⊓ (schedC7 ⊓ (schedC8 ⊓ (schedC9 ⊓ (schedC10 ⊓ (schedC11 ⊓ (schedC12 ⊓ (schedC13 ⊓ (schedC14 ⊓ (schedC15)))))))))))))))

section Realize

variable {M : Type} [Spec.L.Structure M] (ρ : schedBlock.Assignment M)

theorem realize_schedKernel :
    @Sentence.Realize schedSOLang M (@sumStructure _ _ M _ (schedBlock.structure ρ))
        schedKernel ↔
      (structFrame M).RWOnce ∧
        (structFrame M).Cert SCBound (fun c d => ρ .lt ![c, d]) (fun c d => ρ .tm ![c, d])
          (fun c d => ρ .sl ![c, d]) := by
  let := schedBlock.structure ρ
  simp only [schedKernel, schedC0, schedC1, schedC2, schedC3, schedC4, schedC5, schedC6,
    schedC7, schedC8, schedC9, schedC10, schedC11, schedC12, schedC13, schedC14, schedC15, sameTxnF, sameObjF, conflictF, Sentence.Realize, Formula.realize_inf,
    Formula.realize_sup, Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp,
    Formula.realize_not, Formula.realize_iff, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Language.relMap_sumInl]
  exact Iff.rfl

end Realize

/-- Schedulability on structures is `Σ₁`-definable. -/
theorem problem_sigmaSODefinable : SigmaSODefinable 1 problem := by
  refine ⟨[schedBlock], rfl, schedKernel, ?_⟩
  intro M _ _ _
  change (structFrame M).Holds ↔ ∃ ρ : schedBlock.Assignment M,
    @Sentence.Realize schedSOLang M (@sumStructure _ _ M _ (schedBlock.structure ρ)) schedKernel
  rw [Frame.holds_iff_cert SCBound rfl]
  constructor
  · rintro ⟨hrw, Lt, Tm, Sl, h⟩
    refine ⟨fun i => match i with
      | .lt => fun w : Fin 2 → M => Lt (w 0) (w 1)
      | .tm => fun w : Fin 2 → M => Tm (w 0) (w 1)
      | .sl => fun w : Fin 2 → M => Sl (w 0) (w 1), ?_⟩
    exact (realize_schedKernel _).2 ⟨hrw, h⟩
  · rintro ⟨ρ, hρ⟩
    obtain ⟨hrw, h⟩ := (realize_schedKernel ρ).1 hρ
    exact ⟨hrw, _, _, _, h⟩

/-- Schedulability, on well-formed structures, is in NP. -/
theorem wf_problem_mem_NP : (wellFormed ⊓ problem) ∈ NP :=
  problem_sigmaSODefinable.inf_ofSentence wfSentence

end Spec
