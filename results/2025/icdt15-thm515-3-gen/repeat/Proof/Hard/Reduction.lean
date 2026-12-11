import Proof.Hard.Prog

/-!
# `Π₂ᵖ`-hardness of `⪯^edit-dist`-generalization-verification
-/

set_option linter.unusedSimpArgs false

namespace Hard

open FirstOrder Language Structure DescriptiveComplexity StrProg StrProg.Prog

theorem lvl_emits {n D : ℕ} (ts : List Spec.Tok) : LvlOK D (emits (n := n) ts) ↔ n ≤ D := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [emits, LvlOK, ih, and_self]

theorem lvl_prog : LvlOK 8 prog := by
  simp [LvlOK, prog, qBlock, posBlock, mainBlock, forceBlock, candBlock, seqs, forClsT, forCls,
    qAtom, atom2, num, dU2, dU3, dCat, dConst, dVar, emits, pathCls, pathCls1, edgeP, dBefore,
    dAll, nKBody, nEBody, nAtom, allowedP, forceP, mfP, lvl_emits]

end Hard

namespace Hard

open FirstOrder Language Structure DescriptiveComplexity StrProg StrProg.Prog

variable {A : Type} [L0.Structure A] [LinearOrder A]

theorem qbfPi_iff [Fintype A] [Nonempty A] : (QBFPi 2) A ↔ (qdata A).Sat := by
  change altQuant A 2 (fun νs => QbfMatrix true νs) false ↔ _
  simp only [altQuant, QData.Sat, QData.cnf, QData.val, qdata, QbfMatrix, CnfSatWith,
    Bool.false_eq_true, if_false, qbfVal, Fin.exists_fin_two]
  refine forall_congr' fun ν0 => exists_congr fun ν1 => ?_
  refine forall_congr' fun c => imp_congr_right fun _ => exists_congr fun x => ?_
  simp [Fin.cons_zero, Fin.cons_one]

/-- The reduction from `QBF∀₂`. -/
noncomputable def red : (QBFPi 2) ≤ʳᶠᵒ[≤] (Spec.wellFormed ⊓ Spec.problem) where
  Tag := Fin (size prog)
  dim := 8 + 1
  toRelInterpretation := interp prog 8
  dom_nonempty := fun A _ _ _ _ => by
    letI := Fintype.ofFinite A
    have hlen : 0 < (eval (sorted A) prog Fin.elim0).length := by
      rw [eval_prog]; simp [Spec.serialize, Spec.toBlocks, Spec.blocksToks, Spec.blockToks]
    obtain ⟨⟨t, w⟩, h⟩ := (equivFin (A := A) lvl_prog).symm ⟨0, hlen⟩
    exact ⟨t, w, h⟩
  correct := fun A _ _ _ _ => by
    letI := Fintype.ofFinite A
    have e := isoEnc (A := A) lvl_prog (qdata A).inst eval_prog
    rw [(Spec.wellFormed ⊓ Spec.problem).iso_invariant e, ← Spec.faithful, QData.isYes_iff qdata_good,
      qbfPi_iff]

theorem hard : DescriptiveComplexity.ComplexityClass.Hard (DescriptiveComplexity.PiP 2)
    (Spec.wellFormed ⊓ Spec.problem) :=
  (PiP 2).hard_of_relOrderedReduction red (QBFPi_complete 1).2

end Hard
