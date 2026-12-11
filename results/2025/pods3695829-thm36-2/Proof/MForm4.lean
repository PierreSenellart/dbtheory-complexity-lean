import Proof.MForm3

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Mem

variable {q : Param}

section Builders

variable {γ : Type}

abbrev Yv : Fin (NN q) → γ ⊕ Fin (NN q) := fun k => Sum.inr k

noncomputable def popF (σ : Prog q) (v : Fin (NN q) → γ) : (L2 q).Formula γ :=
  frUpdF (frRhsPop σ v) ⊓ (ancUpdF (ancRhsPop σ v) ⊓ cntUpdF (fun p => cntCur p))

noncomputable def pushF (σ : Prog q) (j : ℕ) (v : Fin (NN q) → γ) (a : RAtom)
    (ha : a ∈ σ.1.atoms) : (L2 q).Formula γ :=
  Formula.iSup fun σ' : Prog q => Formula.iExs (Fin (NN q))
    (factEqF σ' Yv σ (lft v) a ha ⊓ (inBaseF σ (lft v) a ha ⊓ (notOnPathF σ (lft v) a ha ⊓
      (frUpdF (frRhsPush σ j (lft v) σ' Yv) ⊓ (ancUpdF (ancRhsPush σ' Yv) ⊓
        cntUpdF (fun p => cntCur p))))))

noncomputable def leafF (σ : Prog q) (j : ℕ) (v : Fin (NN q) → γ) (a : RAtom)
    (ha : a ∈ σ.1.atoms) : (L2 q).Formula γ :=
  dbAtF σ v a ha ⊓ (bagAtF σ v a ha ⊓ (inBaseF σ v a ha ⊓
    (Formula.iExs (Fin 1) (posF2 (Sum.inr 0) ⊓ cntAtF σ (lft v) a ha (Sum.inr 0)) ⊓
      (frUpdF (frRhsLeaf σ j v) ⊓ (ancUpdF (fun σ1 σ2 => ancCur σ1 σ2) ⊓
        cntUpdF (cntRhsLeaf σ v a ha))))))

theorem body_mem (σ : Prog q) {j : ℕ} (hj : j < σ.1.body.length) : σ.1.body[j] ∈ σ.1.atoms :=
  List.mem_cons_of_mem _ (List.getElem_mem hj)

noncomputable def caseF (σ : Prog q) (j : Fin (σ.1.body.length + 1)) (v : Fin (NN q) → γ) :
    (L2 q).Formula γ :=
  if j.val = σ.1.body.length then popF σ v
  else if hj : j.val < σ.1.body.length then
    (if IsIdb q (σ.1.body[j.val]).pred then pushF σ j.val v _ (body_mem σ hj)
     else leafF σ j.val v _ (body_mem σ hj))
  else ⊥

/-- **The transition sentence.** -/
noncomputable def stepS (q : Param) : (L2 q).Sentence :=
  Formula.iSup fun σ : Prog q => Formula.iSup fun j : Fin (σ.1.body.length + 1) =>
    Formula.iExs (Fin (NN q))
      (atF (sCur (.inl ⟨σ, j⟩)) (Yv : Fin (NN q) → Empty ⊕ Fin (NN q)) ⊓ (topF σ Yv ⊓ caseF σ j Yv))

end Builders

variable {A : Type} [(L q).Structure A] [LinearOrder A] [Inhabited A]
variable {ρ ρ' : MSt q A} {γ : Type} {w : γ → A}

theorem R2_popF (σ : Prog q) (v : Fin (NN q) → γ) :
    R2 ρ ρ' (popF σ v) w ↔ PopR ρ ρ' σ (w ∘ v) := by
  simp only [popF, R2_inf, R2_frUpdF, R2_frRhsPop, R2_ancUpdF, R2_ancRhsPop, R2_cntUpdF,
    R2_cntCur, PopR]

theorem R2_pushF (σ : Prog q) (j : ℕ) (v : Fin (NN q) → γ) (a : RAtom) (ha : a ∈ σ.1.atoms) :
    R2 ρ ρ' (pushF σ j v a ha) w ↔ PushR ρ ρ' σ j (w ∘ v) a := by
  simp only [pushF, R2_iSup, R2_iExs, R2_inf, R2_factEqF, R2_inBaseF, R2_notOnPathF, R2_frUpdF,
    R2_frRhsPush, R2_ancUpdF, R2_ancRhsPush, R2_cntUpdF, R2_cntCur, lft_comp, PushR]
  rfl

theorem R2_leafF (σ : Prog q) (j : ℕ) (v : Fin (NN q) → γ) (a : RAtom) (ha : a ∈ σ.1.atoms) :
    R2 ρ ρ' (leafF σ j v a ha) w ↔ LeafR ρ ρ' σ j (w ∘ v) a := by
  simp only [leafF, R2_inf, R2_dbAtF, R2_bagAtF, R2_inBaseF, R2_iExs, R2_posF2, R2_cntAtF,
    lft_comp, R2_frUpdF, R2_frRhsLeaf, R2_ancUpdF, R2_ancCur, R2_cntUpdF, R2_cntRhsLeaf, LeafR,
    Sum.elim_inr]
  constructor
  · rintro ⟨h1, h2, h3, ⟨i, hi⟩, h5, h6, h7⟩
    exact ⟨h1, h2, h3, ⟨i 0, hi⟩, h5, h6, h7⟩
  · rintro ⟨h1, h2, h3, ⟨x, hx⟩, h5, h6, h7⟩
    exact ⟨h1, h2, h3, ⟨fun _ => x, hx⟩, h5, h6, h7⟩

theorem R2_caseF (σ : Prog q) (j : Fin (σ.1.body.length + 1)) (v : Fin (NN q) → γ) :
    R2 ρ ρ' (caseF σ j v) w ↔
      ((j.val = σ.1.body.length ∧ PopR ρ ρ' σ (w ∘ v)) ∨
       (∃ hj : j.val < σ.1.body.length,
         (IsIdb q (σ.1.body[j.val]).pred ∧ PushR ρ ρ' σ j.val (w ∘ v) (σ.1.body[j.val])) ∨
         (¬ IsIdb q (σ.1.body[j.val]).pred ∧ LeafR ρ ρ' σ j.val (w ∘ v) (σ.1.body[j.val])))) := by
  unfold caseF
  by_cases h1 : j.val = σ.1.body.length
  · rw [if_pos h1, R2_popF]
    constructor
    · intro h; exact Or.inl ⟨h1, h⟩
    · rintro (⟨-, h⟩ | ⟨hj, -⟩)
      · exact h
      · omega
  · rw [if_neg h1]
    by_cases h2 : j.val < σ.1.body.length
    · rw [dif_pos h2]
      by_cases h3 : IsIdb q (σ.1.body[j.val]).pred
      · rw [if_pos h3, R2_pushF]
        constructor
        · intro h; exact Or.inr ⟨h2, Or.inl ⟨h3, h⟩⟩
        · rintro (⟨h, _⟩ | ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩)
          · exact absurd h h1
          · exact h
          · exact absurd h3 h
      · rw [if_neg h3, R2_leafF]
        constructor
        · intro h; exact Or.inr ⟨h2, Or.inr ⟨h3, h⟩⟩
        · rintro (⟨h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩)
          · exact absurd h h1
          · exact absurd h h3
          · exact h
    · rw [dif_neg h2, R2_bot]
      constructor
      · intro h; exact h.elim
      · rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact h1 h
        · exact h2 h

/-- **The transition sentence realizes the relational step.** -/
theorem R2_stepS (w0 : Empty → A) : R2 ρ ρ' (stepS q) w0 ↔ RStep ρ ρ' := by
  simp only [stepS, R2_iSup, R2_iExs, R2_inf, R2_frCur, R2_topF, R2_caseF, RStep]
  constructor
  · rintro ⟨σ, j, y, h1, h2, h3⟩
    exact ⟨σ, j, y, h1, h2, h3⟩
  · rintro ⟨σ, j, y, h1, h2, h3⟩
    exact ⟨σ, j, y, h1, h2, h3⟩

end Mem
