import Proof.Interp

/-! # The output of the interpretation is well formed -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

theorem exists_fin1 {X : Type} (P : X → Prop) : (∃ i : Fin 1 → X, P (i 0)) ↔ ∃ x, P x :=
  ⟨fun ⟨i, h⟩ => ⟨i 0, h⟩, fun ⟨x, h⟩ => ⟨fun _ => x, h⟩⟩

/-- An entry has an owner. -/
theorem exists_trans {x : Out A} {o σ c σ'} (h : tg x = .tr o σ c σ') :
    ∃ a, RelMap Language.ccTrans ![x, a] :=
  ⟨owner o x (ownerC_of_tr h), (trans_iff _ _).mpr ⟨o, σ, c, σ', h, rfl, rfl⟩⟩

theorem out_wfKinds : Out A ⊨ Spec.wfKinds := by
  simp only [Spec.wfKinds, Sentence.Realize, Formula.realize_iAlls, Fin.forall_fin_succ_pi,
    Fin.forall_fin_zero_pi, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_sup,
    Formula.realize_iExs, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, exists_fin1]
  intro x
  simp only [aut_iff, pos_iff, trans_iff, init_iff, final_iff]
  rcases hx : tg x with o | σ | i | _ | ⟨o, σ, c, σ'⟩ | ⟨o, σ⟩ | ⟨o, σ⟩
  · exact Or.inl ⟨o, rfl⟩
  · exact Or.inr (Or.inl trivial)
  · exact Or.inr (Or.inl trivial)
  · exact Or.inr (Or.inl trivial)
  · exact Or.inr (Or.inr (Or.inl ⟨fun _ => owner o x (ownerC_of_tr hx), o, σ, c, σ', rfl, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨fun _ => owner o x (ownerC_of_ini hx), o, σ, rfl, rfl, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨fun _ => owner o x (ownerC_of_fin hx), o, σ, rfl, rfl, rfl⟩)))

theorem out_wfDisjoint : Out A ⊨ Spec.wfDisjoint := by
  simp only [Spec.wfDisjoint, Sentence.Realize, Formula.realize_iAlls, Fin.forall_fin_succ_pi,
    Fin.forall_fin_zero_pi, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_sup,
    Formula.realize_inf, Formula.realize_imp, Formula.realize_not,
    Formula.realize_iExs, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, exists_fin1]
  intro x a b
  simp only [aut_iff, pos_iff, trans_iff, init_iff, final_iff, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_zero]
  rcases hx : tg x with o | σ | i | _ | ⟨o, σ, c, σ'⟩ | ⟨o, σ⟩ | ⟨o, σ⟩ <;> simp [IsPosTag]

theorem out_wfOwner : Out A ⊨ Spec.wfOwner := by
  simp only [Spec.wfOwner, Sentence.Realize, Formula.realize_iAlls, Fin.forall_fin_succ_pi,
    Fin.forall_fin_zero_pi, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_sup,
    Formula.realize_inf, Formula.realize_imp, Formula.realize_not, Formula.realize_equal,
    Formula.realize_iExs, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, exists_fin1]
  intro x a b
  simp only [aut_iff, pos_iff, trans_iff, init_iff, final_iff, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨o, -, -, -, -, h, -⟩; exact ⟨o, h⟩
  · rintro ⟨o, -, -, h, -⟩; exact ⟨o, h⟩
  · rintro ⟨o, -, -, h, -⟩; exact ⟨o, h⟩
  · rintro ⟨⟨o, σ, c, σ', hx, ha, h0⟩, ⟨o', σ₁, c₁, σ₁', hx', hb, h0'⟩⟩
    rw [hx] at hx'
    cases hx'
    exact aut_ext ha hb (h0.symm.trans h0')
  · rintro ⟨⟨o, σ, hx, ha, h0⟩, ⟨o', σ₁, hx', hb, h0'⟩⟩
    rw [hx] at hx'
    cases hx'
    exact aut_ext ha hb (h0.symm.trans h0')
  · rintro ⟨⟨o, σ, hx, ha, h0⟩, ⟨o', σ₁, hx', hb, h0'⟩⟩
    rw [hx] at hx'
    cases hx'
    exact aut_ext ha hb (h0.symm.trans h0')

/-- The automaton for `K`. -/
noncomputable def autK : Out A := mkAut .K (m0 A) (by simp [ownerC, amin_iff])

theorem tg_autK : tg (autK (A := A)) = .aut .K := rfl

theorem out_wfK : Out A ⊨ Spec.wfK := by
  rw [Spec.realize_wfK]
  simp only [Spec.CCIsK, Spec.CCAut, isK_iff, aut_iff]
  refine ⟨⟨autK, rfl⟩, fun x y => ⟨fun h => ⟨_, h⟩, fun ⟨hx, hy⟩ => aut_ext hx hy ?_⟩⟩
  have h1 := (coords_aut hx).1
  have h2 := (coords_aut hy).1
  simp only [ownerC, Cond.eval_amin, amin_iff] at h1 h2
  rw [h1, h2]

theorem keyLe_total (k k' : ℕ × A × A) : KeyLe k k' ∨ KeyLe k' k := le_total _ _

theorem keyLe_trans {k k' k'' : ℕ × A × A} (h : KeyLe k k') (h' : KeyLe k' k'') : KeyLe k k'' :=
  le_trans (α := Lex (ℕ × Lex (A × A))) h h'

theorem keyLe_antisymm {k k' : ℕ × A × A} (h : KeyLe k k') (h' : KeyLe k' k) : k = k' := by
  have := le_antisymm (α := Lex (ℕ × Lex (A × A))) h h'
  simp only [toLex_inj, Prod.mk.injEq] at this
  exact Prod.ext this.1 this.2

theorem out_wfOrder : Out A ⊨ Spec.wfOrder := by
  simp only [Spec.wfOrder, Sentence.Realize, Formula.realize_iAlls, Fin.forall_fin_succ_pi,
    Fin.forall_fin_zero_pi, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_sup,
    Formula.realize_inf, Formula.realize_imp, Formula.realize_not, Formula.realize_equal,
    Formula.realize_iExs, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, exists_fin1]
  intro x y z
  simp only [le_iff, pos_iff, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h, h, le_refl (α := Lex (ℕ × Lex (A × A))) _⟩,
    fun ⟨h1, h2⟩ => ⟨h1.1, h2.2.1, keyLe_trans h1.2.2 h2.2.2⟩,
    fun ⟨h1, h2⟩ => key_inj h1.1 h1.2.1 (keyLe_antisymm h1.2.2 h2.2.2), fun ⟨hx, hy⟩ => ?_⟩
  rcases keyLe_total (key x) (key y) with h | h
  · exact Or.inl ⟨hx, hy, h⟩
  · exact Or.inr ⟨hy, hx, h⟩

theorem out_wfBits : Out A ⊨ Spec.wfBits := by
  simp only [Spec.wfBits, Sentence.Realize, Formula.realize_iAlls, Fin.forall_fin_succ_pi,
    Fin.forall_fin_zero_pi, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_sup,
    Formula.realize_inf, Formula.realize_imp, Formula.realize_not, Formula.realize_equal,
    Formula.realize_iExs, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, exists_fin1]
  intro x p
  simp only [bit_iff, lbit_iff, tbit_iff, pos_iff, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_zero]
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨⟨o, ho⟩, hp⟩ | ⟨σ, hp, -, -, -, ⟨o, c, σ', h⟩ | ⟨o, h⟩ | ⟨o, h⟩⟩)
    · rw [hp, ho]; simp [IsPosTag]
    all_goals exact ⟨hp, by rw [h]; simp [IsPosTag]⟩
  · rintro ⟨o, σ, c, σ', i, hx, hp, -⟩
    obtain ⟨a, ha⟩ := exists_trans hx
    exact ⟨by rw [hp]; trivial, fun _ => a, ha⟩
  · rintro ⟨o, σ, c, σ', hx, hp, -⟩
    obtain ⟨a, ha⟩ := exists_trans hx
    exact ⟨by rw [hp]; trivial, fun _ => a, ha⟩

theorem key_top_max {p : Out A} (hp : IsPosTag (tg p)) (h : KeyLe (key (mkTop (A := A))) (key p)) :
    tg p = .top := by
  rw [keyLe_iff] at h
  rcases hpt : tg p with o | σ | i | _ | ⟨o, σ, c, σ'⟩ | ⟨o, σ⟩ | ⟨o, σ⟩ <;>
    rw [hpt] at hp <;> simp [IsPosTag] at hp
  · have := stIdx_lt σ
    simp [key, mkTop, hpt, tg] at h
    omega
  · have := i.isLt
    simp [key, mkTop, hpt, tg] at h
    omega

theorem out_wfWidth : Out A ⊨ Spec.wfWidth := by
  simp only [Spec.wfWidth, Sentence.Realize, Formula.realize_iAlls, Fin.forall_fin_succ_pi,
    Fin.forall_fin_zero_pi, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_sup,
    Formula.realize_inf, Formula.realize_imp, Formula.realize_not, Formula.realize_equal,
    Formula.realize_iExs, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, exists_fin1]
  simp only [bit_iff, lbit_iff, tbit_iff, pos_iff, le_iff, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_zero]
  refine ⟨⟨fun _ => mkTop, trivial⟩, fun p ⟨hp, hmax⟩ =>
    Or.inr ⟨fun _ => autK, Or.inl (Or.inl ⟨⟨_, rfl⟩, ?_⟩)⟩⟩
  exact key_top_max hp (hmax mkTop trivial).2.2

theorem out_wf (q : Problem.Param) : Out A ⊨ Spec.wfSentence q := by
  simp only [Spec.wfSentence, Sentence.Realize, Formula.realize_inf]
  exact ⟨out_wfKinds, out_wfDisjoint, out_wfOwner, out_wfK, out_wfOrder, out_wfBits, out_wfWidth⟩

end Proof
