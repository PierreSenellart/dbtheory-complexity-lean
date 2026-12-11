import Proof.Final

/-!
# Well-formedness of the interpreted structure, and the reduction from SAT
-/

namespace Proof

open Problem Classical FirstOrder Language Structure DescriptiveComplexity.SatOcc

variable {P : Param} {A : Type} [Language.sat.Structure A] [LinearOrder A] [Finite A]
  [Nonempty A]

omit [Finite A] [Nonempty A] in
theorem argBitF_eq_bot {t t' t'' : TagP P} (h : ¬ ∃ n, t' = .cnt n ∧ (n : ℕ) < arOf P t) :
    argBitF P t t' t'' = ⊥ := by
  cases t <;> cases t' <;> cases t'' <;> simp only [argBitF]
  · rw [if_neg]
    rintro ⟨hn, -⟩
    exact h ⟨_, rfl, hn⟩
  · rw [dif_neg]
    intro hn
    exact h ⟨_, rfl, hn⟩

theorem argBit_arg (x i p : XM P A) (hb : RelMap (Spec.sArgBit P) ![x, i, p]) :
    ∃ n, i.1.1 = .cnt n ∧ (n : ℕ) < arOf P x.1.1 := by
  by_contra hn
  rw [relMap_argBit] at hb
  rw [argBitF_eq_bot hn] at hb
  exact hb

theorem relOf_le_bound (t : TagP P) : relOf P t ≤ Spec.bound P := by
  cases t with
  | cnt _ => exact (rel_lt_bound P _).le
  | fct h _ => exact (rel_lt_bound P h).le
  | val _ => exact Nat.zero_le _

theorem cnt_down {x y : XM P A} {n : Fin (NC P)} (hx : x.1.1 = .cnt n) (hle : y ≤ x) :
    ∃ n' : Fin (NC P), y.1.1 = .cnt n' ∧ (n' : ℕ) ≤ n := by
  have h1 : tagRank y.1.1 ≤ (n : ℕ) := by
    have := tagRank_le_of_le P A hle
    rwa [hx] at this
  obtain ⟨n', hn', hlt⟩ := (lt_NC_iff y.1.1 (i := (n : ℕ) + 1) n.isLt).mp (by omega)
  exact ⟨n', hn', by omega⟩

theorem wellFormed_XM : Spec.wellFormed P (XM P A) := by
  simp only [Spec.wellFormed, DescriptiveComplexity.DecisionProblem.ofSentence_holds,
    Spec.wfSentence, Spec.wfOrder, Spec.wfShape,
    Spec.wfRelBound, Sentence.Realize, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp, Formula.realize_not,
    Formula.realize_iInf, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_rel,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl, Spec.realize_vec3,
    relMap_le, relMap_fact, relMap_rel, relMap_arg, relMap_annBit]
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> intro i
  · exact le_refl _
  · exact fun h => le_trans h.1 h.2
  · exact fun h => le_antisymm h.1 h.2
  · exact le_total _ _
  · rintro ⟨h1, h2⟩
    rw [isFactTag_iff] at h1 ⊢
    exact lt_of_le_of_lt (tagRank_le_of_le P A h2) h1
  · rintro ⟨⟨n, hn, hlt⟩, hle⟩
    obtain ⟨n', hn', hle'⟩ := cnt_down hn hle
    exact ⟨n', hn', by omega⟩
  · rintro ⟨n, -, hlt⟩
    revert hlt
    cases (i 0).1.1 <;> simp [relOf, IsFactTag]
  · rintro ⟨⟨n, hn, hlt⟩, hle⟩
    obtain ⟨n', hn', hle'⟩ := cnt_down hn hle
    exact ⟨n', hn', by omega⟩
  · rintro ⟨n, -, hlt⟩
    revert hlt
    cases (i 0).1.1 <;> simp [arOf, IsFactTag]
  · exact argBit_arg _ _ _
  · cases (i 0).1.1 <;> simp [IsFctTag, IsFactTag]
  · rintro ⟨k, hdist, hk⟩
    choose idx hidx hlt using hk
    have hR := relOf_le_bound (P := P) (i 0).1.1
    have hinj : Function.Injective idx := by
      intro b b' e
      by_contra hne
      apply hdist ⟨(b, b'), hne⟩
      rw [eq_cElem (hidx b), eq_cElem (hidx b'), e]
    let g : Fin (Spec.bound P + 1) → Fin (Spec.bound P) :=
      fun b => ⟨idx b, lt_of_lt_of_le (hlt b) hR⟩
    have hg : Function.Injective g := by
      intro b b' e
      apply hinj
      apply Fin.ext
      have := congrArg Fin.val e
      simpa [g] using this
    have := Fintype.card_le_of_injective g hg
    simp at this

theorem NC_pos (P : Param) : 0 < NC P := by unfold NC; omega

/-- The reduction from SAT. -/
noncomputable def reduction (P : Param) :
    DescriptiveComplexity.RelOrderedFOReduction DescriptiveComplexity.SAT
      (Spec.wellFormed P ⊓ Spec.problem P) where
  Tag := TagP P
  tagFinite := inferInstance
  dim := 3
  toRelInterpretation := interp P
  dom_nonempty := fun A _ _ _ _ =>
    ⟨.cnt ⟨0, NC_pos P⟩, fun _ => b0 A, (dom_cnt (P := P) ⟨0, NC_pos P⟩ _).mpr rfl⟩
  correct := fun A _ _ _ _ => by
    rw [DescriptiveComplexity.DecisionProblem.min_holds]
    exact ⟨fun h => ⟨wellFormed_XM, problem_iff.mpr h⟩, fun h => problem_iff.mp h.2⟩

end Proof
