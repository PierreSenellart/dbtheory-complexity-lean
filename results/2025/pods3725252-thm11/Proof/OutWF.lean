import Proof.OutSem

/-!
# The output is well-formed exactly on nice inputs
-/

namespace AMProof

open FirstOrder Language Structure DescriptiveComplexity Spec

variable {A : Type} [Language.sat.Structure A] [LinearOrder A]

/-- The `fo%` sentences, read on the output structure. -/
local macro "out_simp" : tactic => `(tactic| (
  simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_rel₂,
    Formula.realize_rel₁, Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Formula.realize_iExs, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero]
  simp only [out_sStr, out_zStr, out_pos, out_posLt, out_digit, out_digitLt, out_one]))

/-- An output element from a valid tuple. -/
def mkOut (x : XT A) (h : DomSem x.1 x.2) : Out A := ⟨x, (realize_domFm _ _).mpr h⟩

theorem out_ext {x y : Out A} (h : x.1 = y.1) : x = y := Subtype.ext h

@[simp] theorem mkOut_val (x : XT A) (h : DomSem x.1 x.2) : (mkOut x h).1 = x := rfl

variable {m : A}

theorem wf1 : Out A ⊨ wfStrKinds := by
  unfold wfStrKinds; out_simp
  intro x
  exact not_semS_and_semZ x.1

theorem wf2 : Out A ⊨ wfPosOwner := by
  unfold wfPosOwner; out_simp
  rintro s p ⟨hs, he⟩
  refine ⟨(semS_or_semZ_iff _).mpr hs, ?_⟩
  rw [he] at hs
  exact not_semS_of_posStr hs

theorem wf3 (hm : IsMin m) : Out A ⊨ wfPosUnique := by
  unfold wfPosUnique; out_simp
  rintro s t p ⟨⟨hs, he⟩, -, he'⟩
  exact out_ext (strOf_inj hm (out_dom s) (out_dom t) hs (he.trans he'.symm))

theorem wf4 (hm : IsMin m) : Out A ⊨ wfDigitOwner := by
  unfold wfDigitOwner; out_simp
  rintro p b ⟨hs, he⟩
  have hb : (pidDig b.1).isSome := he ▸ hs
  obtain ⟨y, hy, hye⟩ := exists_owner hm (out_dom p) ((posStr_isSome_iff _).mpr hs)
  have hy' : (strOf y).isSome := by rw [hye]; exact (posStr_isSome_iff _).mpr hs
  refine ⟨⟨mkOut y hy, hy', hye⟩, (not_semS_of_pidDig hb).1, (not_semS_of_pidDig hb).2.1, ?_⟩
  rintro ⟨s, hs2, he2⟩
  rw [(not_semS_of_pidDig hb).2.2] at he2
  rw [he2] at hs2
  simp at hs2

theorem wf5 (hm : IsMin m) : Out A ⊨ wfDigitUnique := by
  unfold wfDigitUnique; out_simp
  rintro p q b ⟨⟨hs, he⟩, -, he'⟩
  exact out_ext (pidPos_inj hm (out_dom p) (out_dom q) hs (he.trans he'.symm))

/-- The characteristic property of the instance element. -/
theorem not_inst_of_kind (hm : IsMin m) (y : Out A) (hy : y.1.1 ≠ .inst) :
    SemS y.1 ∨ SemZ y.1 ∨ (∃ s : Out A, SemPos s.1 y.1) ∨ ∃ p : Out A, SemDigit p.1 y.1 := by
  rcases kinds y.1 with h | h | h | h
  · exact absurd h hy
  · rcases (semS_or_semZ_iff _).mpr h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · obtain ⟨s, hs, hse⟩ := exists_owner hm (out_dom y) h
    have hs' : (strOf s).isSome := by rw [hse]; exact h
    exact Or.inr (Or.inr (Or.inl ⟨mkOut s hs, hs', hse⟩))
  · obtain ⟨p, hp, hpe⟩ := exists_pos hm (out_dom y) h
    have hp' : (pidPos p).isSome := by rw [hpe]; exact h
    exact Or.inr (Or.inr (Or.inr ⟨mkOut p hp, hp', hpe⟩))

theorem wf6 (hm : IsMin m) (hnice : IsNice A) : Out A ⊨ wfInstanceElt := by
  unfold wfInstanceElt; out_simp
  have hdom : DomSem (A := A) OTag.inst ![m, m, m, m] := by
    simp [DomSem, hm, hnice]
  refine ⟨mkOut (OTag.inst, ![m, m, m, m]) hdom, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [mkOut, SemS]
  · simp [mkOut, SemZ]
  · rintro ⟨s, h1, h⟩
    simp only [mkOut_val, posStr] at h
    simp [h] at h1
  · rintro ⟨p, h1, h⟩
    simp only [mkOut_val, pidDig] at h
    simp [h] at h1
  · rintro y ⟨h1, h2, h3, h4⟩
    by_cases hy : y.1.1 = .inst
    · exact out_ext (inst_eq hm (out_dom y) hy)
    · rcases not_inst_of_kind hm y hy with h | h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact absurd h h3
      · exact absurd h h4

theorem not_wf6 (hm : IsMin m) (hnice : ¬ IsNice A) : ¬ Out A ⊨ wfInstanceElt := by
  unfold wfInstanceElt; out_simp
  rintro ⟨r, ⟨h1, h2, h3, h4⟩, -⟩
  by_cases hr : r.1.1 = .inst
  · have := out_dom r
    rw [hr] at this
    exact hnice (inst_valid_iff _ this)
  · rcases not_inst_of_kind hm r hr with h | h | h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h

theorem wf7 (hm : IsMin m) (hnice : IsNice A) : Out A ⊨ wfPosOrder := by
  unfold wfPosOrder; out_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro p q ⟨hs, he, -⟩
    obtain ⟨y, hy, hye⟩ := exists_owner hm (out_dom p) hs
    have hy' : (strOf y).isSome := by rw [hye]; exact hs
    exact ⟨mkOut y hy, ⟨hy', hye⟩, hy', hye.trans he⟩
  · rintro p ⟨-, -, h⟩
    exact lt_irrefl _ h
  · rintro p q r ⟨⟨hs, he, hlt⟩, -, he', hlt'⟩
    exact ⟨hs, he.trans he', hlt.trans hlt'⟩
  · rintro s p q ⟨⟨hs, he⟩, -, he'⟩
    have hp : (posStr p.1).isSome := he ▸ hs
    have hpq : posStr p.1 = posStr q.1 := he.symm.trans he'
    rcases lt_trichotomy (pkey p.1) (pkey q.1) with h | h | h
    · exact Or.inr (Or.inl ⟨hp, hpq, h⟩)
    · exact Or.inl (out_ext (pos_inj hnice hm (out_dom p) (out_dom q) hp hpq h))
    · exact Or.inr (Or.inr ⟨hpq ▸ hp, hpq.symm, h⟩)

theorem wf8 (hm : IsMin m) : Out A ⊨ wfDigitOrder := by
  unfold wfDigitOrder; out_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro b c ⟨hs, he, -⟩
    obtain ⟨y, hy, hye⟩ := exists_pos hm (out_dom b) hs
    have hy' : (pidPos y).isSome := by rw [hye]; exact hs
    exact ⟨mkOut y hy, ⟨hy', hye⟩, hy', hye.trans he⟩
  · rintro b ⟨-, -, h⟩
    exact lt_irrefl _ h
  · rintro b c d ⟨⟨hs, he, hlt⟩, -, he', hlt'⟩
    exact ⟨hs, he.trans he', hlt.trans hlt'⟩
  · rintro p b c ⟨⟨hs, he⟩, -, he'⟩
    have hb : (pidDig b.1).isSome := he ▸ hs
    have hbc : pidDig b.1 = pidDig c.1 := he.symm.trans he'
    rcases lt_trichotomy (dkey b.1) (dkey c.1) with h | h | h
    · exact Or.inr (Or.inl ⟨hb, hbc, h⟩)
    · exact Or.inl (out_ext (dig_inj hm (out_dom b) (out_dom c) hb hbc h))
    · exact Or.inr (Or.inr ⟨hbc ▸ hb, hbc.symm, h⟩)

theorem wf9 (hm : IsMin m) : Out A ⊨ wfDigitValues := by
  unfold wfDigitValues; out_simp
  refine ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨y, hy, hye⟩ := exists_pos hm (out_dom b) hb
    have hy' : (pidPos y).isSome := by rw [hye]; exact hb
    exact ⟨mkOut y hy, hy', hye⟩
  · rintro p b ⟨⟨hs, he⟩, -⟩
    show (pidDig b.1).isSome
    rw [← he]; exact hs

/-- **The output is well-formed on nice inputs.** -/
theorem out_wf (hm : IsMin m) (hnice : IsNice A) : Out A ⊨ wfSentence := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨wf1, wf2⟩, wf3 hm⟩, wf4 hm⟩, wf5 hm⟩, wf6 hm hnice⟩, wf7 hm hnice⟩, wf8 hm⟩,
    wf9 hm⟩

/-- **The output is not well-formed on other inputs.** -/
theorem out_not_wf (hm : IsMin m) (hnice : ¬ IsNice A) : ¬ Out A ⊨ wfSentence := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf]
  intro h
  exact not_wf6 hm hnice h.1.1.1.2

end AMProof
