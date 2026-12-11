import Proof.Member2

/-!
# Membership: from word structures to the walk on positions
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec

section Spells

variable {A : Type} [Spec.L.Structure A]

/-- A finite well-formed structure spells some token string. -/
theorem exists_spells [Finite A] (hW : wellFormed A) : ∃ l, Spells A l := by
  have : Fintype A := Fintype.ofFinite A
  let S := FinPresentation.ofStructure (L := Spec.L) A
  have g := FinPresentation.equivOfStructure (L := Spec.L) A
  have hW' : wellFormed (Fin S.card) := (wellFormed.iso_invariant g).mp hW
  obtain ⟨hirr, htr, htot, hkind, -⟩ := (realize_wfSentence _).mp hW'
  have hw : isWordB S = true := by
    refine decide_eq_true ⟨fun x => ?_, htr, htot, fun x => (hkind x).1, fun x κ κ' h h' => ?_⟩
    · exact Bool.eq_false_iff.mpr (hirr x)
    · by_contra hne
      exact (hkind x).2 κ κ' hne h h'
  exact ⟨tokensOf S, (spells_tokensOf S hw).of_equiv g.symm⟩

/-- The grammar conditions of a spelled string, from well-formedness. -/
theorem grammarOK_of_spells {l : List Token} (h : Spells A l) (hW : WellFormedWord A) :
    GrammarOK l := by
  obtain ⟨e, h1, h2, h3⟩ := h
  obtain ⟨-, -, -, hk, hone, hfirst, hlast, hnext⟩ := hW
  refine ⟨fun t ht hb => ?_, fun hl => ?_, fun hl => ?_, fun i hi => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    obtain ⟨κ, hκ, hk'⟩ := hone (e ⟨i, hi⟩) ((h3 _).mpr hb)
    rw [h2] at hk'
    simpa [← hk'] using hκ
  · have := hfirst (e ⟨0, hl⟩) fun y hy => by
      obtain ⟨j, rfl⟩ := e.surjective y
      rw [h1] at hy; exact absurd hy (by simp [Fin.lt_def])
    exact (h2 _ _).mp this
  · obtain ⟨κ, hκ, hk'⟩ := hlast (e ⟨l.length - 1, by omega⟩) fun y hy => by
      obtain ⟨j, rfl⟩ := e.surjective y
      rw [h1] at hy; rw [Fin.lt_def] at hy; simp at hy; omega
    rw [h2] at hk'
    simpa [← hk'] using hκ
  · obtain ⟨κ, κ', hn, hk1, hk2⟩ := hnext (e ⟨i, by omega⟩) (e ⟨i + 1, hi⟩)
      ((h1 _ _).mpr (by simp [Fin.lt_def])) fun z ⟨hz1, hz2⟩ => by
        obtain ⟨j, rfl⟩ := e.surjective z
        rw [h1, Fin.lt_def] at hz1 hz2; simp at hz1 hz2; omega
    rw [h2] at hk1 hk2
    simpa [← hk1, ← hk2] using hn

/-- A spelling is an isomorphism with the canonical word structure. -/
noncomputable def equivOfSpells {l : List Token} (h : Spells A l) :
    @Language.Equiv Spec.L (Fin l.length) A (wsStr l) _ := by
  letI := wsStr l
  exact
  { toEquiv := Classical.choose h
    map_fun' := fun {n} f _ => isEmptyElim f
    map_rel' := fun {n} R x => by
      obtain ⟨h1, h2, h3⟩ := Classical.choose_spec h
      set e := Classical.choose h
      cases R with
      | lt =>
        have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
        have hc : e.toFun ∘ x = ![e (x 0), e (x 1)] := by funext i; fin_cases i <;> rfl
        rw [hc, hx]
        exact (h1 (x 0) (x 1)).trans (Fin.lt_def.trans (ws_lt l _ _).symm)
      | kind κ =>
        have hx : x = ![x 0] := by funext i; fin_cases i; rfl
        have hc : e.toFun ∘ x = ![e (x 0)] := by funext i; fin_cases i; rfl
        rw [hc, hx]
        refine (h2 (x 0) κ).trans (Iff.trans ?_ (ws_kd l κ (x 0)).symm)
        rw [kk_eq (x 0).2]; rfl
      | one =>
        have hx : x = ![x 0] := by funext i; fin_cases i; rfl
        have hc : e.toFun ∘ x = ![e (x 0)] := by funext i; fin_cases i; rfl
        rw [hc, hx]
        refine (h3 (x 0)).trans (Iff.trans ?_ (ws_one l (x 0)).symm)
        rw [bt, tk_eq (x 0).2]; rfl }

end Spells

end FCD
