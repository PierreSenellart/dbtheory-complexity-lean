import Proof.Bridge

/-!
# The reduction and the hardness theorem
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Rd

open DescriptiveComplexity FirstOrder Language Structure Enc Fm Spec

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

section Reading

variable {I : Problem.Instance} (R : Reading (B A) I)

theorem k_eq (R : Reading (B A) I) : I.k = 1 := by
  rw [← R.bound_card]
  refine card_of_enum (fun _ : Fin 1 => (boundE : B A)) (fun a b _ => Subsingleton.elim a b)
    (fun x => ⟨fun hx => ⟨0, (bound_eq ((bound_iff x).mp hx)).symm⟩, ?_⟩)
  rintro ⟨_, rfl⟩
  exact (bound_iff _).mpr rfl

theorem outputs_eq (R : Reading (B A) I) : I.query.outputs = [] := by
  apply List.eq_nil_of_length_eq_zero
  by_contra h
  exact pos_iff (R.posOf ⟨0, by omega⟩) ((R.pos_iff _).mpr ⟨_, rfl⟩)

theorem kl_iff (word : List ℕ) : KL R word ↔ ∃ w : List (B A), w.map R.name = word ∧
    (∀ x ∈ w, CMLetter x) ∧ (KFull (IsLinOrd (WTLe (A := A)))).Acc (w.map decLtr) := by
  unfold KL
  simp only [accA_K]

theorem ll_iff (j : J A) (word : List ℕ) : LL R j word ↔ ∃ w : List (B A), w.map R.name = word ∧
    (∀ x ∈ w, CMLetter x) ∧ LJ j (w.map decLtr) := by
  unfold LL
  simp only [accA_J]

/-- Factors in the intersection, on numbered letters and on letters. -/
theorem hasFactor_LL (w : List (B A)) (hw : ∀ x ∈ w, CMLetter x) :
    Min.HasFactor (fun x => ∀ j, LL R j x) (w.map R.name) ↔ Enc.HasFactor LAll (w.map decLtr) := by
  constructor
  · rintro ⟨x, hx, hL⟩
    obtain ⟨x', rfl, hx'⟩ := infix_map R.name hx
    have hx'l : ∀ y ∈ x', CMLetter y := fun y hy => hw y (hx'.subset hy)
    refine ⟨x'.map decLtr, hx'.map _, (lAll_iff _).mpr fun j => ?_⟩
    obtain ⟨w', hw', hl, hj⟩ := (ll_iff R j _).mp (hL j)
    rw [← map_name_inj R hl hx'l hw']
    exact hj
  · rintro ⟨y, hy, hL⟩
    obtain ⟨y', rfl, hy'⟩ := infix_map decLtr hy
    have hy'l : ∀ z ∈ y', CMLetter z := fun z hz => hw z (hy'.subset hz)
    exact ⟨y'.map R.name, hy'.map _, fun j =>
      (ll_iff R j _).mpr ⟨y', rfl, hy'l, (lAll_iff _).mp hL j⟩⟩

theorem containment_B :
    (∀ word, KL R word → Min.HasFactor (fun x => ∀ j, LL R j x) word) ↔
      (∀ w : List (FL A), (∀ ℓ ∈ w, ℓ.Valid) →
        (KFull (IsLinOrd (WTLe (A := A)))).Acc w → Enc.HasFactor LAll w) := by
  constructor
  · intro h w hval hK
    have hl := letters_map_ltrE' w hval
    have := h ((w.map ltrE').map R.name) ((kl_iff R _).mpr ⟨_, rfl, hl,
      by rw [decLtr_map_ltrE' w hval]; exact hK⟩)
    rw [hasFactor_LL R _ hl, decLtr_map_ltrE' w hval] at this
    exact this
  · intro h word hK
    obtain ⟨w, rfl, hl, hKw⟩ := (kl_iff R word).mp hK
    rw [hasFactor_LL R w hl]
    exact h _ (fun ℓ hℓ => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hℓ
      exact valid_decLtr (hl x hx)) hKw

/-- The marker letter of the atom `j`. -/
noncomputable def cmE : J A → B A
  | .inl b => ltrE (.cm0 b) (by simp [FL.Valid])
  | .inr d => ltrE (.cmD d.1) d.2

theorem cmE_letter (j : J A) : CMLetter (cmE j) := by
  rcases j with b | d <;> dsimp only [cmE] <;> exact letter_ltrE _ _

theorem decLtr_cmE (j : J A) : decLtr (cmE j) = match j with
    | .inl b => .cm0 b
    | .inr d => .cmD d.1 := by
  rcases j with b | d <;> dsimp only [cmE] <;> exact decLtr_ltrE _ _

/-- **The instance**: the query is equivalent to one with at most one atom iff the corridor
has no tiling. -/
theorem isYes_B (R : Reading (B A) I) (hk : I.k = 1) :
    Problem.IsYes I ↔ (IsLinOrd (WTLe (A := A)) → ¬(wideTileData A).CorridorTileable) := by
  obtain ⟨jK, hjK⟩ := (R.atom_iff eK).mp ((atom_iff _).mpr ⟨_, rfl⟩)
  have hacc : ∀ word, I.query.atoms[jK].lang.Accepts word ↔ KL R word := by
    intro word
    rw [R.accepts_iff jK word, hjK]
    rfl
  have hMK : I.query.atoms[jK].lang.Accepts = KL R := funext fun w => propext (hacc w)
  have hI : I = ⟨I.numLetters, I.query, 1⟩ := by
    rcases I with ⟨n, γ, k⟩
    simp only at hk
    rw [hk]
  rw [hI, Min.isYes_iff I.query R.wf (outputs_eq R) _ (R.lang_wf jK) (LL R) ?_ ?_ ?_ ?_ ?_, hMK,
    containment_B R, containment_iff _ id]
  · intro G u
    rw [R.satisfies_iff G u, satA_iff R G rfl u, hMK]
  · rw [hMK]
    rintro ⟨w, hw, hK⟩
    rw [List.map_eq_nil_iff] at hw
    subst hw
    exact not_kfull_nil _ ((accA_K []).mp hK).2
  · refine ⟨[R.name (ltrE .dd (by simp [FL.Valid]))], ?_⟩
    rw [hMK]
    refine ⟨[ltrE .dd (by simp [FL.Valid])], rfl, (accA_K _).mpr ⟨by simpa using letter_ltrE _ _, ?_⟩⟩
    simp only [List.map_cons, List.map_nil, decLtr_ltrE]
    exact (kfull_acc _ _).mpr (Or.inr rfl)
  · rintro j ⟨w, hw, hL⟩
    rw [List.map_eq_nil_iff] at hw
    subst hw
    have := ((accA_J j []).mp hL).2
    rcases j with b | ⟨d, hd⟩
    · exact not_lfull0_nil b this
    · exact not_lfullD_nil d this
  · intro i
    refine ⟨[R.name (cmE i)], ⟨[cmE i], rfl, (accA_J i _).mpr ⟨by simpa using cmE_letter i, ?_⟩⟩,
      by simpa using R.name_lt _ (cmE_letter i), ?_⟩
    · simp only [List.map_cons, List.map_nil, decLtr_cmE]
      rcases i with b | ⟨d, hd⟩
      · exact (lfull0_acc b _).mpr (Or.inr (Or.inl rfl))
      · exact (lfullD_acc d _).mpr (Or.inr (Or.inl rfl))
    · have h1 := (hasFactor_LL R [cmE i] (by simpa using cmE_letter i))
      simp only [List.map_cons, List.map_nil] at h1
      rw [h1, decLtr_cmE]
      apply no_factor_single
      rcases i with b | ⟨d, hd⟩
      · exact lAll_single_cm0 b
      · exact lAll_single_cmD d

end Reading

variable (A) in
/-- **The reduction is correct.** -/
theorem correct : (WideCorridor)ᶜ A ↔ (wellFormed ⊓ problem) (B A) := by
  obtain ⟨I, ⟨R⟩⟩ := exists_reading (A := A)
  rw [DecisionProblem.min_holds, problem_iff_of_reading R, isYes_B R (k_eq R)]
  have hwc : (WideCorridor)ᶜ A ↔ ¬((wideTileData A).WellFormed ∧
      (wideTileData A).CorridorTileable) := Iff.rfl
  rw [hwc, Wd.wellFormed_iff]
  exact ⟨fun h => ⟨wellFormed_B, fun hl ht => h ⟨hl, ht⟩⟩, fun h hc => h.2 hc.1 hc.2⟩

end Rd

namespace Rd

open DescriptiveComplexity FirstOrder Language Spec

/-- **The reduction**, from the complement of the wide corridor. -/
noncomputable def red : (WideCorridor)ᶜ ≤ʳᶠᵒ[≤] (wellFormed ⊓ problem) where
  Tag := Tag
  dim := 2
  toRelInterpretation := interp
  dom_nonempty := fun A _ _ _ _ =>
    ⟨.bound, fun _ => m0 A, (realize_dom Tag.bound (fun _ => m0 A)).mpr ⟨m0_le, m0_le⟩⟩
  correct := fun A _ _ _ _ => correct A

/-- Relativized reductions complement. -/
def relCompl {L L' : FirstOrder.Language.{0, 0}} [L.IsRelational] [L'.IsRelational]
    {P : DecisionProblem L} {Q : DecisionProblem L'} (f : P ≤ʳᶠᵒ[≤] Q) : Pᶜ ≤ʳᶠᵒ[≤] Qᶜ :=
  letI := f.tagFinite
  { Tag := f.Tag
    dim := f.dim
    toRelInterpretation := f.toRelInterpretation
    dom_nonempty := f.dom_nonempty
    correct := fun A _ _ _ _ => not_congr (f.correct A) }

end Rd
