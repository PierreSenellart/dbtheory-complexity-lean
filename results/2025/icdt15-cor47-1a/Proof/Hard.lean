import Proof.EncMain
import DescriptiveComplexity.Problems.Wide.TilingHard

/-!
# coNEXPTIME-hardness

The output of `Proof.interp` represents the annotated CQ of `Proof.Core`, so it is a
no-instance exactly when the wide square can be tiled (`Proof.hardRed`). Composed with the
NEXPTIME-hardness of the wide tiling, this gives coNEXPTIME-hardness.
-/

set_option linter.unusedSectionVars false

namespace Proof

open DescriptiveComplexity FirstOrder Language Structure Spec

theorem sex_ext {s t : SEx} (h1 : s.facts = t.facts) (h2 : s.tuple = t.tuple) : s = t := by
  cases s; cases t; simp_all

section Blocks

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

open Classical

theorem exS_tuple_nil (b : MM A) : (exS b).tuple = [] := by
  rw [exS_tuple]
  symm
  apply (listIs_iff wf wf.2.2.2.2.2).mp
  intro i v
  simp only [List.getElem?_nil, reduceCtorEq, false_iff, not_exists, not_and]
  intro o ho
  exact absurd ho (tup_iff o b)

/-- The positive block of a digit. -/
noncomputable def bpE (j : Dg A) : MM A :=
  ⟨(.bp, ![j.1, mn, mn]), by
    change (domF .bp).Realize _
    simp only [domF, Formula.realize_inf, realize_r1F, realize_min12]
    exact ⟨j.2, mn_le, mn_le⟩⟩

theorem eq_bpE {b : MM A} (h : tg b = .bp) : ∃ j : Dg A, b = bpE j := by
  have hd := dom b
  rw [h] at hd
  simp only [domF, Formula.realize_inf, realize_r1F, realize_min12] at hd
  refine ⟨⟨co b 0, hd.1⟩, mm_ext h (funext fun k => ?_)⟩
  fin_cases k
  · rfl
  · exact eq_of_min hd.2.1 mn_le
  · exact eq_of_min hd.2.2 mn_le

theorem exS_bq : exS (bqE (A := A)) = Fam (encE (A := A)) none := by
  refine sex_ext ?_ (exS_tuple_nil _)
  ext α
  change α ∈ (exS bqE).facts ↔ _
  rw [exS_facts]
  constructor
  · rintro ⟨a, hinb, rfl⟩
    obtain ⟨F, pat, ha⟩ := (inb_q rfl).mp hinb
    rw [atomOf_q ha]
    exact ⟨_, at_domAt ha, rfl⟩
  · rintro ⟨σ, hv, rfl⟩
    obtain ⟨F, x, y, rfl⟩ := q_surj σ
    refine ⟨mkAt .q F (false, false, false, false) ![x, y, mn] hv, (inb_q rfl).mpr ⟨_, _, rfl⟩, ?_⟩
    rw [atomOf_q (a := mkAt .q F (false, false, false, false) ![x, y, mn] hv) rfl]
    rfl

theorem exS_bp (j : Dg A) : exS (bpE j) = Fam (encE (A := A)) (some j) := by
  refine sex_ext ?_ (exS_tuple_nil _)
  ext α
  change α ∈ (exS (bpE j)).facts ↔ _
  rw [exS_facts]
  constructor
  · rintro ⟨a, hinb, rfl⟩
    obtain ⟨F, pat, ha, h0⟩ := (inb_p rfl).mp hinb
    rw [atomOf_p ha]
    obtain ⟨-, hv, hp⟩ := at_domAt ha
    refine ⟨_, _, hv, ?_, rfl⟩
    rw [h0] at hp
    exact hp
  · rintro ⟨σ, l, hv, hp, rfl⟩
    obtain ⟨F, x, y, rfl⟩ := q_surj σ
    have hl := pAllowed_length hp
    rw [symOf_arity] at hl
    obtain ⟨pat, rfl⟩ := patL_surj F l hl
    refine ⟨mkAt .p F pat ![j.1, x, y] ⟨j.2, hv, hp⟩, (inb_p rfl).mpr ⟨_, _, rfl, rfl⟩, ?_⟩
    rw [atomOf_p (a := mkAt .p F pat ![j.1, x, y] ⟨j.2, hv, hp⟩) rfl]
    rfl

theorem exS_bn : exS (bnE (A := A)) = Bex (encE (A := A)) := by
  refine sex_ext ?_ (exS_tuple_nil _)
  ext α
  change α ∈ (exS bnE).facts ↔ _
  rw [exS_facts]
  constructor
  · rintro ⟨a, hinb, rfl⟩
    obtain ⟨F, pat, ha⟩ := (inb_n rfl).mp hinb
    rw [atomOf_n ha]
    obtain ⟨hl, hv, hn⟩ := at_domAt ha
    exact ⟨hl, _, _, hv, hn, rfl⟩
  · rintro ⟨hl, σ, l, hv, hn, rfl⟩
    obtain ⟨F, pat, c, hσ, hc⟩ := n_surj hn
    subst hσ hc
    refine ⟨mkAt .n F pat c ⟨hl, hv, hn⟩, (inb_n rfl).mpr ⟨_, _, rfl⟩, ?_⟩
    rw [atomOf_n (a := mkAt .n F pat c ⟨hl, hv, hn⟩) rfl]
    rfl

theorem allFact_shape {α : Problem.Atom} (h : AllFact (M := MM A) α) :
    ∃ σ : Sym A, α.1 = (encE (A := A)).nm σ ∧ α.2.length = σ.arity := by
  obtain ⟨b, hb, hα⟩ := h
  rw [exS_facts] at hα
  obtain ⟨a, hinb, rfl⟩ := hα
  rcases hb with hb | hb | hb
  · obtain ⟨F, pat, ha⟩ := (inb_q ((qry_iff b).mp hb)).mp hinb
    rw [atomOf_q ha]
    exact ⟨_, rfl, by simp⟩
  · obtain ⟨F, pat, ha, -⟩ := (inb_p ((pex_iff b).mp hb)).mp hinb
    rw [atomOf_p ha]
    refine ⟨_, rfl, ?_⟩
    simp only [List.length_map, patL, symOf_arity]
    split_ifs <;> rfl
  · obtain ⟨F, pat, ha⟩ := (inb_n ((nex_iff b).mp hb)).mp hinb
    rw [atomOf_n ha]
    refine ⟨_, rfl, ?_⟩
    simp only [List.length_map, tileL, symOf_arity]
    split_ifs <;> rfl

theorem cond_iff : Cond (bqE (A := A)) ↔ ¬ProdHom (Fam (encE (A := A))) 0 (Bex (encE (A := A))) := by
  have hk : (exS (bqE (A := A))).tuple.length = 0 := by rw [exS_tuple_nil]; rfl
  have hc1 : ∀ i : Option (Dg A), ∃ j : FB (MM A), GF j = Fam (encE (A := A)) i := by
    rintro (_ | j)
    · exact ⟨⟨bqE, Or.inl ((qry_iff _).mpr rfl)⟩, exS_bq⟩
    · exact ⟨⟨bpE j, Or.inr ((pex_iff _).mpr rfl)⟩, exS_bp j⟩
  have hc2 : ∀ j : FB (MM A), ∃ i, Fam (encE (A := A)) i = GF j := by
    rintro ⟨b, hb | hb⟩
    · refine ⟨none, ?_⟩
      show Fam (encE (A := A)) none = exS b
      rw [eq_bqE ((qry_iff b).mp hb)]
      exact exS_bq.symm
    · obtain ⟨j, rfl⟩ := eq_bpE ((pex_iff b).mp hb)
      exact ⟨some j, (exS_bp j).symm⟩
  unfold Cond
  rw [hk]
  constructor
  · rintro ⟨-, -, h⟩ hhom
    apply h bnE ((nex_iff _).mpr rfl)
    rw [exS_bn]
    exact (prodHom_congr _ _ hc1 hc2 0 _).mp hhom
  · intro h
    refine ⟨⟨fun v hv => ?_, fun α β hα hβ he => ?_, fun b _ => ?_⟩, fun p hp => absurd hp
      (Nat.not_lt_zero p), fun b hb hhom => h ?_⟩
    · rw [exS_tuple_nil] at hv; simp at hv
    · obtain ⟨σ, h1, h2⟩ := allFact_shape hα
      obtain ⟨σ', h1', h2'⟩ := allFact_shape hβ
      have : σ = σ' := (encE (A := A)).nm_inj (h1.symm.trans (he.trans h1'))
      rw [h2, h2', this]
    · rw [exS_tuple_nil, exS_tuple_nil]
    · rw [eq_bnE ((nex_iff b).mp hb), exS_bn] at hhom
      exact (prodHom_congr _ _ hc1 hc2 0 _).mpr hhom

end Blocks

/-- **The hardness reduction**: the wide tiling reduces to the complement of
`⪯^cod`-generalization-existence on well-formed structures. -/
noncomputable def hardRed : WideTiling ≤ʳᶠᵒ[≤] (Spec.wellFormed ⊓ Spec.problem)ᶜ where
  Tag := Tg
  dim := 3
  toRelInterpretation := interp
  dom_nonempty := fun A _ _ _ _ => ⟨.bq, fun _ => mn, (realize_minAll _).mpr fun _ => mn_le⟩
  correct := fun A _ _ _ _ => by
    show WideTiling A ↔ ¬((Spec.wellFormed ⊓ Spec.problem) (MM A))
    rw [DecisionProblem.min_holds, wellFormed_iff,
      problem_iff wf ((qry_iff (bqE (A := A))).mpr rfl), cond_iff,
      ← prodHom_iff_wideTiling (encE (A := A))]
    exact ⟨fun h ⟨_, h'⟩ => h' h, fun h => not_not.mp fun h' => h ⟨wf, h'⟩⟩

/-- The complement of a relativized reduction. -/
def relCompl {L L' : FirstOrder.Language.{0, 0}} [L.IsRelational] [L'.IsRelational]
    {P : DecisionProblem L} {Q : DecisionProblem L'} (f : P ≤ʳᶠᵒ[≤] Q) : Pᶜ ≤ʳᶠᵒ[≤] Qᶜ :=
  letI := f.tagFinite
  { Tag := f.Tag
    dim := f.dim
    toRelInterpretation := f.toRelInterpretation
    dom_nonempty := f.dom_nonempty
    correct := fun A _ _ _ _ => not_congr (f.correct A) }

/-- **coNEXPTIME-hardness.** -/
theorem hard : coNEXPTIME.Hard (Spec.wellFormed ⊓ Spec.problem) := by
  change CofinalHard _ _
  rw [cofinalHard_iff]
  intro L'' _ Q hQ
  have hW : CofinalHard (fun {L₀ : FirstOrder.Language.{0, 0}} [L₀.IsRelational] (P : DecisionProblem L₀) =>
      ExpDefinable NP P) WideTiling := wideTiling_NEXPTIME_complete.2
  obtain ⟨r⟩ := (cofinalHard_iff _ _).mp hW Qᶜ hQ
  have h : Nonempty (Qᶜᶜ ≤ʳᶠᵒ[≤] (Spec.wellFormed ⊓ Spec.problem)ᶜᶜ) :=
    ⟨relCompl (r.trans hardRed)⟩
  rwa [DecisionProblem.compl_compl, DecisionProblem.compl_compl] at h

end Proof
