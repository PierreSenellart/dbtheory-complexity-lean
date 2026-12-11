import Proof.Hard

/-!
# Hardness: the reduction from REACH
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PGQ.Hard

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

/-- The schema: nodes, edges, sources, targets, labels, properties. -/
def Sh : List ℕ := [2, 2, 4, 4, 3, 4]

/-- The query `(x)⟨0(x)⟩ ->* (y)⟨1(y)⟩` over `pgViewext` of the six relations, with no
output: it returns `{()}` exactly when the pattern matches. -/
def qh : Query := .pm .ext ψh [] (.rel 0) (.rel 1) (.rel 2) (.rel 3) (.rel 4) (.rel 5)

theorem qh_wf : RawParam.WellFormed ⟨Sh, qh⟩ := by
  refine ⟨by simp [Sh], 0, 2, by norm_num, by simp, rfl, rfl, rfl, rfl, rfl, rfl, ?_, by simp, rfl⟩
  simp [ψh, Pattern.WF]

/-- The fixed parameter. -/
def ph : Param := ⟨⟨Sh, qh⟩, qh_wf⟩

variable {A : Type} [Language.stGraph.Structure A] [LinearOrder A] {a₀ : A}
  (h0 : ∀ a : A, a₀ ≤ a) [Fintype (HB A)]
include h0

theorem conforms_HB : Conforms Sh (decodeStr (HB A)).db := by
  have hF := wfFacts_HB h0
  rw [conforms_iff]
  refine ⟨?_, fun r hr' t p ht hp => ?_⟩
  · have h5 : 5 < nrel (HB A) := (rel_rank_iff hF 5).mp
      ⟨PCe h0 5, (isRel_iff _).mpr ⟨5, rfl⟩, rk_PCe h0 5 5 rfl⟩
    have h6 : ¬ 6 < nrel (HB A) := fun h => by
      obtain ⟨p, hp, hr⟩ := (rel_rank_iff hF 6).mpr h
      obtain ⟨j, hj⟩ := (isRel_iff p).mp hp
      rw [rk_pc h0 p j hj] at hr
      omega
    simp [Sh]
    omega
  · obtain ⟨j, hj, hr⟩ := (inRel_iff t p).mp ht
    rw [rk_pc h0 p j hj] at hp
    subst hp
    have hr' : j.1 < Sh.length := hr'
    rw [readList_tuple h0 t, List.length_map]
    have key : ∀ τ (j : Fin 6), relIdx τ = some j → Sh[j.1]? = some (cols τ).length := by
      intro τ j h
      cases τ <;> simp [relIdx] at h <;> subst h <;> rfl
    have := key _ _ hr
    rw [List.getElem?_eq_getElem hr', Option.some.injEq] at this
    exact this.symm

theorem tuple_HB : (decodeStr (HB A)).tuple = [] := by
  have hF := wfFacts_HB h0
  rw [tuple_eq]
  apply List.eq_nil_of_length_eq_zero
  rw [length_readList hF (listRel_cand hF)]
  exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun ⟨p, v, _, h⟩ => not_cand p v h⟩

theorem view_eq : (⟨{t | t ∈ (decodeStr (HB A)).db.getD 0 ∅}, {t | t ∈ (decodeStr (HB A)).db.getD 1 ∅},
    {t | t ∈ (decodeStr (HB A)).db.getD 2 ∅}, {t | t ∈ (decodeStr (HB A)).db.getD 3 ∅},
    {t | t ∈ (decodeStr (HB A)).db.getD 4 ∅}, {t | t ∈ (decodeStr (HB A)).db.getD 5 ∅}⟩ : View) =
    theView h0 := by
  simp only [theView, gView]
  congr 1
  · ext l; exact mem_db' h0 0 l
  · ext l; exact mem_db' h0 1 l
  · ext l; exact mem_db' h0 2 l
  · ext l; exact mem_db' h0 3 l
  · ext l; exact mem_db' h0 4 l
  · ext l; exact mem_db' h0 5 l

theorem isYes_HB : IsYes ph (decodeStr (HB A)) ↔ Reachable A := by
  unfold IsYes
  rw [tuple_HB h0]
  refine (and_iff_right (conforms_HB h0)).trans ?_
  change (∃ R, Query.Denotes (decodeStr (HB A)).db qh R ∧ [] ∈ R) ↔ _
  simp only [qh, Query.Denotes]
  constructor
  · rintro ⟨R, ⟨R₁, R₂, R₃, R₄, R₅, R₆, rfl, rfl, rfl, rfl, rfl, rfl, -, rfl⟩, hm⟩
    rw [view_eq h0] at hm
    obtain ⟨s, t, μ, hs, -⟩ := hm
    exact (match_iff SGEdge SGSource SGTarget (ν_inj h0) (ν_ne h0)).mp ⟨s, t, μ, hs⟩
  · intro h
    obtain ⟨s, t, μ, hs⟩ := (match_iff SGEdge SGSource SGTarget (ν_inj h0) (ν_ne h0)).mpr h
    refine ⟨_, ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩, ?_⟩
    · rw [view_eq h0]
      exact ⟨2, by norm_num, gView_valid SGEdge SGSource SGTarget (ν_inj h0) (ν_ne h0)⟩
    · rw [view_eq h0]
      exact ⟨s, t, μ, hs, [], List.Forall₂.nil, rfl⟩

end PGQ.Hard

namespace PGQ.Hard

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

theorem exists_bot' (A : Type) [LinearOrder A] [Finite A] [Nonempty A] : ∃ a₀ : A, ∀ a, a₀ ≤ a := by
  obtain ⟨a₀, -, h⟩ := (Finite.to_wellFoundedLT (α := A)).has_min Set.univ
    ⟨Classical.arbitrary A, Set.mem_univ _⟩
  exact ⟨a₀, fun a => not_lt.mp (h a (Set.mem_univ a))⟩

/-- **The reduction**: REACH reduces to the evaluation of the fixed query `qh`. -/
noncomputable def reachRed : REACH ≤ʳᶠᵒ[≤] (Spec.wellFormed ph ⊓ Spec.problem ph) where
  Tag := HTag
  dim := 2
  toRelInterpretation := hInterp
  dom_nonempty A _ _ _ _ := by
    obtain ⟨a₀, h0⟩ := exists_bot' A
    exact ⟨.vm, fun _ => a₀, (realize_specF (some (dom .vm)) (fun _ => a₀)).mpr
      (by simp [dom, SpecHolds, HAtom.Holds, h0])⟩
  correct A _ _ _ _ := by
    obtain ⟨a₀, h0⟩ := exists_bot' A
    have : Finite (HB A) := hInterp.mapRel_finite A
    let : Fintype (HB A) := Fintype.ofFinite _
    rw [DecisionProblem.min_holds]
    change Reachable A ↔ (HB A ⊨ wfSentence ph) ∧ ∃ _ : Fintype (HB A), IsYes ph (decodeStr (HB A))
    constructor
    · intro h
      exact ⟨realize_wf_of ph (wfFacts_HB h0) (hdist_HB h0), inferInstance, (isYes_HB h0).mpr h⟩
    · rintro ⟨-, inst, hy⟩
      have : inst = Fintype.ofFinite _ := Subsingleton.elim _ _
      subst this
      exact (isYes_HB h0).mp hy

/-- **Hardness.** -/
theorem hard : NL.Hard (Spec.wellFormed ph ⊓ Spec.problem ph) :=
  NL.hard_of_relOrderedReduction reachRed reach_NL_hard

end PGQ.Hard
