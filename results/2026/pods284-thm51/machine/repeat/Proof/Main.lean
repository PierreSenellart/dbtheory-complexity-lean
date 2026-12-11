import Proof.RedI
import Proof.Tau

/-!
# The main theorem
-/

open Finset Cslib.Complexity

namespace Problem

/-- The schema of a query: the relations of its atoms with their arities. -/
def schemaOf (Q : CQ) : Finset (ℕ × ℕ) := Q.body.image fun a => (a.rel, a.args.length)

theorem schemaOf_names {Q : CQ} (hsj : Q.SelfJoinFree) :
    ∀ r ∈ schemaOf Q, ∀ r' ∈ schemaOf Q, r.1 = r'.1 → r = r' := by
  intro r hr r' hr' h
  unfold schemaOf at hr hr'
  rw [mem_image] at hr hr'
  obtain ⟨a, ha, rfl⟩ := hr
  obtain ⟨b, hb, rfl⟩ := hr'
  rw [hsj a ha b hb h]

theorem schemaOf_query (Q : CQ) : ∀ a ∈ Q.body, (a.rel, a.args.length) ∈ schemaOf Q :=
  fun a ha => mem_image_of_mem _ ha

theorem mem_atomsOf {Q : CQ} {x : ℕ} {a : Atom} : a ∈ Q.atomsOf x ↔ a ∈ Q.body ∧ x ∈ a.vars := by
  unfold CQ.atomsOf; rw [mem_filter]

/-- The data of case I from a non-all-hierarchical query. -/
theorem idata_nonempty {Q : CQ} (hsj : Q.SelfJoinFree) (hQ : Q.Safe) (h : ¬ Q.AllHierarchical) :
    Nonempty (IData Q) := by
  unfold CQ.AllHierarchical CQ.HierarchicalWrt at h
  push_neg at h
  obtain ⟨x, _, y, _, h1, h2, h3⟩ := h
  obtain ⟨aX, haX, haXn⟩ := not_subset.1 h1
  obtain ⟨aY, haY, haYn⟩ := not_subset.1 h2
  obtain ⟨aXY, haXY1, haXY2⟩ := not_disjoint_iff.1 h3
  rw [mem_atomsOf] at haX haY haXY1 haXY2
  rw [mem_atomsOf] at haXn haYn
  have hxy : x ≠ y := by rintro rfl; exact h1 (subset_refl _)
  exact ⟨IData.mk x y aX aY aXY hxy hQ hsj haX.1 haX.2 (fun h => haXn ⟨haX.1, h⟩)
    haY.1 haY.2 (fun h => haYn ⟨haY.1, h⟩) haXY1.1 haXY1.2 haXY2.2⟩

/-- The data of case II from an all-hierarchical query that is not q-hierarchical. -/
theorem iidata_nonempty {Q : CQ} (hsj : Q.SelfJoinFree) (hQ : Q.Safe) (hall : Q.AllHierarchical)
    (hq : ¬ Q.QHierarchical) : Nonempty (IIData Q) := by
  unfold CQ.QHierarchical at hq
  push_neg at hq
  obtain ⟨X, _, Y, _, hss, hfree, hnfree⟩ := hq hall
  obtain ⟨aY, haY, haYn⟩ := exists_of_ssubset hss
  rw [mem_atomsOf] at haY
  have hYX : Y ≠ X := by rintro rfl; exact (lt_irrefl _ hss)
  obtain ⟨aXY, haXY, hYa⟩ := hQ Y hfree
  have hXa : X ∈ aXY.vars := (mem_atomsOf.1 (hss.subset (mem_atomsOf.2 ⟨haXY, hYa⟩))).2
  obtain ⟨i0, hi0⟩ := List.get_of_mem hfree
  exact ⟨IIData.mk Y X aY aXY hYX hQ hsj haY.1 haY.2 (fun h => haYn (mem_atomsOf.2 ⟨haY.1, h⟩))
    haXY hYa hXa hnfree i0 hi0⟩

theorem args_eval_eq {a : Atom} {h₁ h₂ : ℕ → ℤ}
    (h : a.args.map (Term.eval h₁) = a.args.map (Term.eval h₂)) {v : ℕ} (hv : v ∈ a.vars) :
    h₁ v = h₂ v :=
  Atom.eq_of_ground_eq (a := a) (by unfold Atom.ground; rw [h]) hv

theorem tauII_localized {Q : CQ} (D : IIData Q) : Q.Localized (tauII D) := by
  refine ⟨D.aXY, D.haXY, fun D₁ D₂ h₁ h₂ _ _ heq => ?_⟩
  unfold tauII CQ.headImage
  rw [D.hi0, args_eval_eq heq D.hxXY]

/-- The fixed part in case I. -/
noncomputable def paramI (c : Case) (D : IData c.val.1) : Param where
  case := c
  schema := schemaOf c.val.1
  schema_names := schemaOf_names c.prop.1
  query_over_schema := schemaOf_query c.val.1
  tau := fun _ => 1
  tau_localized := ⟨D.aX, D.haX, fun _ _ _ _ _ _ _ => rfl⟩
  tau_efficient := const_efficient _

/-- The fixed part in case II. -/
noncomputable def paramII (c : Case) (D : IIData c.val.1) : Param where
  case := c
  schema := schemaOf c.val.1
  schema_names := schemaOf_names c.prop.1
  query_over_schema := schemaOf_query c.val.1
  tau := tauII D
  tau_localized := tauII_localized D
  tau_efficient := sign_efficient D.i0

end Problem

open Problem in
theorem mainProof : MainStatement := by
  intro c
  by_cases hall : c.val.1.AllHierarchical
  · obtain ⟨D⟩ := iidata_nonempty c.prop.1 c.prop.2.1 hall c.prop.2.2.1
    refine ⟨paramII c D, rfl, hard_of_perm _ ?_⟩
    obtain ⟨⟨Q, α⟩, hc⟩ := c
    cases α with
    | avg => exact perm_oracle_IIA (paramII _ D) D rfl rfl
    | qnt q => exact perm_oracle_IIQ (paramII _ D) D rfl rfl hc.2.2.2
  · obtain ⟨D⟩ := idata_nonempty c.prop.1 c.prop.2.1 hall
    exact ⟨paramI c D, rfl, hard_of_perm _ (perm_oracle_I (paramI c D) D rfl)⟩
