import Proof.SemSound

/-!
# Semantics of the built instance: the main equivalence

`isYes_inst_iff`: for an injective naming, the built dependency is a uniformly one-bounded
full-ded exactly when the machine is well formed, splits its states, and accepts.
-/

namespace Proof

open DescriptiveComplexity Problem

set_option linter.unusedSectionVars false

theorem mem_vars {a : Atom} {v : ℕ} : v ∈ a.vars ↔ Term.var v ∈ a.args := by
  unfold Atom.vars
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨u, hu, he⟩
    cases u <;> simp at he
    subst he; exact hu
  · intro h; exact ⟨_, h, rfl⟩

section Main

variable {A : Type} [LinearOrder A] [Fintype A]
variable (M : ATMData A) (m0 : A) (N : BT → (Fin 4 → A) → ℕ)
variable (hN : ∀ b c b' c', N b c = N b' c' → b = b' ∧ c = c')
include hN

omit hN in
theorem goalG_eq : goalG m0 N = gAtom m0 N (.ini, m0, m0, fun _ => m0) := rfl

theorem hU_ne_hG : atomOf m0 N .hU (zc m0) ≠ atomOf m0 N .hG (zc m0) := by
  intro h
  rw [atomOf_hU, atomOf_hG] at h
  simp at h

theorem isFull_inst (gOK : Prop) : IsFull (inst M m0 gOK N) := by
  intro b hb v hv
  rw [mem_vars] at hv
  have lhs_mem : ∀ a c, ValidAtom M m0 gOK a c → a.rhs = false →
      atomOf m0 N a c ∈ (inst M m0 gOK N).lhs :=
    fun a c hv hr => (mem_inst_lhs M m0 gOK N _).mpr ⟨a, c, hv, hr, rfl⟩
  rcases rhs_cases M m0 gOK N hb with rfl | rfl
  · rw [atomOf_hG] at hv
    simp at hv
  · rw [atomOf_hU] at hv
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_ofFn] at hv
    rcases hv with hv | hv | hv | ⟨i, hv⟩
    · refine ⟨_, lhs_mem .bCase (zc m0) (valid_zc M m0 gOK _ trivial) rfl, ?_⟩
      rw [mem_vars, atomOf_bCase]; simp at hv ⊢; simp [hv]
    · refine ⟨_, lhs_mem .bCase (zc m0) (valid_zc M m0 gOK _ trivial) rfl, ?_⟩
      rw [mem_vars, atomOf_bCase]; simp at hv ⊢; simp [hv]
    · refine ⟨_, lhs_mem .bEq (c1 m0 m0) (valid_c1 M m0 gOK _ (by simp [AT.k]) m0 trivial) rfl, ?_⟩
      rw [mem_vars, atomOf_bEq]; simp at hv ⊢; simp [hv]
    · refine ⟨_, lhs_mem .bRd (c1 m0 (ordE A i))
        (valid_c1 M m0 gOK _ (by simp [AT.k]) _ trivial) rfl, ?_⟩
      rw [mem_vars, atomOf_bRd]; simp at hv ⊢; simp [hv]

theorem isYes_inst_iff :
    IsYes (inst M m0 (M.toTMData.WellFormed ∧ M.BlocksSplit) N) ↔
      (M.toTMData.WellFormed ∧ M.BlocksSplit) ∧ M.AltAcceptsSpace true := by
  set gOK := M.toTMData.WellFormed ∧ M.BlocksSplit with hgOK
  constructor
  · rintro ⟨-, hded, huob⟩
    have hok : gOK := by
      by_contra hn
      obtain ⟨b₁, h₁, b₂, h₂, hne⟩ := hded
      exact hne ((hG_not_mem M m0 gOK N hn b₁ h₁).trans (hG_not_mem M m0 gOK N hn b₂ h₂).symm)
    refine ⟨hok, ?_⟩
    have hlin : IsLinOrd M.Le := hok.1.1
    have hsp : M.BlocksSplit := hok.2
    by_contra hacc
    refine not_uob_of_least (t := inst M m0 gOK N) (F := Dfacts M m0 gOK N) (g := goalG m0 N)
      (goal := atomOf m0 N .hG (zc m0)) (head := atomOf m0 N .hU (zc m0)) (hG_mem M m0 gOK N hok)
      (subst_hG m0 N) (hU_mem M m0 gOK N) (fun r hr => rhs_cases M m0 gOK N hr)
      (M0 M m0 gOK N) Finset.subset_union_left ?_ (sound M m0 gOK N hN hlin hsp) ?_
      (gAtom m0 N (.g2, m0, m0, fun _ => m0)) ?_ ?_ ?_ ?_ huob
    · intro h
      rw [goalG_eq] at h
      exact hacc (good_of_mem_M0 M m0 gOK N hN h)
    · intro D hF hcl _
      exact Finset.union_subset hF (goodSet_sub M m0 gOK N hN hF hcl hlin hsp)
    · exact Finset.mem_union.mpr (Or.inr ((mem_goodSet M m0 N hN).mpr trivial))
    · refine not_mem_Dfacts_of_pred M m0 gOK N hN rfl ?_
      rw [topG_eq, Ne, gAtom_inj m0 N hN]
      simp
    · rw [goalG_eq, Ne, gAtom_inj m0 N hN]
      simp
    · intro σ hσ he
      rw [subst_hU] at he
      obtain ⟨-, hB⟩ := (lhsHolds_iff M m0 gOK N).mp hσ
      have hs := mem_Dfacts_W M m0 gOK N hN hB.hS rfl
      rw [topG, wAtom_inj] at hs
      obtain ⟨k, sm, bg, bu, ek, esm, -, -, hk⟩ := (mem_Dfacts_kf M m0 gOK N hN).mp hB.hKF
      obtain ⟨k', mu, q, ek', emu, -, hc⟩ := (mem_Dfacts_caseT M m0 gOK N hN).mp hB.hCase
      rw [ek, cK_inj m0 N hN] at ek'
      subst ek'
      rw [hs.1, cM_inj m0 N hN] at esm
      subst esm
      unfold hdAtom gAtom at he
      rw [wAtom_inj, emu, cM_inj m0 N hN] at he
      obtain ⟨rfl, -⟩ := he
      cases k <;> simp [kfRow] at hk <;> simp [caseRow] at hc
  · rintro ⟨hok, hacc⟩
    have hlin : IsLinOrd M.Le := hok.1.1
    have hsp : M.BlocksSplit := hok.2
    refine ⟨isFull_inst M m0 N hN gOK, ⟨_, hU_mem M m0 gOK N, _, hG_mem M m0 gOK N hok,
      hU_ne_hG m0 N hN⟩, ?_⟩
    refine uob_of_forced (fun D σ h => facts_sub M m0 gOK N h) (hG_mem M m0 gOK N hok)
      (subst_hG m0 N) (fun r hr => rhs_cases M m0 gOK N hr) ?_
    intro D hF hcl
    rw [goalG_eq]
    exact goodSet_sub M m0 gOK N hN hF hcl hlin hsp ((mem_goodSet M m0 N hN).mpr hacc)

end Main

end Proof
