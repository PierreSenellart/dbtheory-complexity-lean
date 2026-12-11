import Proof.PcpBwd

/-!
# The instance of a Post correspondence system
-/

open Problem FirstOrder Language DescriptiveComplexity DescriptiveComplexity.Pcp

namespace Proof

/-- The instance built from a listing `l` of the literal relation. -/
def instOf (l : List (List ℕ)) : Instance := ⟨S0, accS, wrap (FE l)⟩

theorem AD_finite (D : List (Finset (List ℕ))) : (AD (dbRel D) 4).Finite := by
  have : AD (dbRel D) 4 ⊆ ((D.getD 4 ∅).image fun t => t.getD 0 0 : Finset ℕ) := by
    intro x hx
    simp only [AD, dbRel, Set.mem_ofPred_eq, Finset.mem_coe] at hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨[x], hx, rfl⟩
  exact (Finset.finite_toSet _).subset this

/-- **The reduction is correct.** -/
theorem isYes_instOf {A : Type} [Language.pcp.Structure A] [Finite A] [Nonempty A] (vl : A → ℕ)
    (hinj : Function.Injective vl) (l : List (List ℕ)) (hl : ∀ t, t ∈ l ↔ t ∈ LitSet vl) :
    IsYes (instOf l) ↔ ¬PcpOn A := by
  have hlen : ∀ t ∈ l, t.length = 4 := fun t ht => litB_length vl t (Or.inl ((hl t).mp ht))
  have hwf : (instOf l).expr.WellFormed (instOf l).dbSchema (instOf l).accSchema := by
    refine ⟨by simp [instOf, accS, Expr.WellFormed], wf_FE _ l hlen, by simp⟩
  have hacc : AccessSchemaWF (instOf l).accSchema := by
    intro p hp pat hpat
    simp [instOf, accS] at hp
    subst hp
    simp at hpat
  simp only [IsYes, hacc, hwf, true_and]
  rw [show (instOf l).expr = wrap (FE l) from rfl, show (instOf l).accSchema = accS from rfl,
    effSafe_wrap _ _ (noExt_FE l)]
  constructor
  · intro h hP
    obtain ⟨Dl, hDl, hne⟩ := db_of_pcp vl hinj l hl hP
    rw [h Dl hDl] at hne
    exact Set.not_nonempty_empty hne
  · intro hP Dl hDl
    by_contra hne
    have hne' := Set.nonempty_iff_ne_empty.mpr hne
    rw [FE_nonempty _ _ _ (fun r a ha => isDB_len hDl r a ha)] at hne'
    obtain ⟨hg, h0, hcols⟩ := hne'
    exact hP (pcp_of_ctx ⟨vl, hinj, dbRel Dl, AD (dbRel Dl) 4, AD_finite Dl,
      by rw [h0]; ext t; simp only [LitB, hl, Set.mem_ofPred_eq], hcols, hg⟩)

end Proof
