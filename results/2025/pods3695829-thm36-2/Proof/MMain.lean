import Proof.MForm5

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Mem

/-- **The SO(TC) specification**: a non-deterministic depth-first construction of a
non-recursive proof tree, with binary counters for the multiplicities. -/
noncomputable def mSpec (q : Param) : SOTCSpec (L q) where
  B := mBlock q
  step := stepS q
  src := srcS q
  tgt := tgtS q

variable {q : Param} {A : Type} [(L q).Structure A] [LinearOrder A]

theorem posOrd (hW : WF q A) : PosOrd (LeRel q (A := A)) (IsPos q) where
  refl := hW.le_refl
  trans := hW.le_trans
  antisymm := hW.le_antisymm
  total := hW.le_total

theorem db_edb (β : GFact A) (h : (sInst q A).db β) : ¬ IsIdb q β.pred := by
  obtain ⟨hp, -⟩ := h
  exact (mem_edbPreds.mp hp).2

theorem bag_pos [Finite A] {N : ℕ} {e : Fin N → A} (he : BinEnum (LeRel q) (IsPos q) e)
    (hW : WF q A) (β : GFact A) (h : (sInst q A).inBag β) : 0 < (sInst q A).mult β := by
  obtain ⟨hp, hr⟩ := h
  obtain ⟨y, hy, hR⟩ := (Spec.relOn_iff _ _).mp hr
  obtain ⟨-, z, hz, hb⟩ := hW.bag_db ⟨β.pred, hp⟩ y hR
  simp only [sInst, dif_pos hp]
  refine binNum_pos he hz ?_
  show RelOn (rBit ⟨β.pred, hp⟩) (β.args ++ [z])
  rw [hy, ← Spec.ofFn_snoc, Spec.relOn_ofFn]
  exact hb

theorem accepts_iff [Inhabited A] :
    (mSpec q).Accepts A ↔ ∃ ρ0 ρf : MSt q A, (WF q A ∧ SrcR ρ0) ∧ TgtR ρf ∧
      Relation.ReflTransGen RStep ρ0 ρf := by
  have hstep : ∀ ρ ρ' : MSt q A, (mSpec q).Step ρ ρ' ↔ RStep ρ ρ' := fun ρ ρ' =>
    R2_stepS (ρ := ρ) (ρ' := ρ') _
  have hsrc : ∀ ρ : MSt q A, (mSpec q).IsSrc ρ ↔ WF q A ∧ SrcR ρ := fun ρ =>
    R1_srcS (ρ := ρ) _
  have htgt : ∀ ρ : MSt q A, (mSpec q).IsTgt ρ ↔ TgtR ρ := fun ρ => R1_tgtS (ρ := ρ) _
  have hreach : ∀ ρ ρ' : MSt q A, (mSpec q).Reach ρ ρ' ↔ Relation.ReflTransGen RStep ρ ρ' := by
    intro ρ ρ'
    constructor
    · intro h
      exact Relation.ReflTransGen.mono (fun a b h => (hstep a b).mp h) ρ ρ' h
    · intro h
      exact Relation.ReflTransGen.mono (fun a b h => (hstep a b).mpr h) ρ ρ' h
  unfold SOTCSpec.Accepts
  constructor
  · rintro ⟨ρ, σ, h1, h2, h3⟩
    exact ⟨ρ, σ, (hsrc ρ).mp h1, (htgt σ).mp h2, (hreach ρ σ).mp h3⟩
  · rintro ⟨ρ, σ, h1, h2, h3⟩
    exact ⟨ρ, σ, (hsrc ρ).mpr h1, (htgt σ).mpr h2, (hreach ρ σ).mpr h3⟩

/-- **Membership in PSPACE.** -/
theorem mem_PSPACE (q : Param) : (wellFormed q ⊓ problem q) ∈ PSPACE := by
  show SOTCDefinable _
  refine ⟨mSpec q, fun A _ _ _ _ => ?_⟩
  letI : Inhabited A := Classical.inhabited_of_nonempty inferInstance
  rw [DecisionProblem.min_holds]
  change A ⊨ wfSentence q ∧ (sInst q A).Yes q ↔ _
  rw [realize_wfSentence, accepts_iff]
  constructor
  · rintro ⟨hW, hY⟩
    obtain ⟨N, e, he⟩ := exists_binEnum (posOrd hW)
    obtain ⟨s0, sf, hi, ha, hr⟩ := (yes_iff_run _ db_edb (bag_pos he hW)).mp hY
    obtain ⟨ρ0, ρf, hs, ht, hr'⟩ := (walk_iff he hW).mpr ⟨s0, sf, hi, ha, hr⟩
    exact ⟨ρ0, ρf, ⟨hW, hs⟩, ht, hr'⟩
  · rintro ⟨ρ0, ρf, ⟨hW, hs⟩, ht, hr⟩
    obtain ⟨N, e, he⟩ := exists_binEnum (posOrd hW)
    exact ⟨hW, (yes_iff_run _ db_edb (bag_pos he hW)).mpr ((walk_iff he hW).mp ⟨ρ0, ρf, hs, ht, hr⟩)⟩

end Mem
