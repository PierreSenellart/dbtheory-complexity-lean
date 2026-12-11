import Proof.Member3

/-!
# Membership in PSPACE, given completeness of the walk
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec

/-- Completeness of the walk on positions (proved in `Proof.Complete`). -/
def WalkComplete : Prop :=
  ∀ l : List Token, GrammarOK l → 0 < l.length → Problem.IsYes (viewInst l) →
    ∃ σ0 σ, Bounded l σ0 ∧ Src l σ0 ∧ Relation.ReflTransGen (StepB l) σ0 σ ∧ Tgt l σ

attribute [local instance] wsStr

section Main

variable {A : Type} [instA : Spec.L.Structure A] [LinearOrder A] {l : List Token}
  (eL : Fin l.length ≃[Spec.L] A)

/-- The transport of states. -/
def tr (ρ : blk.Assignment A) : blk.Assignment (Fin l.length) := blk.mapAssign eL.symm.toEquiv ρ

theorem src_tr (ρ : blk.Assignment A) :
    @Formula.Realize L₁ A (blk.structure₁ (L := Spec.L) ρ) _ (fSrc S₁) default ↔
      Src l (lift (tr eL ρ)) := by
  have := realize_sentence_of_equiv (blk.extendEquiv' (instM := instA) (instN := wsStr l) eL.symm ρ)
    (fSrc S₁)
  exact this.trans (realize_fSrc (interp₁ l _) default)

theorem tgt_tr (ρ : blk.Assignment A) :
    @Formula.Realize L₁ A (blk.structure₁ (L := Spec.L) ρ) _ (fTgt S₁) default ↔
      Tgt l (lift (tr eL ρ)) := by
  have := realize_sentence_of_equiv (blk.extendEquiv' (instM := instA) (instN := wsStr l) eL.symm ρ)
    (fTgt S₁)
  exact this.trans (realize_fTgt (interp₁ l _) default)

theorem step_tr (ρ σ : blk.Assignment A) :
    @Formula.Realize L₂ A (blk.structure₂ (L := Spec.L) ρ σ) _ (fStep S₂c S₂n) default ↔
      Step l (lift (tr eL ρ)) (lift (tr eL σ)) := by
  have := realize_sentence_of_equiv (blk.extendEquiv₂ eL.symm ρ σ) (fStep S₂c S₂n)
  exact this.trans (realize_fStep (interp₂c l _ _) (interp₂n l _ _) default)

theorem tr_bij : Function.Bijective (tr eL) := (blk.assignEquiv eL.symm.toEquiv).bijective

include eL in
theorem accepts_iff_walk (hW : A ⊨ wfSentence) :
    spec.Accepts A ↔ ∃ ρ σ : blk.Assignment (Fin l.length), Src l (lift ρ) ∧ Tgt l (lift σ) ∧
      Relation.ReflTransGen (fun a b => Step l (lift a) (lift b)) ρ σ := by
  let g := blk.assignEquiv eL.symm.toEquiv
  have hg : ∀ ρ, g ρ = tr eL ρ := fun _ => rfl
  constructor
  · rintro ⟨ρ, σ, hs, ht, hr⟩
    refine ⟨tr eL ρ, tr eL σ, (src_tr eL ρ).mp ((spec_isSrc ρ).mp hs).2,
      (tgt_tr eL σ).mp ((spec_isTgt σ).mp ht), ?_⟩
    exact Relation.ReflTransGen.lift (tr eL)
      (fun a b h => (step_tr eL a b).mp ((spec_step a b).mp h)) _ _ hr
  · rintro ⟨ρ', σ', hs, ht, hr⟩
    have e1 : ∀ x, tr eL (g.symm x) = x := fun x => by rw [← hg]; exact g.apply_symm_apply x
    refine ⟨g.symm ρ', g.symm σ', (spec_isSrc _).mpr ⟨hW, (src_tr eL _).mpr (by rw [e1]; exact hs)⟩,
      (spec_isTgt _).mpr ((tgt_tr eL _).mpr (by rw [e1]; exact ht)), ?_⟩
    exact Relation.ReflTransGen.lift g.symm (fun a b h => (spec_step _ _).mpr
      ((step_tr eL _ _).mpr (by rw [e1, e1]; exact h))) _ _ hr

end Main

theorem walk_iff (hc : WalkComplete) {l : List Token} (hg : GrammarOK l) (hn : 0 < l.length) :
    (∃ ρ σ : blk.Assignment (Fin l.length), Src l (lift ρ) ∧ Tgt l (lift σ) ∧
      Relation.ReflTransGen (fun a b => Step l (lift a) (lift b)) ρ σ) ↔
    Problem.IsYes (viewInst l) := by
  constructor
  · rintro ⟨ρ, σ, hs, ht, hr⟩
    exact walk_sound hg hn (bounded_lift ρ) hs
      (Relation.ReflTransGen.lift lift (fun a b h => ⟨bounded_lift _, h⟩) _ _ hr) ht
  · intro hy
    obtain ⟨σ0, σ, hb, hs, hr, ht⟩ := hc l hg hn hy
    have key : ∀ τ, Relation.ReflTransGen (StepB l) σ0 τ → Bounded l τ ∧
        Relation.ReflTransGen (fun a b : blk.Assignment (Fin l.length) => Step l (lift a) (lift b))
          (unlift σ0) (unlift τ) := by
      intro τ h
      induction h with
      | refl => exact ⟨hb, Relation.ReflTransGen.refl⟩
      | tail _ h ih =>
        refine ⟨h.1, ih.2.tail ?_⟩
        rw [lift_unlift ih.1, lift_unlift h.1]
        exact h.2
    obtain ⟨hbs, hr'⟩ := key σ hr
    refine ⟨unlift σ0, unlift σ, ?_, ?_, hr'⟩
    · rw [lift_unlift hb]; exact hs
    · rw [lift_unlift hbs]; exact ht

/-- **Membership**, given completeness of the walk. -/
theorem member_of (hc : WalkComplete) : SOTCDefinable (wellFormed ⊓ problem) := by
  refine ⟨spec, fun A _ _ _ _ => ?_⟩
  rw [DecisionProblem.min_holds]
  by_cases hW : wellFormed A
  · obtain ⟨l, hl⟩ := exists_spells hW
    have hW' : A ⊨ wfSentence := hW
    have hg := grammarOK_of_spells hl ((realize_wfSentence A).mp hW')
    have hn : 0 < l.length := by
      obtain ⟨e, -⟩ := hl
      exact (e.symm (Classical.arbitrary A)).pos
    rw [accepts_iff_walk (equivOfSpells hl) hW', walk_iff hc hg hn, ← parse_eq_view hg hn]
    constructor
    · rintro ⟨-, l', hl', hy⟩
      rwa [hl'.unique hl] at hy
    · intro hy
      exact ⟨hW, l, hl, hy⟩
  · constructor
    · rintro ⟨h, -⟩; exact absurd h hW
    · rintro ⟨ρ, -, hs, -, -⟩
      exact absurd ((spec_isSrc ρ).mp hs).1 hW

end FCD
