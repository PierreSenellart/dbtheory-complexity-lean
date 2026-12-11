import Proof.Complete6

/-!
# Completeness of the walk, and membership in PSPACE
-/

namespace FCD

open Spec Problem DescriptiveComplexity

attribute [local instance] Classical.propDecidable

variable {l : List Token}

theorem derives_inv {P : Program} {w : Word} {R : ℕ} {t : List Word} (h : Derives P w R t) :
    ∃ (ρ : Rule) (θ : ℕ → Word), ρ ∈ P.rules ∧ ρ.headRel = R ∧ ρ.headArgs.map θ = t ∧
      θ P.univ = w ∧ (∀ x ∈ ρ.bodyVars, θ x <:+: w) ∧
      (∀ x α, Atom.eq x α ∈ ρ.body → θ x = applySubst θ α ∧ θ x <:+: w ∧ applySubst θ α <:+: w) ∧
      (∀ R ys, Atom.rel R ys ∈ ρ.body → Derives P w R (ys.map θ)) := by
  cases h with
  | rule ρ θ h1 h2 h3 h4 _ h6 => exact ⟨ρ, θ, h1, rfl, rfl, h2, h3, h4, h6⟩

section WithGrammar

variable (hg : GrammarOK l) (hn : 0 < l.length)
include hg hn

theorem finish_frame (hy : IsYes (viewInst l)) {r : ℕ} (hr : kd l .rule r) {θ : ℕ → List ℕ}
    (hmot : ∀ b ∈ relAtoms l r, Motive l (nameAt l b) ((args l b).map fun y => θ (nameAt l y)))
    (par : Option ℕ) (rest' : List Fr) (hv1 : Valid l (⟨r, θ, relAtoms l r, par⟩ :: rest')) :
    ∃ f'' : Fr, f''.pend = [] ∧ f''.par = par ∧ Valid l (f'' :: rest') ∧
      Relation.ReflTransGen (StepB l) (enc l (⟨r, θ, relAtoms l r, par⟩ :: rest'))
        (enc l (f'' :: rest')) := by
  set f1 : Fr := ⟨r, θ, relAtoms l r, par⟩
  let Lnr := (relAtoms l r).filter fun b => !decide (TG l (nameAt l b) (nameAt l r))
  have hLnd : Lnr.Nodup := (List.Nodup.filter _ (List.Nodup.filter _ (posIn_nodup _ _ _)))
  obtain ⟨f2, e1, e2, e3, e4, hv2, hr2⟩ := proc hg hn Lnr f1 rest' hLnd hv1 (fun b hb => by
    obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hb2
    exact ⟨hb1, hb2, hmot b hb1⟩)
  have hpend2 : ∀ b, b ∈ f2.pend ↔ b ∈ relAtoms l r ∧ TG l (nameAt l b) (nameAt l r) := by
    intro b
    rw [e4]
    simp only [f1, Lnr, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_and,
      not_not]
    tauto
  by_cases hc : ∃ c, c ∈ f2.pend
  · obtain ⟨c, hcp⟩ := hc
    obtain ⟨hc1, hc2⟩ := (hpend2 c).mp hcp
    have honly : ∀ b ∈ f2.pend, b = c := fun b hb => by
      obtain ⟨hb1, hb2⟩ := (hpend2 b).mp hb
      exact rec_unique hy.2.1 hr hb1 hc1 hb2 hc2
    have hm := hmot c hc1
    have e2' : f2.θ = θ := e2
    rw [← e2'] at hm
    obtain ⟨f'', h1, h2, h3, h4⟩ := (hm f2 rest' c hv2 hcp rfl rfl).2 honly
      (by rw [e1]; exact calls_of_rel hr hc1)
    exact ⟨f'', h1, h2.trans e3, h3, hr2.trans h4⟩
  · push Not at hc
    exact ⟨f2, List.eq_nil_iff_forall_not_mem.mpr hc, e3, hv2, hr2⟩

end WithGrammar

/-- **Completeness of the walk.** -/
theorem walk_complete : WalkComplete := by
  intro l hg hn hy
  obtain ⟨ρ, θ, hρ, hR, ht, hu, hb, he, hrel⟩ := derives_inv hy.2.2
  obtain ⟨r0, hr0, rfl⟩ := rules_view hg hn hρ
  have hmot : ∀ b ∈ relAtoms l r0,
      Motive l (nameAt l b) ((args l b).map fun y => θ (nameAt l y)) := by
    intro b hb
    have hrel' := ((mem_relAtoms hr0.2).mp hb).2
    have := motive_all hg hn hy _ _ (hrel (nameAt l b) ((args l b).map (nameAt l)) (by
      rw [ruleV_eq]
      exact List.mem_map.mpr ⟨b, (mem_atoms hr0.2).mpr ⟨⟨hrel'.1, by rw [hrel'.2]; rfl⟩,
        ((mem_relAtoms hr0.2).mp hb).1⟩, atomV_rel hrel'.2⟩))
    rwa [List.map_map] at this
  let f0 : Fr := ⟨r0, θ, relAtoms l r0, none⟩
  have hf0 : FrOK l f0 := frOK_of_rule hg hn hy.1 hr0 hu hb he none
  have hv0 : Valid l [f0] := ⟨by simp, fun f hf => by simp at hf; subst hf; exact hf0,
    fun i hi => by simp at hi, fun _ => rfl⟩
  have hheads : heads l r0 = [] := by
    have : (ruleV l r0).headArgs = [] := List.map_eq_nil_iff.mp ht
    rw [ruleV_eq] at this
    exact List.map_eq_nil_iff.mp this
  have hname : nameAt l r0 = nameAt l (digEnd l 0) := hR
  have hpa : kd l .ans (digEnd l 0) := ⟨digEnd_zero_lt hg hn, kk_ans_pos hg hn⟩
  have hD := dok_D0 (l := l)
  have hf0m : f0 ∈ [f0] := List.mem_singleton_self _
  obtain ⟨f'', h1, h2, h3, h4⟩ := finish_frame hg hn hy hr0 hmot none [] hv0
  refine ⟨enc l [f0], enc l [f''], bounded_enc hg hn hv0, ?_, h4, ?_⟩
  · refine ⟨hD, eok_E0 hg hn, tok_T0 hD, lin_T0 hD hy.2.1, (wfb_iff hg hn hD).mpr hy.1, r0, hr0.1,
      hr0, fun x _ => ?_, ⟨⟨digEnd l 0, hpa.1, hpa,
        (nameEq_iff hD (by rw [hr0.2]; rfl) (by rw [hpa.2]; rfl)).mpr hname⟩,
        fun h _ hh hrh => by
          have := (mem_heads hr0.2).mpr ⟨hh, hrh⟩
          rw [hheads] at this; simp at this⟩, frameOK_enc hg hn hv0 hf0m, ?_, ?_⟩
    · simp [enc, f0, eq_comm]
    · intro a _ ha hrel
      exact ⟨f0, hf0m, ha, hrel, (mem_relAtoms hr0.2).mpr ⟨ha, hrel⟩⟩
    · intro b _ hP
      rw [enc_Par hv0 hf0m] at hP
      simp [f0] at hP
  · have hf''m : f'' ∈ [f''] := List.mem_singleton_self _
    refine ⟨f''.r, (h3.frames f'' hf''m).rule.1, ⟨f'', hf''m, rfl⟩, fun b _ hP => ?_,
      fun b _ hb hrel hP => ?_⟩
    · rw [enc_Par h3 hf''m, h2] at hP; simp at hP
    · rw [enc_Pend h3 hf''m hb, h1] at hP; simp at hP

/-- **Membership**: the problem is in PSPACE. -/
theorem member : SOTCDefinable (wellFormed ⊓ problem) := member_of walk_complete

end FCD
