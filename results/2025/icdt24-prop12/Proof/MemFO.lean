import Proof.MemComp3
import DescriptiveComplexity.Block
import DescriptiveComplexity.Syntax

/-!
# Membership in NP: the existential second-order sentence

The block guesses the certificate of `PF.KS`; the first-order kernel states its
conditions, one clause per field of `PF.KS`.
-/

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

namespace PF

/-- The guessed certificate. -/
fo_block certBlock over Language.tpTrans tp into certLang with g where
  /-- The node of the source tree at which the body is matched. -/
  yS : 1
  /-- The node of the target tree at which the head is matched. -/
  yT : 1
  /-- The match. -/
  mt : 2
  /-- Equality of subtrees. -/
  eq : 2
  /-- Siblings with the same index. -/
  si : 2
  /-- The path to the chosen nodes. -/
  cx : 2
  /-- Alignment of the images of two occurrences of an interval variable. -/
  w : 4

section Clauses

/-- Two nodes carry the same number. -/
noncomputable def numEqF {α : Type} (x y : α) : certLang.Formula α :=
  fo%[x, y] ∀ p, gPosSym(p) → (gBitSym(x, p) ↔ gBitSym(y, p))

noncomputable def cYex : certLang.Sentence := fo% ∃ y, gYSSym(y)
noncomputable def cYsrc : certLang.Sentence := fo% ∀ y, gYSSym(y) → gSrcSym(y)
noncomputable def cYuniq : certLang.Sentence :=
  fo% ∀ y₁ y₂, gYSSym(y₁) → gYSSym(y₂) → y₁ ≐ y₂
noncomputable def cYex' : certLang.Sentence := fo% ∃ y, gYTSym(y)
noncomputable def cYtgt : certLang.Sentence := fo% ∀ y, gYTSym(y) → gTgtSym(y)
noncomputable def cYuniq' : certLang.Sentence :=
  fo% ∀ y₁ y₂, gYTSym(y₁) → gYTSym(y₂) → y₁ ≐ y₂
noncomputable def cMtyp : certLang.Sentence :=
  fo% ∀ u x, gMtSym(u, x) → ((gBodySym(u) ∧ gSrcSym(x)) ∨ (gHeadSym(u) ∧ gTgtSym(x)))
noncomputable def cMrootB : certLang.Sentence :=
  fo% ∀ u x, gBodySym(u) → (∀ z, ¬ gChildSym(z, u)) → (gMtSym(u, x) ↔ gYSSym(x))
noncomputable def cMrootH : certLang.Sentence :=
  fo% ∀ u x, gHeadSym(u) → (∀ z, ¬ gChildSym(z, u)) → (gMtSym(u, x) ↔ gYTSym(x))
noncomputable def cIvrootB : certLang.Sentence :=
  fo% ∀ u y, gBodySym(u) → (∀ z, ¬ gChildSym(z, u)) → gIvarSym(u) → gYSSym(y) →
    ∃ z, gChildSym(z, y)
noncomputable def cIvrootH : certLang.Sentence :=
  fo% ∀ u y, gHeadSym(u) → (∀ z, ¬ gChildSym(z, u)) → gIvarSym(u) → gYTSym(y) →
    ∃ z, gChildSym(z, y)
noncomputable def cMpar : certLang.Sentence :=
  fo% ∀ u c, gMtSym(u, c) → (∃ z, gChildSym(z, u)) →
    ∃ pu pc, gChildSym(pu, u) ∧ gChildSym(pc, c) ∧ gMtSym(pu, pc)
noncomputable def cMsing : certLang.Sentence :=
  fo% ∀ u c c₂, gMtSym(u, c) → gMtSym(u, c₂) → ¬ gIvarSym(u) → c ≐ c₂
noncomputable def cMcover : certLang.Sentence :=
  fo% ∀ u x c, gMtSym(u, x) → (gSymSym(u) ∨ gNvarSym(u)) → gChildSym(x, c) →
    ∃ u₂, gChildSym(u, u₂) ∧ gMtSym(u₂, c)
noncomputable def cMne : certLang.Sentence :=
  fo% ∀ u x u₂, gMtSym(u, x) → (gSymSym(u) ∨ gNvarSym(u)) → gChildSym(u, u₂) →
    ¬ gIvarSym(u₂) → ∃ c, gChildSym(x, c) ∧ gMtSym(u₂, c)
noncomputable def cMmono : certLang.Sentence :=
  fo% ∀ u₁ u₂ c₁ c₂, gMtSym(u₁, c₁) → gMtSym(u₂, c₂) → gLtSym(u₁, u₂) →
    (∃ z, gChildSym(z, u₁) ∧ gChildSym(z, u₂)) → gLtSym(c₁, c₂)
noncomputable def cMsym : certLang.Sentence :=
  fo% ∀ u x, gMtSym(u, x) → gSymSym(u) → numEqF⟨u, x⟩
noncomputable def cLeaves : certLang.Sentence :=
  fo% ∀ u z, (gTvarSym(u) ∨ gIvarSym(u)) → ¬ gChildSym(u, z)
noncomputable def cCnv : certLang.Sentence :=
  fo% ∀ u₁ u₂ x₁ x₂, gNvarSym(u₁) → gNvarSym(u₂) → numEqF⟨u₁, u₂⟩ → gMtSym(u₁, x₁) →
    gMtSym(u₂, x₂) → numEqF⟨x₁, x₂⟩
noncomputable def cCtv : certLang.Sentence :=
  fo% ∀ u₁ u₂ x₁ x₂, gTvarSym(u₁) → gTvarSym(u₂) → numEqF⟨u₁, u₂⟩ → gMtSym(u₁, x₁) →
    gMtSym(u₂, x₂) → gEqSym(x₁, x₂)
noncomputable def cCiv₁ : certLang.Sentence :=
  fo% ∀ u₁ u₂ c₁, gIvarSym(u₁) → gIvarSym(u₂) → numEqF⟨u₁, u₂⟩ → gMtSym(u₁, c₁) →
    ∃ c₂, gWSym(u₁, u₂, c₁, c₂)
noncomputable def cCiv₂ : certLang.Sentence :=
  fo% ∀ u₁ u₂ c₂, gIvarSym(u₁) → gIvarSym(u₂) → numEqF⟨u₁, u₂⟩ → gMtSym(u₂, c₂) →
    ∃ c₁, gWSym(u₁, u₂, c₁, c₂)
noncomputable def cWdef : certLang.Sentence :=
  fo% ∀ u₁ u₂ c₁ c₂, gWSym(u₁, u₂, c₁, c₂) → gMtSym(u₁, c₁) ∧ gMtSym(u₂, c₂) ∧ gEqSym(c₁, c₂) ∧
    ((∀ d, gMtSym(u₁, d) → ¬ gLtSym(d, c₁)) ↔ (∀ d, gMtSym(u₂, d) → ¬ gLtSym(d, c₂))) ∧
    ((∃ d, gMtSym(u₁, d) ∧ gLtSym(d, c₁)) → ∃ d₁ d₂,
      (gMtSym(u₁, d₁) ∧ gLtSym(d₁, c₁) ∧ ∀ e, gMtSym(u₁, e) → ¬ (gLtSym(d₁, e) ∧ gLtSym(e, c₁))) ∧
      (gMtSym(u₂, d₂) ∧ gLtSym(d₂, c₂) ∧ ∀ e, gMtSym(u₂, e) → ¬ (gLtSym(d₂, e) ∧ gLtSym(e, c₂))) ∧
      gWSym(u₁, u₂, d₁, d₂))
noncomputable def cSidef : certLang.Sentence :=
  fo% ∀ c c₂, gSiSym(c, c₂) → (∃ p, gChildSym(p, c)) ∧ (∃ p, gChildSym(p, c₂)) ∧
    ((∀ p d, gChildSym(p, c) → gChildSym(p, d) → ¬ gLtSym(d, c)) ↔
      (∀ p d, gChildSym(p, c₂) → gChildSym(p, d) → ¬ gLtSym(d, c₂))) ∧
    ((∃ p d, gChildSym(p, c) ∧ gChildSym(p, d) ∧ gLtSym(d, c)) → ∃ d d₂,
      (∃ p, gChildSym(p, c) ∧ gChildSym(p, d) ∧ gLtSym(d, c) ∧
        ∀ e, gChildSym(p, e) → ¬ (gLtSym(d, e) ∧ gLtSym(e, c))) ∧
      (∃ p, gChildSym(p, c₂) ∧ gChildSym(p, d₂) ∧ gLtSym(d₂, c₂) ∧
        ∀ e, gChildSym(p, e) → ¬ (gLtSym(d₂, e) ∧ gLtSym(e, c₂))) ∧ gSiSym(d, d₂))
noncomputable def cEdef : certLang.Sentence :=
  fo% ∀ x z, gEqSym(x, z) → numEqF⟨x, z⟩ ∧
    (∀ c, gChildSym(x, c) → ∃ c₂, gChildSym(z, c₂) ∧ gSiSym(c, c₂) ∧ gEqSym(c, c₂)) ∧
    (∀ c₂, gChildSym(z, c₂) → ∃ c, gChildSym(x, c) ∧ gSiSym(c, c₂))
noncomputable def cCroot : certLang.Sentence :=
  fo% ∀ x x₂, gSrcSym(x) → (∀ z, ¬ gChildSym(z, x)) → gTgtSym(x₂) → (∀ z, ¬ gChildSym(z, x₂)) →
    gCxSym(x, x₂)
noncomputable def cCY : certLang.Sentence :=
  fo% ∀ x x₂, gCxSym(x, x₂) → gYSSym(x) → gYTSym(x₂)
noncomputable def cCstep : certLang.Sentence :=
  fo% ∀ x x₂, gCxSym(x, x₂) → ¬ gYSSym(x) → numEqF⟨x, x₂⟩ ∧
    (∀ d, gChildSym(x, d) → ∃ d₂, gChildSym(x₂, d₂) ∧ gSiSym(d, d₂)) ∧
    (∀ d₂, gChildSym(x₂, d₂) → ∃ d, gChildSym(x, d) ∧ gSiSym(d, d₂)) ∧
    ∃ c c₂, gChildSym(x, c) ∧ gChildSym(x₂, c₂) ∧ gSiSym(c, c₂) ∧ gCxSym(c, c₂) ∧
      ∀ d d₂, gChildSym(x, d) → gChildSym(x₂, d₂) → gSiSym(d, d₂) → ¬ d ≐ c → gEqSym(d, d₂)
noncomputable def cHvars : certLang.Sentence :=
  fo% ∀ u, gHeadSym(u) → (gNvarSym(u) ∨ gTvarSym(u) ∨ gIvarSym(u)) → ∃ u₂, gBodySym(u₂) ∧
    (gNvarSym(u) ↔ gNvarSym(u₂)) ∧ (gTvarSym(u) ↔ gTvarSym(u₂)) ∧ (gIvarSym(u) ↔ gIvarSym(u₂)) ∧
    numEqF⟨u, u₂⟩

/-- The first-order kernel. -/
noncomputable def kernel : certLang.Sentence :=
  cYex ⊓ (cYsrc ⊓ (cYuniq ⊓ (cYex' ⊓ (cYtgt ⊓ (cYuniq' ⊓ (cMtyp ⊓ (cMrootB ⊓ (cMrootH ⊓
    (cIvrootB ⊓ (cIvrootH ⊓ (cMpar ⊓ (cMsing ⊓ (cMcover ⊓ (cMne ⊓ (cMmono ⊓ (cMsym ⊓
    (cLeaves ⊓ (cCnv ⊓ (cCtv ⊓ (cCiv₁ ⊓ (cCiv₂ ⊓ (cWdef ⊓ (cSidef ⊓ (cEdef ⊓ (cCroot ⊓
    (cCY ⊓ (cCstep ⊓ cHvars)))))))))))))))))))))))))))

end Clauses

/-! ### Realization -/

section Realize

variable (S : FinPresentation L) (ρ : certBlock.Assignment (Fin S.card))

/-- Realization in the expansion of a presented structure by an assignment of the block. -/
abbrev CR (φ : certLang.Sentence) : Prop :=
  @Sentence.Realize certLang (Fin S.card) (@sumStructure _ _ _ _ (certBlock.structure ρ)) φ

theorem realize_numEqF {α : Type} (x y : α) (v : α → Fin S.card) :
    @Formula.Realize certLang (Fin S.card) (@sumStructure _ _ _ _ (certBlock.structure ρ)) α
      (numEqF x y) v ↔ NumEq S (v x) (v y) := by
  let := certBlock.structure ρ
  rw [numEqF]
  simp only [Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iff, Formula.realize_rel₁,
    Formula.realize_rel₂, Term.realize_var, Sum.elim_inr, Sum.elim_inl, Language.relMap_sumInl,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero]
  exact Iff.rfl

theorem fin_cons_three {A : Type} {n : ℕ} (a : A) (f : Fin (n + 3) → A) :
    (Fin.cons a f : Fin (n + 4) → A) 3 = f 2 := rfl

/-- The kernel states the conditions `KS` on the guessed relations. -/
theorem realize_kernel (hS : StdOrd S) : CR S ρ kernel ↔
    KS S (fun y => ρ .yS ![y]) (fun y => ρ .yT ![y]) (fun u x => ρ .mt ![u, x])
      (fun x z => ρ .eq ![x, z]) (fun c c' => ρ .si ![c, c']) (fun x x' => ρ .cx ![x, x'])
      (fun a b c d => ρ .w ![a, b, c, d]) := by
  have hlt : ∀ a b : Fin S.card, RelMap (L := L) tpLt ![a, b] ↔ a < b := by
    intro a b
    change R2 S tpLt a b = true ↔ _
    rw [hS]; simp
  let := certBlock.structure ρ
  rw [kernel, cYex, cYsrc, cYuniq, cYex', cYtgt, cYuniq', cMtyp, cMrootB, cMrootH, cIvrootB,
    cIvrootH, cMpar, cMsing, cMcover, cMne, cMmono, cMsym, cLeaves, cCnv, cCtv, cCiv₁, cCiv₂,
    cWdef, cSidef, cEdef, cCroot, cCY, cCstep, cHvars]
  simp only [CR, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_iff, Formula.realize_not,
    Formula.realize_rel₁, Formula.realize_rel₂, realize_rel₄, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Language.relMap_sumInl,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi,
    Fin.cons_zero, Fin.cons_one, fin_cons_two, fin_cons_three, realize_numEqF, hlt]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  · intro k
    exact ⟨k.yex, k.ysrc, k.yuniq, k.yex', k.ytgt, k.yuniq', k.mtyp, k.mrootB, k.mrootH, k.ivrootB,
      k.ivrootH, k.mpar, k.msing, k.mcover, k.mne, k.mmono, k.msym, k.leaves, k.cnv, k.ctv, k.civ₁,
      k.civ₂, k.wdef, k.sidef, k.edef, k.croot, k.cY, k.cstep, k.hvars⟩

end Realize

/-! ### Membership in NP -/

/-- The problem defined by the existential second-order sentence. -/
noncomputable def certProblem : DecisionProblem L where
  Holds := fun A _ => SORealize L A [certBlock] kernel true
  iso_invariant := fun e => sorealize_iso e _ _ _

theorem certProblem_iff (S : FinPresentation L) (hw : WF S) :
    certProblem (Fin S.card) ↔ IsYes (decodeStd S) := by
  change (∃ ρ : certBlock.Assignment (Fin S.card), CR S ρ kernel) ↔ _
  constructor
  · rintro ⟨ρ, hρ⟩
    exact sound hw ((realize_kernel S ρ hw.std).mp hρ)
  · intro h
    obtain ⟨Y, Y', M, E, SI, C, W, k⟩ := complete hw h
    refine ⟨fun i => match i with
      | .yS => fun w : Fin 1 → Fin S.card => Y (w 0)
      | .yT => fun w : Fin 1 → Fin S.card => Y' (w 0)
      | .mt => fun w : Fin 2 → Fin S.card => M (w 0) (w 1)
      | .eq => fun w : Fin 2 → Fin S.card => E (w 0) (w 1)
      | .si => fun w : Fin 2 → Fin S.card => SI (w 0) (w 1)
      | .cx => fun w : Fin 2 → Fin S.card => C (w 0) (w 1)
      | .w => fun w : Fin 4 → Fin S.card => W (w 0) (w 1) (w 2) (w 3), ?_⟩
    exact (realize_kernel S _ hw.std).mpr k

/-- **Membership in NP.** -/
theorem mem : SigmaSODefinable 1 (wellFormed ⊓ problem) := by
  have hQ : SigmaSODefinable 1 certProblem := ⟨[certBlock], rfl, kernel, fun _ _ _ _ => Iff.rfl⟩
  refine (sigmaSODefinable_congr ?_ 1).mp (hQ.inf_ofSentence wfSentence)
  intro A _ _
  rw [DecisionProblem.min_holds, DecisionProblem.min_holds]
  change (A ⊨ wfSentence) ∧ certProblem A ↔ wellFormed A ∧ Spec.Holds A
  constructor
  · rintro ⟨hwf, hc⟩
    obtain ⟨S, e, hw⟩ := present A hwf
    refine ⟨hwf, (holds_iff S hw.std e).mpr ?_⟩
    exact (certProblem_iff S hw).mp ((certProblem.iso_invariant e).mp hc)
  · rintro ⟨hwf, hc⟩
    obtain ⟨S, e, hw⟩ := present A hwf
    refine ⟨hwf, (certProblem.iso_invariant e).mpr ?_⟩
    exact (certProblem_iff S hw).mpr ((holds_iff S hw.std e).mp hc)

end PF
