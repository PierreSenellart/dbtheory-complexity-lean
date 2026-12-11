import Proof.MForm4

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Mem

variable {q : Param}

section Builders

variable {γ : Type}

noncomputable def inDomF1 (x : γ) : (L1 q).Formula γ :=
  Formula.iSup fun p : Edb q => Formula.iSup fun m : Fin (arity q p) =>
    Formula.iExs (Fin (arity q p))
      (atF (sInp1 (rDb p)) (fun k => Sum.inr k) ⊓ eqV (Sum.inr m) (Sum.inl x))

noncomputable def frInitF (σ : Prog q) (v : Fin (NN q) → γ) : (L1 q).Formula γ :=
  Formula.iInf fun σ2 : Prog q => Formula.iInf fun j2 : Fin (σ2.1.body.length + 1) =>
    Formula.iAlls (Fin (NN q))
      ((atF (sB1 (.inl ⟨σ2, j2⟩)) (fun k : Fin (NN q) => (Sum.inr k : γ ⊕ Fin (NN q)))).iff
        (if σ2 = σ ∧ j2.val = 0 then
          eqTup (fun k : Fin (NN q) => (Sum.inr k : γ ⊕ Fin (NN q))) (lft v) else ⊥))

noncomputable def ancEmptyF : (L1 q).Formula γ :=
  Formula.iInf fun σ1 : Prog q => Formula.iInf fun σ2 : Prog q =>
    Formula.iAlls (Fin (NN q + NN q)) ∼(atF (sB1 (.inr (.inl (σ1, σ2))))
      (fun k : Fin (NN q + NN q) => (Sum.inr k : γ ⊕ Fin (NN q + NN q))))

noncomputable def cntBitsF : (L1 q).Formula γ :=
  Formula.iInf fun p : Edb q => Formula.iAlls (Fin (arity q p + 1))
    ((atF (sB1 (.inr (.inr p))) (fun k : Fin (arity q p + 1) =>
      (Sum.inr k : γ ⊕ Fin (arity q p + 1)))).iff
      (atF (sInp1 (rBit p)) (fun k : Fin (arity q p + 1) => (Sum.inr k : γ ⊕ Fin (arity q p + 1)))))

noncomputable def srcBody (σ : Prog q) (v : Fin (NN q) → γ) : (L1 q).Formula γ :=
  if hp : σ.1.head.pred = q.answer ∧ σ.1.head.vars.length = arity q q.answer then
    atF (sInp1 (rAns q)) (avars σ v σ.1.head List.mem_cons_self ∘ Fin.cast hp.2.symm) ⊓
      ((Formula.iInf fun i : Fin σ.1.head.vars.length =>
        inDomF1 (avars σ v σ.1.head List.mem_cons_self i)) ⊓
        (frInitF σ v ⊓ (ancEmptyF ⊓ cntBitsF)))
  else ⊥

noncomputable def liftWF (q : Param) : (L1 q).Sentence :=
  (LHom.sumInl : Lb q →ᴸ L1 q).onSentence ((LHom.sumInl : L q →ᴸ Lb q).onSentence (wfSentence q))

noncomputable def srcS (q : Param) : (L1 q).Sentence :=
  liftWF q ⊓ Formula.iSup fun σ : Prog q => Formula.iExs (Fin (NN q))
    (srcBody σ (fun k : Fin (NN q) => (Sum.inr k : Empty ⊕ Fin (NN q))))

noncomputable def tgtS (q : Param) : (L1 q).Sentence :=
  (Formula.iInf fun σ : Prog q => Formula.iInf fun j : Fin (σ.1.body.length + 1) =>
    Formula.iAlls (Fin (NN q)) ∼(atF (sB1 (.inl ⟨σ, j⟩))
      (fun k : Fin (NN q) => (Sum.inr k : Empty ⊕ Fin (NN q))))) ⊓
  (Formula.iInf fun p : Edb q => Formula.iAlls (Fin (arity q p + 1))
    ∼(atF (sB1 (.inr (.inr p))) (fun k : Fin (arity q p + 1) =>
      (Sum.inr k : Empty ⊕ Fin (arity q p + 1)))))

end Builders

variable {A : Type} [(L q).Structure A] [LinearOrder A] [Inhabited A]
variable {ρ : MSt q A} {γ : Type} {w : γ → A}

theorem R1_frB (σ2 : Prog q) (j2 : Fin (σ2.1.body.length + 1)) {δ : Type} {u : δ → A}
    (v : Fin (NN q) → δ) : R1 ρ (atF (sB1 (.inl ⟨σ2, j2⟩)) v) u ↔ FrR ρ σ2 j2 (u ∘ v) :=
  R1_blk _ _
theorem R1_ancB (σ1 σ2 : Prog q) {δ : Type} {u : δ → A} (v : Fin (NN q + NN q) → δ) :
    R1 ρ (atF (sB1 (.inr (.inl (σ1, σ2)))) v) u ↔ ρ (.inr (.inl (σ1, σ2))) (u ∘ v) :=
  R1_blk _ _
theorem R1_cntB (p : Edb q) {δ : Type} {u : δ → A} (v : Fin (arity q p + 1) → δ) :
    R1 ρ (atF (sB1 (.inr (.inr p))) v) u ↔ ρ (.inr (.inr p)) (u ∘ v) :=
  R1_blk _ _

theorem R1_inDomF1 (x : γ) : R1 ρ (inDomF1 x) w ↔ (sInst q A).InDom (w x) := by
  simp only [inDomF1, R1_iSup, R1_iExs, R1_inf, R1_inp, R1_eqV, Sum.elim_inr, Sum.elim_inl]
  constructor
  · rintro ⟨p, m, z, hz, hm⟩
    refine ⟨⟨p.1, List.ofFn z⟩, ⟨p.2, (Spec.relOn_ofFn _ _).mpr hz⟩, ?_⟩
    rw [← hm]; exact List.mem_ofFn.mpr ⟨m, rfl⟩
  · rintro ⟨f, ⟨hp, hr⟩, hc⟩
    obtain ⟨z, hz, hR⟩ := (Spec.relOn_iff _ _).mp hr
    rw [hz] at hc
    obtain ⟨m, hm⟩ := List.mem_ofFn.mp hc
    exact ⟨⟨f.pred, hp⟩, m, z, hR, hm⟩

theorem R1_frInitF (σ : Prog q) (v : Fin (NN q) → γ) :
    R1 ρ (frInitF σ v) w ↔ ∀ σ2 j2 z, FrR ρ σ2 j2 z ↔ σ2 = σ ∧ j2.val = 0 ∧ z = w ∘ v := by
  simp only [frInitF, R1_iInf, R1_iAlls, R1_iff, R1_frB]
  refine forall_congr' fun σ2 => forall_congr' fun j2 => forall_congr' fun z => ?_
  apply iff_congr Iff.rfl
  by_cases h : σ2 = σ ∧ j2.val = 0
  · rw [if_pos h, R1_eqTup]
    exact ⟨fun he => ⟨h.1, h.2, he⟩, fun he => he.2.2⟩
  · rw [if_neg h, R1_bot]
    exact ⟨False.elim, fun he => h ⟨he.1, he.2.1⟩⟩

theorem R1_ancEmptyF : R1 ρ (ancEmptyF : (L1 q).Formula γ) w ↔ ∀ σ1 σ2 z1 z2, ¬ AncR ρ σ1 σ2 z1 z2 := by
  simp only [ancEmptyF, R1_iInf, R1_iAlls, R1_not, R1_ancB]
  constructor
  · intro h σ1 σ2 z1 z2; exact h σ1 σ2 (Fin.append z1 z2)
  · intro h σ1 σ2 i
    have := h σ1 σ2 (i ∘ Fin.castAdd (NN q)) (i ∘ Fin.natAdd (NN q))
    unfold AncR at this
    rw [appendAB] at this
    exact this

theorem R1_cntBitsF : R1 ρ (cntBitsF : (L1 q).Formula γ) w ↔
    ∀ p c x, CntR ρ p c x ↔ RelMap (rBit p) (Fin.snoc c x) := by
  simp only [cntBitsF, R1_iInf, R1_iAlls, R1_iff, R1_cntB, R1_inp]
  constructor
  · intro h p c x; exact h p (Fin.snoc c x)
  · intro h p i
    obtain ⟨c, x, rfl⟩ : ∃ c x, i = Fin.snoc c x :=
      ⟨Fin.init i, i (Fin.last _), (Fin.snoc_init_self i).symm⟩
    exact h p c x

theorem R1_srcBody (σ : Prog q) (v : Fin (NN q) → γ) :
    R1 ρ (srcBody σ v) w ↔ (factN σ (w ∘ v)).pred = q.answer ∧
      (sInst q A).ans (factN σ (w ∘ v)).args ∧ (sInst q A).InBase q (factN σ (w ∘ v)) ∧
      (∀ σ2 j2 z, FrR ρ σ2 j2 z ↔ σ2 = σ ∧ j2.val = 0 ∧ z = w ∘ v) ∧
      (∀ σ1 σ2 z1 z2, ¬ AncR ρ σ1 σ2 z1 z2) ∧
      (∀ p c x, CntR ρ p c x ↔ RelMap (rBit p) (Fin.snoc c x)) := by
  have hfa : factN σ (w ∘ v) = instN σ (w ∘ v) σ.1.head := rfl
  have hargs := ofFn_avars σ v σ.1.head List.mem_cons_self w
  unfold srcBody
  split_ifs with hp
  · simp only [R1_inf, R1_inp, R1_iInf, R1_inDomF1, R1_frInitF, R1_ancEmptyF, R1_cntBitsF]
    rw [hfa]
    have hpred : (instN σ (w ∘ v) σ.1.head).pred = q.answer := hp.1
    have hans : RelMap (rAns q) (w ∘ avars σ v σ.1.head List.mem_cons_self ∘ Fin.cast hp.2.symm) ↔
        (sInst q A).ans (instN σ (w ∘ v) σ.1.head).args := by
      show _ ↔ RelOn (rAns q) _
      rw [← hargs, ← Spec.relOn_ofFn]
      congr! 1
      rw [List.ofFn_congr hp.2]; rfl
    have hbase : (∀ i, (sInst q A).InDom ((w ∘ avars σ v σ.1.head List.mem_cons_self) i)) ↔
        (sInst q A).InBase q (instN σ (w ∘ v) σ.1.head) := by
      unfold Inst.InBase
      rw [← hargs]
      constructor
      · intro h
        refine ⟨by rw [List.length_ofFn]; exact ⟨σ.1, σ.2, σ.1.head, List.mem_cons_self, rfl, rfl⟩,
          fun c hc => ?_⟩
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
        exact h i
      · rintro ⟨-, h⟩ i
        exact h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    rw [← hans, ← hbase]
    simp only [Function.comp_apply, hpred, true_and]
  · simp only [R1_bot, false_iff]
    rintro ⟨h1, -⟩
    apply hp
    refine ⟨h1, ?_⟩
    have := hasArity_answer q
    rw [← h1] at this ⊢
    exact (arity_eq ⟨σ.1, σ.2, σ.1.head, List.mem_cons_self, rfl, rfl⟩).symm

theorem R1_liftWF (w0 : Empty → A) : R1 ρ (liftWF q) w0 ↔ A ⊨ wfSentence q := by
  have e : R1 ρ (liftWF q) w0 =
      @Sentence.Realize (L1 q) A ((mBlock q).structure₁ (L := Lb q) ρ) (liftWF q) := by
    unfold R1 Sentence.Realize; congr 1; exact Subsingleton.elim _ _
  rw [e]
  unfold liftWF
  letI := (mBlock q).structure₁ (L := Lb q) ρ
  exact (LHom.realize_onSentence (M := A) (LHom.sumInl : Lb q →ᴸ L1 q) _).trans
    (LHom.realize_onSentence (M := A) (LHom.sumInl : L q →ᴸ Lb q) (wfSentence q))

theorem R1_srcS (w0 : Empty → A) : R1 ρ (srcS q) w0 ↔ WF q A ∧ SrcR ρ := by
  simp only [srcS, R1_inf, R1_liftWF, realize_wfSentence, R1_iSup, R1_iExs, R1_srcBody]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨σ, y, h⟩; exact ⟨σ, y, h⟩
  · rintro ⟨σ, y, h⟩; exact ⟨σ, y, h⟩

theorem R1_tgtS (w0 : Empty → A) : R1 ρ (tgtS q) w0 ↔ TgtR ρ := by
  simp only [tgtS, R1_inf, R1_iInf, R1_iAlls, R1_not, R1_frB, R1_cntB, TgtR]
  apply and_congr
  · rfl
  · constructor
    · intro h p c x; exact h p (Fin.snoc c x)
    · intro h p i
      obtain ⟨c, x, rfl⟩ : ∃ c x, i = Fin.snoc c x :=
        ⟨Fin.init i, i (Fin.last _), (Fin.snoc_init_self i).symm⟩
      exact h p c x

end Mem
