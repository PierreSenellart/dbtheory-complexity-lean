import Proof.MemSyntax

/-!
# The membership sentence: semantics
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Gen

open FirstOrder Language Structure DescriptiveComplexity Spec

section WFLift

variable {A : Type} [Spec.L.Structure A] {m : ℕ} (ρ : memBlock.Assignment (A ⊕ Fin m))

theorem realize_wfLift :
    letI := memBlock.structure ρ
    (A ⊕ Fin m) ⊨ wfLift ↔ @Sentence.Realize Language.cqGen (A ⊕ Fin m)
      (extBase Language.cqGen A m) wfSentence := by
  letI := memBlock.structure ρ
  unfold wfLift
  rw [LHom.realize_onSentence]
  exact @LHom.realize_onSentence Language.cqGen (newLang Language.cqGen) (A ⊕ Fin m)
    (extBase Language.cqGen A m) _ LHom.sumInl
    (@LHom.sumInl_isExpansionOn _ _ _ (extBase Language.cqGen A m) (oldMarkStructure A m)) _

/-- With nothing invented, the extended structure is the instance. -/
def noNewEquiv (h : IsEmpty (Fin m)) :
    @Language.Equiv Language.cqGen A (A ⊕ Fin m) _ (extBase Language.cqGen A m) :=
  letI := extBase Language.cqGen A m
  { toEquiv := (Equiv.sumEmpty A (Fin m)).symm
    map_fun' := fun {_} f => isEmptyElim f
    map_rel' := fun {k} r x => by
      change (∃ y : Fin k → A, (∀ i, Sum.inl (x i) = Sum.inl (y i)) ∧ RelMap r y) ↔ RelMap r x
      constructor
      · rintro ⟨y, hy, hr⟩
        have : x = y := funext fun i => Sum.inl.inj (hy i)
        rwa [this]
      · intro hr; exact ⟨x, fun _ => rfl, hr⟩ }

theorem realize_wf_noNew (h : IsEmpty (Fin m)) :
    @Sentence.Realize Language.cqGen (A ⊕ Fin m) (extBase Language.cqGen A m) wfSentence ↔
      Spec.wellFormed A := by
  letI := extBase Language.cqGen A m
  exact (StrongHomClass.realize_sentence (noNewEquiv h) wfSentence).symm

theorem realize_phiF :
    letI := memBlock.structure ρ
    (A ⊕ Fin m) ⊨ phiF ↔ ((∀ x : A ⊕ Fin m, XOld x) ∧ ¬ (A ⊕ Fin m) ⊨ wfLift) ∨
      ∃ q, XB1 cgQuery q ∧
      (¬ (XSafe q ∧ XNodup q ∧ XArity (A := A) (m := m) ∧ XExar q) ∨ ¬ XCondA q ∨
        ∃ e, XB1 cgNegEx e ∧ XK ρ q e) := by
  letI := memBlock.structure ρ
  rw [← realize_psiF]
  unfold phiF
  rsimp [Sentence.realize_sup, Sentence.realize_inf, Sentence.realize_not]

end WFLift

section XtoA

variable {A : Type} [Spec.L.Structure A] {m : ℕ}

@[simp] theorem XB1_inl (R : Language.cqGen.Relations 1) (a : A) :
    XB1 (m := m) R (Sum.inl a) ↔ RelMap R ![a] := by simp [XB1]
@[simp] theorem XB1_inr (R : Language.cqGen.Relations 1) (k : Fin m) :
    ¬ XB1 (A := A) R (Sum.inr k) := by simp [XB1]
@[simp] theorem XB2_inl (R : Language.cqGen.Relations 2) (a b : A) :
    XB2 (m := m) R (Sum.inl a) (Sum.inl b) ↔ RelMap R ![a, b] := by simp [XB2]
@[simp] theorem XB2_inr₁ (R : Language.cqGen.Relations 2) (k : Fin m) (y : A ⊕ Fin m) :
    ¬ XB2 R (Sum.inr k) y := by simp [XB2]
@[simp] theorem XB2_inr₂ (R : Language.cqGen.Relations 2) (k : Fin m) (x : A ⊕ Fin m) :
    ¬ XB2 R x (Sum.inr k) := by simp [XB2]
@[simp] theorem XB3_inl (R : Language.cqGen.Relations 3) (a b c : A) :
    XB3 (m := m) R (Sum.inl a) (Sum.inl b) (Sum.inl c) ↔ RelMap R ![a, b, c] := by simp [XB3]
@[simp] theorem XB3_inr₁ (R : Language.cqGen.Relations 3) (k : Fin m) (y z : A ⊕ Fin m) :
    ¬ XB3 R (Sum.inr k) y z := by simp [XB3]
@[simp] theorem XB3_inr₂ (R : Language.cqGen.Relations 3) (k : Fin m) (x z : A ⊕ Fin m) :
    ¬ XB3 R x (Sum.inr k) z := by simp [XB3]
@[simp] theorem XB3_inr₃ (R : Language.cqGen.Relations 3) (k : Fin m) (x y : A ⊕ Fin m) :
    ¬ XB3 R x y (Sum.inr k) := by simp [XB3]
@[simp] theorem XOld_inl (a : A) : XOld (m := m) (Sum.inl a) := ⟨a, rfl⟩
@[simp] theorem XOld_inr (k : Fin m) : ¬ XOld (A := A) (Sum.inr k) := by simp [XOld]

/-- Same bits. -/
def SB (x y : A) : Prop := ∀ c, SBit x c ↔ SBit y c

@[simp] theorem XSN_inl (a b : A) : XSN (m := m) (Sum.inl a) (Sum.inl b) ↔ SB a b := by
  simp [XSN, SB, Sum.forall, SBit]

@[simp] theorem XIx_inl (a : A) : XIx (m := m) (Sum.inl a) ↔ SQry a ∨ SPosEx a := by
  simp [XIx, SQry, SPosEx]
@[simp] theorem XIx_inr (k : Fin m) : ¬ XIx (A := A) (Sum.inr k) := by simp [XIx]
@[simp] theorem XEx_inl (a : A) : XEx (m := m) (Sum.inl a) ↔ ExS a := by
  simp [XEx, ExS, SQry, SPosEx, SNegEx]
@[simp] theorem XEx_inr (k : Fin m) : ¬ XEx (A := A) (Sum.inr k) := by simp [XEx]

def ASS (f g : A) : Prop := ∀ s t, SSym f s ∧ SSym g t → SB s t
def ASA (f g : A) : Prop := ∀ p, (∃ x, SArg f p x) ↔ (∃ x, SArg g p x)
def AST (e d : A) : Prop := ∀ p, (∃ x, STup e p x) ↔ (∃ x, STup d p x)

@[simp] theorem XSS_inl (a b : A) : XSS (m := m) (Sum.inl a) (Sum.inl b) ↔ ASS a b := by
  simp [XSS, ASS, Sum.forall, SSym]
@[simp] theorem XSA_inl (a b : A) : XSA (m := m) (Sum.inl a) (Sum.inl b) ↔ ASA a b := by
  simp [XSA, ASA, Sum.forall, Sum.exists, SArg]
@[simp] theorem XST_inl (a b : A) : XST (m := m) (Sum.inl a) (Sum.inl b) ↔ AST a b := by
  simp [XST, AST, Sum.forall, Sum.exists, STup]

def ASafe (q : A) : Prop :=
  ∀ p x, STup q p x → ∃ f, SFactOf f q ∧ ∃ p' y, SArg f p' y ∧ SB y x
def ANodup (q : A) : Prop :=
  ∀ p p' x x', STup q p x ∧ STup q p' x' ∧ SB x x' → p = p'
def AArity (A : Type) [Spec.L.Structure A] : Prop :=
  ∀ f e g e' : A, ExS e ∧ SFactOf f e ∧ ExS e' ∧ SFactOf g e' ∧ ASS f g → ASA f g
def AExar (q : A) : Prop := ∀ e, SPosEx e ∨ SNegEx e → AST e q
def ACondA (q : A) : Prop :=
  ∀ p x, STup q p x → ∃ s p', ∀ i, SQry i ∨ SPosEx i → ∃ f, SFactOf f i ∧
    (∃ s', SSym f s' ∧ SB s' s) ∧ ∃ y z, SArg f p' y ∧ STup i p z ∧ SB y z

theorem XSafe_inl (q : A) : XSafe (m := m) (Sum.inl q) ↔ ASafe q := by
  simp [XSafe, ASafe, Sum.forall, Sum.exists, STup, SFactOf, SArg]
theorem XNodup_inl (q : A) : XNodup (m := m) (Sum.inl q) ↔ ANodup q := by
  simp [XNodup, ANodup, Sum.forall, STup]
theorem XArity_iff : XArity (A := A) (m := m) ↔ AArity A := by
  simp [XArity, AArity, Sum.forall, SFactOf]
theorem XExar_inl (q : A) : XExar (m := m) (Sum.inl q) ↔ AExar q := by
  simp [XExar, AExar, Sum.forall, SPosEx, SNegEx]
theorem XCondA_inl (q : A) : XCondA (m := m) (Sum.inl q) ↔ ACondA q := by
  simp [XCondA, ACondA, Sum.forall, Sum.exists, STup, SFactOf, SArg, SSym, SQry, SPosEx]

end XtoA

section ALevel

open Classical

variable {A : Type} [Spec.L.Structure A] [Fintype A] (hw : WF A)
include hw

theorem SB_iff (x y : A) : SB x y ↔ nm x = nm y := (nm_eq_iff hw x y).symm

theorem ASS_iff {f g e e' : A} (hf : SFactOf f e) (hg : SFactOf g e') :
    ASS f g ↔ symN f = symN g := by
  obtain ⟨s, hs⟩ := hw.sym_ex f e hf
  obtain ⟨t, ht⟩ := hw.sym_ex g e' hg
  rw [symN_eq hw hs, symN_eq hw ht, ← SB_iff hw]
  constructor
  · intro h; exact h s t ⟨hs, ht⟩
  · intro h s' t' ⟨hs', ht'⟩
    rw [hw.sym_fun f s' s hs' hs, hw.sym_fun g t' t ht' ht]; exact h

omit hw in
theorem ASA_iff (f g : A) : ASA f g ↔ argSet f = argSet g := by
  unfold ASA argSet
  constructor
  · intro h; ext p; simp only [mem_tS]; exact h p
  · intro h p; have := Finset.ext_iff.mp h p; simpa only [mem_tS, aT, tT] using this

omit hw in
theorem AST_iff (e d : A) : AST e d ↔ tupSet e = tupSet d := by
  unfold AST tupSet
  constructor
  · intro h; ext p; simp only [mem_tS]; exact h p
  · intro h p; have := Finset.ext_iff.mp h p; simpa only [mem_tS, aT, tT] using this

variable {q0 : A} (hq0 : SQry q0)
include hq0

theorem wfs_iff : (ASafe q0 ∧ ANodup q0 ∧ AArity A ∧ AExar q0) ↔ WFs q0 := by
  unfold WFs
  apply and_congr
  · constructor
    · intro h p hp
      obtain ⟨x, hx⟩ := mem_tS.mp hp
      obtain ⟨f, hf, p', y, hy, hb⟩ := h p x hx
      refine ⟨f, hf, p', mem_tS.mpr ⟨y, hy⟩, ?_⟩
      rw [argN, tN_eq (goodT_arg hw f) hy, tupN, tN_eq (goodT_tup hw q0) hx]
      exact (SB_iff hw y x).mp hb
    · intro h p x hx
      obtain ⟨f, hf, p', hp', he⟩ := h p (mem_tS.mpr ⟨x, hx⟩)
      obtain ⟨y, hy⟩ := mem_tS.mp hp'
      refine ⟨f, hf, p', y, hy, (SB_iff hw y x).mpr ?_⟩
      rw [argN, tN_eq (goodT_arg hw f) hy, tupN, tN_eq (goodT_tup hw q0) hx] at he
      exact he
  apply and_congr
  · constructor
    · intro h p hp p' hp' he
      obtain ⟨x, hx⟩ := mem_tS.mp hp
      obtain ⟨x', hx'⟩ := mem_tS.mp hp'
      rw [tupN, tN_eq (goodT_tup hw q0) hx, tupN, tN_eq (goodT_tup hw q0) hx'] at he
      exact h p p' x x' ⟨hx, hx', (SB_iff hw x x').mpr he⟩
    · intro h p p' x x' ⟨hx, hx', hb⟩
      refine h p (mem_tS.mpr ⟨x, hx⟩) p' (mem_tS.mpr ⟨x', hx'⟩) ?_
      rw [tupN, tN_eq (goodT_tup hw q0) hx, tupN, tN_eq (goodT_tup hw q0) hx']
      exact (SB_iff hw x x').mp hb
  apply and_congr
  · constructor
    · intro h f e g e' he hf he' hg hs
      exact (ASA_iff f g).mp (h f e g e' ⟨he, hf, he', hg, (ASS_iff hw hf hg).mpr hs⟩)
    · intro h f e g e' ⟨he, hf, he', hg, hs⟩
      exact (ASA_iff f g).mpr (h f e g e' he hf he' hg ((ASS_iff hw hf hg).mp hs))
  · exact forall₂_congr fun e _ => AST_iff e q0

theorem condA_iff' (hWF : WFs q0) : ACondA q0 ↔ CondAs q0 := by
  unfold ACondA CondAs
  have htup : ∀ p ∈ tupSet q0, ∀ i : Ix A, p ∈ tupSet i.1 := by
    intro p hp i
    rcases i.2 with h | h
    · rw [qry_unique hw hq0 h]; exact hp
    · rw [hWF.2.2.2 i.1 (Or.inl h)]; exact hp
  constructor
  · intro h p hp
    obtain ⟨x, hx⟩ := mem_tS.mp hp
    obtain ⟨s, p', hall⟩ := h p x hx
    have := fun i : Ix A => hall i.1 i.2
    choose F hF hsym y z hy hz hb using this
    have hsymN : ∀ i, symN (F i) = nm s := by
      intro i
      obtain ⟨s', hs', hb'⟩ := hsym i
      rw [symN_eq hw hs']; exact (SB_iff hw s' s).mp hb'
    have hV : ValidS F := by
      refine ⟨hF, fun i j => ⟨by rw [hsymN i, hsymN j], ?_⟩⟩
      exact hWF.2.2.1 (F i) i.1 (F j) j.1 (by rcases i.2 with h | h <;> simp [ExS, h])
        (hF i) (by rcases j.2 with h | h <;> simp [ExS, h]) (hF j) (by rw [hsymN i, hsymN j])
    refine ⟨F, hV, p', fun i => mem_tS.mpr ⟨y i, hy i⟩, ?_⟩
    funext i
    simp only [colS, tcolS, argN, tupN]
    rw [tN_eq (goodT_arg hw _) (hy i), tN_eq (goodT_tup hw _) (hz i)]
    exact (SB_iff hw _ _).mp (hb i)
  · intro h p x hx
    obtain ⟨F, hV, p', hp', hcol⟩ := h p (mem_tS.mpr ⟨x, hx⟩)
    let i0 : Ix A := ⟨q0, Or.inl hq0⟩
    obtain ⟨s, hs⟩ := hw.sym_ex (F i0) q0 (hV.1 i0)
    refine ⟨s, p', fun i hi => ?_⟩
    let ii : Ix A := ⟨i, hi⟩
    obtain ⟨s', hs'⟩ := hw.sym_ex (F ii) i (hV.1 ii)
    obtain ⟨y, hy⟩ := mem_tS.mp (hp' ii)
    obtain ⟨z, hz⟩ := mem_tS.mp (htup p (mem_tS.mpr ⟨x, hx⟩) ii)
    refine ⟨F ii, hV.1 ii, ⟨s', hs', (SB_iff hw _ _).mpr ?_⟩, y, z, hy, hz, (SB_iff hw _ _).mpr ?_⟩
    · rw [← symN_eq hw hs', ← symN_eq hw hs, (hV.2 ii i0).1]
    · have := congrFun hcol ii
      simp only [colS, tcolS, argN, tupN] at this
      rwa [tN_eq (goodT_arg hw _) hy, tN_eq (goodT_tup hw _) hz] at this

end ALevel

end Gen
