import Proof.Arith
import Spec

/-!
# The certificate, semantically

The steps of the certificate in the shape the first-order kernel checks them (ripple-carry
additions with guessed carries), their equivalence with the arithmetic steps of
`Proof.Arith`, and the resulting characterization of `Spec.SIsYes` on well-formed
finite structures.
-/

namespace DCProof

open DescriptiveComplexity FirstOrder Language Structure Spec

open Classical

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ### Steps in kernel shape -/

section Bridge

variable {A St : Type} [Finite A] [Finite St] {Le : A → A → Prop} {Posn : A → Prop}
  {SLe : St → St → Prop}

/-- A step of the long division in the shape of the kernel: with digit `1`, the new
remainder plus the denominator is the shifted incoming remainder (with its top bit as
carry-out); with digit `0`, the new remainder is the shifted incoming remainder, which
does not overflow; and the new remainder is below the denominator. -/
def KStep (Le : A → A → Prop) (Posn : A → Prop) (SLe : St → St → Prop) (nb db : A → Prop)
    (R C : St → A → Prop) (Q : St → Prop) (s : St) : Prop :=
  (Q s → RippleOK Le Posn (R s) db (shiftUp Le Posn (prevRem SLe nb R s)) (C s) False
      (topBit Le Posn (prevRem SLe nb R s))) ∧
  (¬ Q s → (∀ p, Posn p → (R s p ↔ shiftUp Le Posn (prevRem SLe nb R s) p)) ∧
      ¬ topBit Le Posn (prevRem SLe nb R s)) ∧
  binNum Le Posn (R s) < binNum Le Posn db

theorem kstep_sound (hlin : IsLinOrd Le) (hne : ∃ p, Posn p) {nb db : A → Prop}
    {R C : St → A → Prop} {Q : St → Prop} {s : St}
    (h : KStep Le Posn SLe nb db R C Q s) : StepOK Le Posn SLe nb db R Q s := by
  refine ⟨?_, h.2.2⟩
  have hsh := binNum_shiftUp hlin rfl (prevRem SLe nb R s) (Posn := Posn)
  by_cases hq : Q s
  · have hr := ripple_sound hlin rfl hne (h.1 hq)
    rw [if_pos hq]
    simp only [if_false, add_zero] at hr
    omega
  · obtain ⟨hbits, htop⟩ := h.2.1 hq
    rw [if_neg hq, binNum_congr_on hbits]
    rw [if_neg htop] at hsh
    omega

theorem kstep_complete (hlin : IsLinOrd Le) (hne : ∃ p, Posn p) {nb db : A → Prop}
    {R : St → A → Prop} {Q : St → Prop} {s : St}
    (h : StepOK Le Posn SLe nb db R Q s) :
    KStep Le Posn SLe nb db R (fun s => carryOf Le Posn (R s) db False) Q s := by
  have hsh := binNum_shiftUp hlin rfl (prevRem SLe nb R s) (Posn := Posn)
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun hq => ?_, fun hq => ?_, h2⟩
  · rw [if_pos hq] at h1
    refine ripple_complete hlin rfl hne ?_
    simp only [if_false, add_zero]
    omega
  · rw [if_neg hq, add_zero] at h1
    have hlt : binNum Le Posn (R s) < 2 ^ ({p | Posn p} : Set A).ncard :=
      lt_trans h2 (binNum_lt_two_pow hlin _ Posn rfl db)
    have heq : binNum Le Posn (shiftUp Le Posn (prevRem SLe nb R s)) +
        2 ^ ({p | Posn p} : Set A).ncard * (if topBit Le Posn (prevRem SLe nb R s) then 1 else 0)
        = binNum Le Posn (R s) + 2 ^ ({p | Posn p} : Set A).ncard * (if False then 1 else 0) := by
      rw [if_false, mul_zero, add_zero]
      omega
    obtain ⟨hv, htop⟩ := eq_of_add_two_pow
      (binNum_lt_two_pow hlin _ Posn rfl _) hlt heq
    refine ⟨fun p hp => ?_, fun ht => htop.mp ht⟩
    exact (binNum_inj_on hlin _ Posn rfl _ _ hv p hp).symm

variable {Ent : A → Prop} {rLe : St → St → Prop}

/-- A step of the running totals in the shape of the kernel. -/
def KChain (rLe : St → St → Prop) (Le : A → A → Prop) (Ent : A → Prop) (Cut : A → Prop)
    (Q T D : A → St → Prop) (a : A) : Prop :=
  RippleOK rLe (fun _ => True) (prevTot Le Ent T a) (fun s => Cut a ∧ Q a s) (T a) (D a)
    (Cut a) False

theorem binNum_and_left {B : Type} {Le' : B → B → Prop} {P : B → Prop} (c : Prop)
    (b : B → Prop) : binNum Le' P (fun s => c ∧ b s) = if c then binNum Le' P b else 0 := by
  by_cases hc : c
  · rw [if_pos hc]
    exact binNum_congr fun s => and_iff_right hc
  · rw [if_neg hc]
    rw [binNum_congr (b' := fun _ => False) fun s => iff_false_intro fun h => hc h.1]
    exact binNum_bot _ _

theorem kchain_sound [Nonempty St] (hrlin : IsLinOrd rLe) {Cut : A → Prop}
    {Q T D : A → St → Prop} {a : A} (h : KChain rLe Le Ent Cut Q T D a) :
    ChainOK rLe Le Ent Cut (fun a => binNum rLe (fun _ => True) (Q a) + 1) T a := by
  have hr := ripple_sound hrlin rfl ⟨Classical.arbitrary St, trivial⟩ h
  rw [binNum_and_left] at hr
  unfold ChainOK
  by_cases hc : Cut a
  · simp only [if_pos hc, if_false, mul_zero, add_zero] at hr ⊢
    omega
  · simp only [if_neg hc, if_false, mul_zero, add_zero] at hr ⊢
    exact hr

theorem kchain_complete [Nonempty St] (hrlin : IsLinOrd rLe) {Cut : A → Prop}
    {Q T : A → St → Prop} {a : A}
    (h : ChainOK rLe Le Ent Cut (fun a => binNum rLe (fun _ => True) (Q a) + 1) T a) :
    KChain rLe Le Ent Cut Q T (fun a => carryOf rLe (fun _ => True) (prevTot Le Ent T a)
      (fun s => Cut a ∧ Q a s) (Cut a)) a := by
  refine ripple_complete hrlin rfl ⟨Classical.arbitrary St, trivial⟩ ?_
  rw [binNum_and_left]
  unfold ChainOK at h
  by_cases hc : Cut a
  · simp only [if_pos hc, if_false, mul_zero, add_zero] at h ⊢
    omega
  · simp only [if_neg hc, if_false, mul_zero, add_zero] at h ⊢
    exact h

end Bridge

/-! ### Binary numbers: nonzero and equal, bitwise -/

section Bits

variable {A : Type} [Finite A] {Le : A → A → Prop} {Posn : A → Prop}

theorem one_le_binNum_iff (hlin : IsLinOrd Le) (b : A → Prop) :
    1 ≤ binNum Le Posn b ↔ ∃ p, Posn p ∧ b p := by
  constructor
  · intro h
    by_contra hno
    push Not at hno
    rw [binNum_congr_on (b' := fun _ => False) fun p hp => iff_false_intro (hno p hp),
      binNum_bot] at h
    omega
  · rintro ⟨p, hp, hb⟩
    by_contra hlt
    have h0 : binNum Le Posn b = binNum Le Posn (fun _ => False) := by
      rw [binNum_bot]; omega
    exact (binNum_inj_on hlin _ Posn rfl _ _ h0 p hp).mp hb

theorem binNum_eq_iff (hlin : IsLinOrd Le) (b b' : A → Prop) :
    binNum Le Posn b = binNum Le Posn b' ↔ ∀ p, Posn p → (b p ↔ b' p) :=
  ⟨fun h => binNum_inj_on hlin _ Posn rfl b b' h, fun h => binNum_congr_on h⟩

theorem binNum_lt_iff' (hlin : IsLinOrd Le) (b b' : A → Prop) :
    binNum Le Posn b < binNum Le Posn b' ↔
      ∃ p, Posn p ∧ ¬b p ∧ b' p ∧ ∀ q, Posn q → Le p q → q ≠ p → (b q ↔ b' q) :=
  binNum_lt_iff hlin _ Posn rfl b b'

end Bits

/-! ### The instances -/

section Instances

variable {A : Type} [Spec.L.Structure A]

theorem wf_facts (h : A ⊨ wfSentence) :
    IsLinOrd (DCLe (A := A)) ∧ ∀ x : A, DCPosn x → ¬ DCEntry x := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_sup,
    Formula.realize_not, Formula.realize_equal, Term.realize_var, Sum.elim_inr] at h
  obtain ⟨h1, h2, h3, h4, -, h6, -⟩ := h
  refine ⟨⟨fun a => h1 (fun _ => a), fun a b c hab hbc => h2 ![a, b, c] hab hbc,
    fun a b hab hba => h3 ![a, b] hab hba, fun a b => h4 ![a, b]⟩, fun x hp he => ?_⟩
  exact (h6 (fun _ => x)).2.2 ⟨he, hp⟩

/-- Well-formedness, first-order. -/
def WFForm (A : Type) [Spec.L.Structure A] : Prop :=
  (∀ a : A, DCEntry a → ∀ v, DCVar v → DCInX a v → DCInY a v) ∧
  (∀ a : A, DCEntry a → ∃ p, DCPosn p ∧ DCBitC a p) ∧
  (∀ a : A, DCEntry a → ∃ p, DCPosn p ∧ DCBitD a p) ∧
  (∀ a b : A, DCEntry a → DCEntry b → (∀ v, DCVar v → (DCInX a v ↔ DCInX b v)) →
    (∀ v, DCVar v → (DCInY a v ↔ DCInY b v)) →
    (∀ p, DCPosn p → (DCBitC a p ↔ DCBitC b p)) → a = b)

theorem swf_iff [Finite A] (hlin : IsLinOrd (DCLe (A := A))) : SWellFormed A ↔ WFForm A := by
  unfold SWellFormed WFForm boundOf denOf
  simp only [one_le_binNum_iff hlin, binNum_eq_iff hlin]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun a ha => (h1 a ha).1, fun a ha => (h1 a ha).2.1, fun a ha => (h1 a ha).2.2, h2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun a ha => ⟨h1 a ha, h2 a ha, h3 a ha⟩, h4⟩

/-- The entries cut by `V`: `X ⊆ V` and `Y ⊈ V`. -/
def CutV (V : A → Prop) (a : A) : Prop :=
  DCEntry a ∧ (∀ v, DCVar v → DCInX a v → V v) ∧ ¬ ∀ v, DCVar v → DCInY a v → V v

theorem not_sdelta_iff :
    ¬ SDelta A deltaOf ↔ ∃ V : A → Prop, (∀ v, V v → DCVar v) ∧ (∃ v, DCVar v ∧ ¬ V v) ∧
      ∑ᶠ a ∈ {a | CutV V a}, deltaOf a < 1 := by
  have hnn : ∀ a : A, DCEntry a → 0 ≤ deltaOf a := fun a _ => by
    unfold deltaOf; positivity
  unfold SDelta
  constructor
  · intro h
    by_contra hno
    refine h ⟨hnn, fun V h1 h2 => ?_⟩
    by_contra hlt
    exact hno ⟨V, h1, h2, not_le.mp hlt⟩
  · rintro ⟨V, h1, h2, h3⟩ ⟨-, h⟩
    exact absurd (h V h1 h2) (not_le.mpr h3)

/-- What the kernel checks, semantically. -/
def Sem (V : A → Prop) (R C : A → A × A → A → Prop) (Q T D : A → A × A → Prop) : Prop :=
  WFForm A ∧ (∀ v, V v → DCVar v) ∧ (∃ v, DCVar v ∧ ¬ V v) ∧
  (∀ a, CutV V a → ∀ s, KStep DCLe DCPosn (lexRel DCLe DCLe) (DCBitN a) (DCBitD a) (R a) (C a)
    (Q a) s) ∧
  (∀ a, DCEntry a → KChain (fun t u => lexRel DCLe DCLe u t) DCLe DCEntry (CutV V) Q T D a)

theorem sIsYes_iff_sem [Finite A] (hwf : A ⊨ wfSentence) :
    SIsYes A ↔ ∃ V R C Q T D, Sem (A := A) V R C Q T D := by
  obtain ⟨hlin, hdisj⟩ := wf_facts hwf
  have hslin : IsLinOrd (lexRel (DCLe (A := A)) DCLe) := isLinOrd_lexRel hlin hlin
  have hrlin : IsLinOrd (fun t u => lexRel (DCLe (A := A)) DCLe u t) := hslin.reverse
  unfold SIsYes
  rw [swf_iff hlin, not_sdelta_iff]
  constructor
  · rintro ⟨hwff, V, hV1, hV2, hsum⟩
    have hcut : ∀ a, CutV V a → DCEntry a := fun a ha => ha.1
    have hd : ∀ a, CutV V a → 1 ≤ binNum DCLe DCPosn (DCBitD a) := fun a ha =>
      (one_le_binNum_iff hlin _).mpr (hwff.2.2.1 a ha.1)
    obtain ⟨R, Q, T, hR, hT⟩ := (cut_sum_lt_one_iff hlin (fun a hp he => hdisj a hp he) hcut
      (nb := fun a => DCBitN a) hd).mp hsum
    have : Nonempty A := by
      obtain ⟨v, -⟩ := hV2
      exact ⟨v⟩
    refine ⟨V, R, fun a s => carryOf DCLe DCPosn (R a s) (DCBitD a) False, Q, T,
      fun a => carryOf (fun t u => lexRel DCLe DCLe u t) (fun _ => True)
        (prevTot DCLe DCEntry T a) (fun s => CutV V a ∧ Q a s) (CutV V a),
      hwff, hV1, hV2, fun a ha s => ?_, fun a ha => ?_⟩
    · exact kstep_complete hlin ((hwff.2.2.1 a ha.1).imp (fun _ h => h.1)) (hR a ha s)
    · exact kchain_complete hrlin (hT a ha)
  · rintro ⟨V, R, C, Q, T, D, hwff, hV1, hV2, hstep, hchain⟩
    refine ⟨hwff, V, hV1, hV2, ?_⟩
    have hcut : ∀ a, CutV V a → DCEntry a := fun a ha => ha.1
    have hd : ∀ a, CutV V a → 1 ≤ binNum DCLe DCPosn (DCBitD a) := fun a ha =>
      (one_le_binNum_iff hlin _).mpr (hwff.2.2.1 a ha.1)
    have : Nonempty A := by
      obtain ⟨v, -⟩ := hV2
      exact ⟨v⟩
    exact (cut_sum_lt_one_iff hlin (fun a hp he => hdisj a hp he) hcut
      (nb := fun a => DCBitN a) hd).mpr ⟨R, Q, T,
        fun a ha s => kstep_sound hlin ((hwff.2.2.1 a ha.1).imp (fun _ h => h.1))
          (hstep a ha s),
        fun a ha => kchain_sound hrlin (hchain a ha)⟩

end Instances

end DCProof
