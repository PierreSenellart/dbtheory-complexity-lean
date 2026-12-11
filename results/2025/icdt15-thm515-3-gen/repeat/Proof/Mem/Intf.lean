import Proof.Mem.PsiFwd

/-!
# First-order shaped conditions

The conditions of `PD.Psi` restated with quantifiers over positions only, and with the
description `PD` accessed only through ten predicates (`Intf`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Mem

open Problem

variable {W : Type}

/-- The predicates through which the first-order kernel sees a description. -/
structure Intf (W : Type) where
  iq : W → Prop
  ic : W → Prop
  ip : W → Prop
  inn : W → Prop
  itl : W → W → Prop
  ial : W → W → Prop
  iarg : W → W → Prop
  same : W → W → Prop
  teq : W → W → Prop
  aeq : W → W → Prop

namespace PD

variable (P : PD W)

/-- The interface of a description. -/
def intf : Intf W where
  iq h := h = P.hq
  ic h := h = P.hc
  ip h := h ∈ P.pos
  inn h := h ∈ P.neg
  itl h t := t ∈ P.tl h
  ial h s := s ∈ P.al h
  iarg s b := b ∈ P.args s
  same p q := P.val p = P.val q
  teq t t' := P.tIdx t = P.tIdx t'
  aeq b b' := P.aIdx b = P.aIdx b'

@[simp] theorem intf_iq (h : W) : P.intf.iq h ↔ h = P.hq := Iff.rfl
@[simp] theorem intf_ic (h : W) : P.intf.ic h ↔ h = P.hc := Iff.rfl
@[simp] theorem intf_ip (h : W) : P.intf.ip h ↔ h ∈ P.pos := Iff.rfl
@[simp] theorem intf_inn (h : W) : P.intf.inn h ↔ h ∈ P.neg := Iff.rfl
@[simp] theorem intf_itl (h t : W) : P.intf.itl h t ↔ t ∈ P.tl h := Iff.rfl
@[simp] theorem intf_ial (h s : W) : P.intf.ial h s ↔ s ∈ P.al h := Iff.rfl
@[simp] theorem intf_iarg (s b : W) : P.intf.iarg s b ↔ b ∈ P.args s := Iff.rfl
@[simp] theorem intf_same (p q : W) : P.intf.same p q ↔ P.val p = P.val q := Iff.rfl
@[simp] theorem intf_teq (t t' : W) : P.intf.teq t t' ↔ P.tIdx t = P.tIdx t' := Iff.rfl
@[simp] theorem intf_aeq (b b' : W) : P.intf.aeq b b' ↔ P.aIdx b = P.aIdx b' := Iff.rfl

end PD

namespace Intf

variable (I : Intf W)

/-- Equal arities. -/
def AritEq (s t : W) : Prop :=
  (∀ b, I.iarg s b → ∃ b', I.iarg t b' ∧ I.aeq b b') ∧
    (∀ b', I.iarg t b' → ∃ b, I.iarg s b ∧ I.aeq b b')

/-- Equal tuple lengths. -/
def TupEq (h h' : W) : Prop :=
  (∀ t, I.itl h t → ∃ t', I.itl h' t' ∧ I.teq t t') ∧
    (∀ t', I.itl h' t' → ∃ t, I.itl h t ∧ I.teq t t')

/-- Annotated atom positions. -/
def Annot (hq t : W) : Prop := I.ial hq t ∨ ∃ e, (I.ip e ∨ I.inn e) ∧ I.ial e t

/-- Argument positions of the query. -/
def QArg (hq w : W) : Prop := ∃ s, I.ial hq s ∧ I.iarg s w

end Intf

namespace PD

variable (P : PD W) (hP : P.Good)

include hP

theorem mem_args_iff {s b : W} : b ∈ P.args s ↔ ∃ (i : ℕ) (hi : i < (P.args s).length),
    (P.args s)[i] = b := by
  constructor
  · intro h; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact List.getElem_mem hi

theorem aritEq_iff (s t : W) : P.intf.AritEq s t ↔ (P.args s).length = (P.args t).length := by
  simp only [Intf.AritEq, intf]
  constructor
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      obtain ⟨b', hb', he⟩ := h1 ((P.args s)[(P.args t).length]) (List.getElem_mem hlt)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb'
      rw [hP.aIdx_get, hP.aIdx_get] at he
      omega
    · by_contra hlt
      push Not at hlt
      obtain ⟨b, hb, he⟩ := h2 ((P.args t)[(P.args s).length]) (List.getElem_mem hlt)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      rw [hP.aIdx_get, hP.aIdx_get] at he
      omega
  · intro hl
    refine ⟨fun b hb => ?_, fun b' hb' => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      exact ⟨(P.args t)[i]'(by omega), List.getElem_mem _, by rw [hP.aIdx_get, hP.aIdx_get]⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb'
      exact ⟨(P.args s)[i]'(by omega), List.getElem_mem _, by rw [hP.aIdx_get, hP.aIdx_get]⟩

theorem tupEq_iff (h h' : W) : P.intf.TupEq h h' ↔ (P.tl h).length = (P.tl h').length := by
  simp only [Intf.TupEq, intf]
  constructor
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      obtain ⟨b', hb', he⟩ := h1 ((P.tl h)[(P.tl h').length]) (List.getElem_mem hlt)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb'
      rw [hP.tIdx_get, hP.tIdx_get] at he
      omega
    · by_contra hlt
      push Not at hlt
      obtain ⟨b, hb, he⟩ := h2 ((P.tl h')[(P.tl h).length]) (List.getElem_mem hlt)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      rw [hP.tIdx_get, hP.tIdx_get] at he
      omega
  · intro hl
    refine ⟨fun b hb => ?_, fun b' hb' => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      exact ⟨(P.tl h')[i]'(by omega), List.getElem_mem _, by rw [hP.tIdx_get, hP.tIdx_get]⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb'
      exact ⟨(P.tl h)[i]'(by omega), List.getElem_mem _, by rw [hP.tIdx_get, hP.tIdx_get]⟩

/-- Statements about aligned arguments. -/
theorem aligned_args_iff (s t : W) (Q : W → W → Prop) :
    (∀ (j : ℕ) (hj : j < (P.args s).length) (hj' : j < (P.args t).length),
      Q ((P.args s)[j]) ((P.args t)[j])) ↔
    ∀ b b', b ∈ P.args s → b' ∈ P.args t → P.aIdx b = P.aIdx b' → Q b b' := by
  constructor
  · intro h b b' hb hb' he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb'
    rw [hP.aIdx_get, hP.aIdx_get] at he
    subst he
    exact h i hi hj
  · intro h j hj hj'
    exact h _ _ (List.getElem_mem _) (List.getElem_mem _) (by rw [hP.aIdx_get, hP.aIdx_get])

theorem aligned_tl_iff (h h' : W) (Q : W → W → Prop) :
    (∀ (j : ℕ) (hj : j < (P.tl h).length) (hj' : j < (P.tl h').length),
      Q ((P.tl h)[j]) ((P.tl h')[j])) ↔
    ∀ t t', t ∈ P.tl h → t' ∈ P.tl h' → P.tIdx t = P.tIdx t' → Q t t' := by
  constructor
  · intro hq t t' ht ht' he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht'
    rw [hP.tIdx_get, hP.tIdx_get] at he
    subst he
    exact hq i hi hj
  · intro hq j hj hj'
    exact hq _ _ (List.getElem_mem _) (List.getElem_mem _) (by rw [hP.tIdx_get, hP.tIdx_get])

end PD

end Mem
