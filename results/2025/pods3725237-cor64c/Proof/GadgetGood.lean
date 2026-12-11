import Proof.Gadget

/-!
# The gadget satisfies the conditions of the framework
-/

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

namespace PQ

open PF PF.Gadget

section

variable {A : Type} [(Language.qbf 2).Structure A] [LinearOrder A]

@[simp] theorem realize_sdom (m : Mode) (w : Fin 3 → A) :
    (sdom m).Realize w ↔ match m with
      | .pu => QCl (w 0) ∧ QPos (w 0) (w 1) ∧ QBlk 0 (w 1)
      | .pe => QCl (w 0) ∧ QPos (w 0) (w 1) ∧ QBlk 1 (w 1)
      | .ng => QCl (w 0) ∧ QNeg (w 0) (w 1) := by
  cases m <;> simp [sdom, and_assoc]

@[simp] theorem realize_neqIf (m m' : Mode) (w : Fin 3 → A) :
    (neqIf m m').Realize w ↔ (m = m' → w 1 ≠ w 2) := by
  unfold neqIf; split_ifs with h <;> simp [h]

end

set_option maxHeartbeats 4000000 in
theorem disj_ok (A : Type) [(Language.qbf 2).Structure A] [LinearOrder A] (a₁ a₂ : AK)
    (w₁ w₂ : Fin 3 → A) (hd : G.d1 (G.src a₁).1 = true)
    (hs : (G.src a₁).1 = (G.src a₂).1)
    (hsw : ∀ i : Fin 3, i.val < G.var_ar (G.src a₁).1 → w₁ ((G.src a₁).2 i) = w₂ ((G.src a₂).2 i))
    (ht : (G.tgt a₁).1 = (G.tgt a₂).1)
    (l : LK) (σ₁ σ₂ : Sel) (hl₁ : (l, σ₁) ∈ G.letsK a₁) (hl₂ : (l, σ₂) ∈ G.letsK a₂)
    (hlw : ∀ i : Fin 3, i.val < G.let_ar l → w₁ (σ₁ i) = w₂ (σ₂ i)) :
    a₁ = a₂ ∧ ∀ i : Fin 3, i.val < G.atom_ar a₁ → w₁ i = w₂ i := by
  cases a₁ <;> simp only [G, Bool.false_eq_true] at hd <;> cases a₂ <;>
    simp only [G, reduceCtorEq, VK.s.injEq] at hs ht <;>
    simp only [G, letsK, List.mem_cons, List.mem_nil_iff, Option.toList, Prod.mk.injEq,
      or_false, reduceCtorEq, false_and, and_false, or_self] at hl₁ hl₂
  all_goals (casesm* _ ∨ _, _ ∧ _)
  all_goals subst_vars
  all_goals try (exfalso; simp_all; done)
  all_goals
    refine ⟨rfl, fun i hi => ?_⟩
    have s' := hsw i
    have l' := hlw i
    fin_cases i <;> simp_all [G, k1, k2]

theorem src_ok (A : Type) [(Language.qbf 2).Structure A] [LinearOrder A] (a : AK)
    (w w' : Fin 3 → A) (hd : (G.adom a).Realize w)
    (hw : ∀ i : Fin 3, i.val < G.var_ar (G.src a).1 → w' i = w ((G.src a).2 i)) :
    (G.vdom (G.src a).1).Realize w' := by
  have h0 := hw 0
  have h1 := hw 1
  cases a <;> (try rename_i m; cases m) <;> simp_all [G]

theorem tgt_ok (A : Type) [(Language.qbf 2).Structure A] [LinearOrder A] (a : AK)
    (w w' : Fin 3 → A) (hd : (G.adom a).Realize w)
    (hw : ∀ i : Fin 3, i.val < G.var_ar (G.tgt a).1 → w' i = w ((G.tgt a).2 i)) :
    (G.vdom (G.tgt a).1).Realize w' := by
  have h0 := hw 0
  have h1 := hw 1
  cases a <;> (try rename_i m; cases m) <;> simp_all [G, k1]

theorem endp (a : AK) : G.d1 (G.src a).1 = G.d1 (G.tgt a).1 := by
  cases a <;> rfl

theorem ldom_ok (A : Type) [(Language.qbf 2).Structure A] [LinearOrder A] (l : LK)
    (w : Fin 3 → A) : (G.ldom l).Realize w := by
  simp [G]

theorem good : G.Good :=
  { src_ok := fun A _ _ a w w' _ hd hw _ => src_ok A a w w' hd hw
    tgt_ok := fun A _ _ a w w' _ hd hw _ => tgt_ok A a w w' hd hw
    l1_ok := fun A _ _ _ _ w' _ _ _ _ => ldom_ok A _ w'
    l2_ok := fun A _ _ _ _ _ _ w' _ _ _ _ _ => ldom_ok A _ w'
    endp := endp
    disj_ok := fun A _ _ a₁ a₂ w₁ w₂ _ _ _ _ hd hs hsw ht _ l σ₁ σ₂ hl₁ hl₂ hlw =>
      disj_ok A a₁ a₂ w₁ w₂ hd hs hsw ht l σ₁ σ₂ hl₁ hl₂ hlw }

end PQ
