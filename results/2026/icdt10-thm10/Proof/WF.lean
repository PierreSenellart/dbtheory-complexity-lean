import Proof.Reduction

/-!
# The interpreted structures are well-formed

`wf_map`: the structure interpreted in a finite ordered graph satisfies `Spec.WF`, so the
reduction lands in `Spec.wellFormed ⊓ Spec.problem`.
-/

namespace SchedProof

open FirstOrder Language Structure DescriptiveComplexity Spec

variable {A : Type} [Language.graph.Structure A] [LinearOrder A]

theorem op_of_prec {x y : schedInterp.Map A} (h : SCPrec x y) : SCOp x ∧ SCOp y := by
  obtain ⟨t, w⟩ := x
  obtain ⟨t', w'⟩ := y
  obtain ⟨k, k', rfl, rfl, -⟩ := (prec_iff _ _ _ _).1 h
  exact ⟨(op_iff _ _).2 ⟨k, rfl⟩, (op_iff _ _).2 ⟨k', rfl⟩⟩

theorem wf_map [Finite A] : WF (schedInterp.Map A) := by
  classical
  have := Fintype.ofFinite A
  let o : A ≃o Fin (Nat.card A) :=
    (Fintype.orderIsoFinOfCardEq A Nat.card_eq_fintype_card.symm).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, w⟩
    rw [txn_iff, op_iff, pos_iff, bound_iff]
    cases t <;> simp <;> first
      | tauto
      | (by_cases hb : w 0 = w 1 ∧ w 1 = w 2 ∧ ∀ a, w 0 ≤ a
         · exact Or.inr hb
         · left
           intro h1 h2
           by_contra hc
           push Not at hc
           exact hb ⟨h1, h2, hc⟩)
  · rintro ⟨t, w⟩ h
    rw [txn_iff] at h
    subst h
    simp [op_iff, pos_iff, bound_iff]
  · rintro ⟨t, w⟩ h
    obtain ⟨k, rfl⟩ := (op_iff _ _).1 h
    simp [pos_iff, bound_iff]
  · rintro ⟨t, w⟩
    rw [pos_iff, bound_iff]
    cases t <;> simp
  · rintro ⟨t, w⟩ ⟨t', w'⟩ h
    obtain ⟨⟨k, rfl⟩, rfl, -⟩ := (inTxn_iff _ _ _ _).1 h
    exact ⟨(op_iff _ _).2 ⟨k, rfl⟩, (txn_iff _ _).2 rfl⟩
  · rintro ⟨t, w⟩ h
    obtain ⟨k, rfl⟩ := (op_iff _ _).1 h
    exact ⟨(.txn, ![w 0, w 0, w 0]), (inTxn_iff _ _ _ _).2 ⟨⟨k, rfl⟩, rfl, by simp, by simp,
      by simp⟩⟩
  · rintro ⟨t, w⟩ ⟨t1, w1⟩ ⟨t2, w2⟩ h1 h2
    obtain ⟨-, rfl, a0, a1, a2⟩ := (inTxn_iff _ _ _ _).1 h1
    obtain ⟨-, rfl, b0, b1, b2⟩ := (inTxn_iff _ _ _ _).1 h2
    change ((RTag.txn, w1) : RTag × (Fin 3 → A)) = (RTag.txn, w2)
    congr 1
    rw [fin3_ext]
    refine ⟨a0.symm.trans b0, ?_, ?_⟩
    · rw [a1, b1, ← a0, ← b0]
    · rw [a2, b2, ← a0, ← b0]
  · rintro ⟨t, w⟩ ⟨t', w'⟩ h
    obtain ⟨k, k', rfl, rfl, h0, -⟩ := (prec_iff _ _ _ _).1 h
    exact ⟨(.txn, ![w 0, w 0, w 0]),
      (inTxn_iff _ _ _ _).2 ⟨⟨k, rfl⟩, rfl, by simp, by simp, by simp⟩,
      (inTxn_iff _ _ _ _).2 ⟨⟨k', rfl⟩, rfl, by simp [h0], by simp, by simp⟩⟩
  · intro x h
    obtain ⟨p, rfl⟩ := opElem_surj (op_of_prec h).1
    have := (prec_opElem o p p).1 h
    exact lt_irrefl _ this.2
  · intro x y z h1 h2
    obtain ⟨p, rfl⟩ := opElem_surj (op_of_prec h1).1
    obtain ⟨q, rfl⟩ := opElem_surj (op_of_prec h1).2
    obtain ⟨r, rfl⟩ := opElem_surj (op_of_prec h2).2
    have g1 := (prec_opElem o p q).1 h1
    have g2 := (prec_opElem o q r).1 h2
    exact (prec_opElem o p r).2 ⟨g1.1.trans g2.1, g1.2.trans g2.2⟩
  · intro x y t hx hy hne
    have hx' : SCOp x := by
      obtain ⟨tx, wx⟩ := x
      obtain ⟨tt, wt⟩ := t
      exact (op_iff _ _).2 ((inTxn_iff _ _ _ _).1 hx).1
    have hy' : SCOp y := by
      obtain ⟨ty, wy⟩ := y
      obtain ⟨tt, wt⟩ := t
      exact (op_iff _ _).2 ((inTxn_iff _ _ _ _).1 hy).1
    obtain ⟨p, rfl⟩ := opElem_surj hx'
    obtain ⟨q, rfl⟩ := opElem_surj hy'
    have hpq : p.1 = q.1 := (sameTxn_opElem p q).1 ⟨t, hx, hy⟩
    have hne' : idx o.toEquiv p.2 ≠ idx o.toEquiv q.2 := by
      intro h
      apply hne
      have h2 := idx_inj h
      obtain ⟨v, s⟩ := p
      obtain ⟨v', s'⟩ := q
      simp only at hpq h2
      rw [hpq, h2]
    rcases lt_or_gt_of_ne hne' with h | h
    · exact Or.inl ((prec_opElem o p q).2 ⟨hpq, h⟩)
    · exact Or.inr ((prec_opElem o q p).2 ⟨hpq.symm, h⟩)
  · rintro ⟨t, w⟩ h
    rw [write_iff] at h
    exact (op_iff _ _).2 h
  · rintro ⟨t, w⟩ ⟨t', w'⟩ h
    by_cases ht : ∃ k, t = .op k
    · obtain ⟨k, rfl⟩ := ht
      rw [bit_op_iff] at h
      refine ⟨(op_iff _ _).2 ⟨k, rfl⟩, ?_⟩
      generalize obj gAdj (w 0) (k, w 1, w 2) = z at h
      rcases z with ⟨k', a, b⟩ | ⟨v, k', a, b⟩ <;> simp only [objPos, Prod.mk.injEq] at h <;>
        obtain ⟨rfl, rfl⟩ := h <;> simp [pos_iff]
    · push Not at ht
      exact absurd h (bit_not_op _ _ _ _ ht)

end SchedProof
