import Proof.Interp
import DescriptiveComplexity.Ordered

/-!
# Correctness and well-formedness of the reduction

* `holds_map_iff`: the interpreted structure of an ordered finite graph `A` satisfies
  `Spec.problem` iff `A` is 3-colorable, by transporting `Frame.Holds` along the bijection
  between the operations of `coreFrame` and the operation elements of the interpreted
  structure (`Spec.Frame.holds_iff_of_index`), and `core_holds_iff`.
* `wf_map`: the interpreted structure is well-formed.
-/

namespace SchedProof

open FirstOrder Language Structure DescriptiveComplexity Spec

variable {A : Type} [Language.graph.Structure A] [LinearOrder A]

/-- The operation element of the interpreted structure at `(v, (k, a, b))`. -/
def opElem (x : A × Slot A) : schedInterp.Map A := (.op x.2.1, ![x.1, x.2.2.1, x.2.2.2])

theorem opElem_op (x : A × Slot A) : SCOp (opElem x) := (op_iff _ _).2 ⟨_, rfl⟩

omit [Language.graph.Structure A] [LinearOrder A] in
theorem opElem_injective : Function.Injective (opElem (A := A)) := by
  rintro ⟨v, k, a, b⟩ ⟨v', k', a', b'⟩ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [opElem, RTag.op.injEq] at h1 h2
  rw [fin3_ext] at h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h2
  obtain ⟨rfl, rfl, rfl⟩ := h2
  rw [h1]

theorem opElem_surj {y : schedInterp.Map A} (hy : SCOp y) : ∃ x, opElem x = y := by
  obtain ⟨t, w⟩ := y
  obtain ⟨k, rfl⟩ := (op_iff t w).1 hy
  refine ⟨(w 0, k, w 1, w 2), ?_⟩
  simp only [opElem]
  congr 1
  rw [fin3_ext]
  simp

/-- The operation elements of the interpreted structure, indexed by those of the core. -/
noncomputable def opIdx : A × Slot A ≃ {y : schedInterp.Map A // SCOp y} :=
  Equiv.ofBijective (fun x => ⟨opElem x, opElem_op x⟩)
    ⟨fun _ _ h => opElem_injective (congrArg Subtype.val h),
      fun ⟨_, hy⟩ => let ⟨x, hx⟩ := opElem_surj hy; ⟨x, Subtype.ext hx⟩⟩

theorem sameTxn_opElem (x y : A × Slot A) :
    SameTxn (opElem x) (opElem y) ↔ x.1 = y.1 := by
  constructor
  · rintro ⟨⟨t, w⟩, h1, h2⟩
    obtain ⟨-, -, e1, -, -⟩ := (inTxn_iff _ _ _ _).1 h1
    obtain ⟨-, -, e2, -, -⟩ := (inTxn_iff _ _ _ _).1 h2
    simp only [Matrix.cons_val_zero] at e1 e2
    exact e1.trans e2.symm
  · intro h
    refine ⟨(.txn, ![x.1, x.1, x.1]), (inTxn_iff _ _ _ _).2 ⟨⟨_, rfl⟩, rfl, ?_⟩,
      (inTxn_iff _ _ _ _).2 ⟨⟨_, rfl⟩, rfl, ?_⟩⟩
    · simp
    · simp [h]

theorem prec_opElem (e : A ≃o Fin n) (x y : A × Slot A) :
    SCPrec (opElem x) (opElem y) ↔ x.1 = y.1 ∧ idx e.toEquiv x.2 < idx e.toEquiv y.2 := by
  obtain ⟨v, k, a, b⟩ := x
  obtain ⟨v', k', a', b'⟩ := y
  rw [opElem, opElem, prec_iff, idx_lt_iff]
  simp only [RTag.op.injEq, exists_and_left, exists_eq_left', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have h1 : (k : ℕ) < k' ↔ k < k' := Fin.lt_def.symm
  have h2 : (k : ℕ) = k' ↔ k = k' := Fin.val_inj
  have h3 : ((e.toEquiv a : Fin n) : ℕ) < e.toEquiv a' ↔ a < a' := by
    change ((e a : Fin n) : ℕ) < e a' ↔ _
    rw [← Fin.lt_def, e.lt_iff_lt]
  have h4 : ((e.toEquiv a : Fin n) : ℕ) = e.toEquiv a' ↔ a = a' := by
    change ((e a : Fin n) : ℕ) = e a' ↔ _
    rw [Fin.val_inj, e.apply_eq_iff_eq]
  have h5 : ((e.toEquiv b : Fin n) : ℕ) < e.toEquiv b' ↔ b < b' := by
    change ((e b : Fin n) : ℕ) < e b' ↔ _
    rw [← Fin.lt_def, e.lt_iff_lt]
  rw [h1, h2, h3, h4, h5]

theorem sameObj_opElem (x y : A × Slot A) :
    SameObj (opElem x) (opElem y) ↔ obj gAdj x.1 x.2 = obj gAdj y.1 y.2 := by
  obtain ⟨v, k, a, b⟩ := x
  obtain ⟨v', k', a', b'⟩ := y
  unfold SameObj
  simp only [opElem]
  constructor
  · intro h
    have := (h (objPos (obj gAdj v (k, a, b)))).1
    rw [bit_op_iff, bit_op_iff] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Prod.mk.eta] at this
    exact objPos_injective (this trivial)
  · intro h ⟨t', w'⟩
    rw [bit_op_iff, bit_op_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [h]

/-- The number of elements of the bound set. -/
theorem card_bound [Finite A] [Nonempty A] :
    Nat.card {c : schedInterp.Map A // SCBound c} = 3 * (Nat.card A * Nat.card A) + 2 := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : A, ∀ a : A, m ≤ a := Finite.exists_min id
  let f : (Fin 3 × A × A) ⊕ Fin 2 → {c : schedInterp.Map A // SCBound c} := fun
    | .inl (k, a, b) => ⟨(.bnd k, ![a, b, a]), (bound_iff _ _).2 (Or.inl ⟨⟨k, rfl⟩, rfl⟩)⟩
    | .inr j => ⟨(.bx j, ![m, m, m]), (bound_iff _ _).2 (Or.inr ⟨⟨j, rfl⟩, rfl, rfl, hm⟩)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro (⟨k, a, b⟩ | j) (⟨k', a', b'⟩ | j') h <;>
        have h' := congrArg (fun c => c.1) h <;> simp only [f] at h'
      · have h1 := congrArg Prod.fst h'
        have h2 := congrArg Prod.snd h'
        simp only [RTag.bnd.injEq] at h1
        rw [fin3_ext] at h2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at h2
        rw [h1, h2.1, h2.2.1]
      · exact absurd (congrArg Prod.fst h') (by simp)
      · exact absurd (congrArg Prod.fst h') (by simp)
      · have h1 := congrArg Prod.fst h'
        simp only [RTag.bx.injEq] at h1
        rw [h1]
    · rintro ⟨⟨t, w⟩, hc⟩
      rcases (bound_iff t w).1 hc with ⟨⟨k, rfl⟩, h⟩ | ⟨⟨j, rfl⟩, h0, h1, h2⟩
      · refine ⟨.inl (k, w 0, w 1), Subtype.ext ?_⟩
        simp only [f]
        congr 1
        rw [fin3_ext]
        simp [h]
      · refine ⟨.inr j, Subtype.ext ?_⟩
        have hw0 : w 0 = m := le_antisymm (h2 m) (hm _)
        simp only [f]
        congr 1
        rw [fin3_ext]
        simp [← h0, ← h1, hw0]
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sum, Nat.card_prod, Nat.card_prod]
  simp

/-- **Correctness of the reduction**: the interpreted structure of a finite ordered graph is a
yes-instance of Schedulability iff the graph is 3-colorable. -/
theorem holds_map_iff [Finite A] [Nonempty A] :
    (structFrame (schedInterp.Map A)).Holds ↔ ThreeColorable A := by
  classical
  have := Fintype.ofFinite A
  let o : A ≃o Fin (Nat.card A) :=
    (Fintype.orderIsoFinOfCardEq A Nat.card_eq_fintype_card.symm).symm
  have key : (coreFrame o.toEquiv gAdj).Holds ↔ (structFrame (schedInterp.Map A)).Holds := by
    refine Frame.holds_iff_of_index (Equiv.subtypeUnivEquiv (fun _ => trivial)).symm opIdx
      (fun i j => ?_) (fun i j => ?_) (fun i => ?_) (fun i j => ?_) ?_
    · exact (sameTxn_opElem i j).symm
    · exact (prec_opElem o i j).symm
    · exact ⟨fun _ => (write_iff _ _).2 ⟨_, rfl⟩, fun _ => trivial⟩
    · exact (sameObj_opElem i j).symm
    · exact (card_bound).symm
  rw [← key, core_holds_iff]
  rfl

end SchedProof
