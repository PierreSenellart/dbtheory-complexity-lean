import Proof.Model

/-!
# Reading the interpreted structure back as an instance
-/

namespace Proof

open Problem Classical FirstOrder Language Structure DescriptiveComplexity.SatOcc
open DescriptiveComplexity (RelFOInterpretation)

variable {P : Param} {A : Type} [Language.sat.Structure A] [LinearOrder A]

/-! ### Tags -/

theorem isFactTag_iff (t : TagP P) : IsFactTag P t ↔ tagRank t < NC P + 48 * P.q.length := by
  cases t with
  | cnt i => simp only [IsFactTag, tagRank, true_iff]; have := i.isLt; omega
  | fct h k =>
    simp only [IsFactTag, tagRank, true_iff]
    have := kIdx_lt k; have := h.isLt
    have : 48 * (h : ℕ) + 48 ≤ 48 * P.q.length := by omega
    omega
  | val k => simp only [IsFactTag, tagRank, false_iff, not_lt]; omega

theorem lt_NC_iff (t : TagP P) {i : ℕ} (hi : i ≤ NC P) :
    tagRank t < i ↔ ∃ i' : Fin (NC P), t = .cnt i' ∧ (i' : ℕ) < i := by
  cases t with
  | cnt i' => simp [tagRank]
  | fct h k => simp only [tagRank, reduceCtorEq, false_and, exists_false, iff_false]; omega
  | val k => simp only [tagRank, reduceCtorEq, false_and, exists_false, iff_false]; omega

/-! ### Counting -/

theorem card_filter_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (Q : β → Prop)
    [DecidablePred Q] :
    (Finset.univ.filter fun a => Q (e a)).card = (Finset.univ.filter Q).card := by
  rw [← Finset.card_map e.toEmbedding]
  congr 1
  ext b
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro hb; exact ⟨e.symm b, by simpa using hb, by simp⟩

variable [Finite A] [Nonempty A]

theorem card_rank_lt {i : ℕ} (hi : i ≤ NC P) :
    (Finset.univ.filter fun x : XM P A => tagRank x.1.1 < i).card = i := by
  have : (Finset.univ.filter fun x : XM P A => tagRank x.1.1 < i) =
      (Finset.univ.filter fun i' : Fin (NC P) => (i' : ℕ) < i).map
        ⟨cElem, cElem_injective⟩ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    rw [lt_NC_iff _ hi]
    constructor
    · rintro ⟨i', hx, hi'⟩
      exact ⟨i', hi', (eq_cElem hx).symm⟩
    · rintro ⟨i', hi', rfl⟩
      exact ⟨i', rfl, hi'⟩
  rw [this, Finset.card_map]
  have := Spec.cnt_lt (M := NC P) hi
  simpa [Spec.cnt] using this

theorem NC_le_NN : NC P ≤ NN P A := by
  have := Fintype.card_le_of_injective _ (cElem_injective (P := P) (A := A))
  simpa [NN] using this

theorem rank_lt_iff (j : Fin (NN P A)) {i : ℕ} (hi : i ≤ NC P) :
    tagRank (eo P A j).1.1 < i ↔ (j : ℕ) < i := by
  have hdown : ∀ a b : Fin (NN P A), b ≤ a → tagRank (eo P A a).1.1 < i →
      tagRank (eo P A b).1.1 < i := by
    intro a b hba ha
    exact lt_of_le_of_lt (tagRank_le_of_le P A ((eo P A).monotone hba)) ha
  have hc : (Finset.univ.filter fun a : Fin (NN P A) => tagRank (eo P A a).1.1 < i).card = i :=
    (card_filter_equiv (eo P A).toEquiv (fun x : XM P A => tagRank x.1.1 < i)).trans
      (card_rank_lt hi)
  rw [down_iff _ hdown j, hc]

/-- The counters come first. -/
theorem eo_cnt (i : ℕ) (hi : i < NC P) :
    eo P A ⟨i, lt_of_lt_of_le hi NC_le_NN⟩ = cElem ⟨i, hi⟩ := by
  set j : Fin (NN P A) := ⟨i, lt_of_lt_of_le hi NC_le_NN⟩
  have h1 := (rank_lt_iff j (i := i + 1) hi).mpr (by simp [j])
  have h2 : ¬ tagRank (eo P A j).1.1 < i := fun h =>
    absurd ((rank_lt_iff j hi.le).mp h) (by simp [j])
  obtain ⟨i', he, hi'⟩ := (lt_NC_iff _ hi).mp h1
  have : (i' : ℕ) = i := by
    rw [he] at h2
    simp only [tagRank] at h2
    omega
  rw [eq_cElem he]
  congr 1
  exact Fin.ext this

theorem eo_tag_cnt_iff (k : Fin (NN P A)) (i : Fin (NC P)) :
    (eo P A k).1.1 = .cnt i ↔ (k : ℕ) = i := by
  constructor
  · intro h
    have e1 := eq_cElem h
    rw [← eo_cnt i i.isLt] at e1
    have := (eo P A).injective e1
    rw [this]
  · intro h
    have : k = ⟨i, lt_of_lt_of_le i.isLt NC_le_NN⟩ := Fin.ext h
    rw [this, eo_cnt i i.isLt]
    rfl

theorem rank_ge_of_not_cnt {x : XM P A} (hx : ∀ i, x.1.1 ≠ .cnt i) :
    NC P ≤ ((eo P A).symm x : ℕ) := by
  by_contra h
  push Not at h
  have e1 := eo_cnt (A := A) (P := P) _ h
  have e2 : (⟨((eo P A).symm x : ℕ), lt_of_lt_of_le h NC_le_NN⟩ : Fin (NN P A)) =
      (eo P A).symm x := Fin.ext rfl
  rw [e2, OrderIso.apply_symm_apply] at e1
  exact hx _ (congrArg (fun y : XM P A => y.1.1) e1)

/-- The number of fact elements. -/
noncomputable def mF (P : Param) (A : Type) [Language.sat.Structure A] [LinearOrder A]
    [Finite A] : ℕ :=
  (Finset.univ.filter fun x : XM P A => IsFactTag P x.1.1).card

theorem isFact_eo_iff (j : Fin (NN P A)) : IsFactTag P (eo P A j).1.1 ↔ (j : ℕ) < mF P A := by
  have hdown : ∀ a b : Fin (NN P A), b ≤ a → IsFactTag P (eo P A a).1.1 →
      IsFactTag P (eo P A b).1.1 := by
    intro a b hba ha
    rw [isFactTag_iff] at ha ⊢
    exact lt_of_le_of_lt (tagRank_le_of_le P A ((eo P A).monotone hba)) ha
  have hc : (Finset.univ.filter fun a : Fin (NN P A) => IsFactTag P (eo P A a).1.1).card =
      mF P A :=
    card_filter_equiv (eo P A).toEquiv (fun x : XM P A => IsFactTag P x.1.1)
  rw [down_iff _ hdown j, hc]

/-! ### The bits of tuple entries -/

theorem argBit_cnt (j n : Fin (NC P)) (hn : (n : ℕ) < P.q[cF P].args.length) (y : XM P A) :
    RelMap (Spec.sArgBit P) ![cElem j, cElem n, y] ↔ y = cElem j := by
  rw [relMap_argBit]
  obtain ⟨⟨t, w⟩, hy⟩ := y
  cases t with
  | cnt j' =>
    simp only [cElem, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, argBitF]
    have hw := (dom_cnt (P := P) j' w).mp hy
    subst hw
    split_ifs with h
    · simp only [Formula.realize_top, true_iff]
      rw [h.2]
    · simp only [Formula.realize_bot, false_iff]
      intro he
      apply h
      refine ⟨hn, ?_⟩
      have := congrArg (fun x : XM P A => x.1.1) he
      simp only [Tag.cnt.injEq] at this
      exact this.symm
  | fct h k =>
    simp only [cElem, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, argBitF, Formula.realize_bot, false_iff]
    intro he
    have := congrArg (fun x : XM P A => x.1.1) he
    simp at this
  | val k =>
    simp only [cElem, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, argBitF, Formula.realize_bot, false_iff]
    intro he
    have := congrArg (fun x : XM P A => x.1.1) he
    simp at this

/-- Agreement of coordinates on a pattern. -/
def AgreeC (S : Pat) (a b : Fin 3 → A) : Prop :=
  (S.1 → a 0 = b 0) ∧ (S.2.1 → a 1 = b 1) ∧ (S.2.2 → a 2 = b 2)

theorem decode_projK_iff {S : Pat} {k : Kind} (hS : PatLe S (patK k)) (a b : Fin 3 → A) :
    decode (projK S k) a = projV S (decode k b) ↔ AgreeC S a b := by
  obtain ⟨k1, k2, k3⟩ := k
  obtain ⟨s1, s2, s3⟩ := S
  obtain ⟨h1, h2, h3⟩ := hS
  simp only [patK] at h1 h2 h3
  simp only [decode, projK, projV, AgreeC, Prod.mk.injEq]
  refine and_congr ?_ (and_congr ?_ ?_)
  · cases s1
    · simp [decN]
    · have : k1 ≠ .none := by simpa using h1 rfl
      simp only [↓reduceIte, true_imp_iff]
      exact ⟨fun e => (decN_inj this e).2, fun e => by rw [e]⟩
  · cases s2
    · simp [decL]
    · have : k2 ≠ .none := by simpa using h2 rfl
      simp only [↓reduceIte, true_imp_iff]
      exact ⟨fun e => (decL_inj this e).2, fun e => by rw [e]⟩
  · cases s3
    · simp [decN]
    · have : k3 ≠ .none := by simpa using h3 rfl
      simp only [↓reduceIte, true_imp_iff]
      exact ⟨fun e => (decN_inj this e).2, fun e => by rw [e]⟩

theorem realize_agreeCF (S : Pat) (v : Fin 3 × Fin 3 → A) :
    (agreeCF S).Realize v ↔ AgreeC S (fun c => v (2, c)) (fun c => v (0, c)) := by
  unfold agreeCF AgreeC
  simp only [Formula.realize_inf]
  refine and_congr ?_ (and_congr ?_ ?_) <;> split_ifs <;> simp [*]

theorem argBit_fct {x : XM P A} {h : Fin P.q.length} {k : Kind} (hx : x.1.1 = .fct h k)
    (n : Fin (NC P)) (hn : (n : ℕ) < P.q[h].args.length) (y : XM P A) :
    RelMap (Spec.sArgBit P) ![x, cElem n, y] ↔
      y = valElem (projV (pat P (P.q[h].args[(n : ℕ)])) (decode k x.1.2)) := by
  rw [relMap_argBit]
  obtain ⟨⟨t0, w0⟩, hx0⟩ := x
  simp only at hx
  subst hx
  have hdom := (dom_fct (P := P) h k w0).mp hx0
  have hle : PatLe (pat P (P.q[h].args[(n : ℕ)])) (patK k) := by
    rw [hdom.1]; exact pat_le_shp P (List.getElem_mem _)
  obtain ⟨⟨t, w⟩, hy⟩ := y
  cases t with
  | cnt j' =>
    simp only [cElem, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, argBitF, Formula.realize_bot, false_iff]
    intro he
    have := congrArg (fun x : XM P A => x.1.1) he
    simp [valElem] at this
  | fct h' k' =>
    simp only [cElem, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, argBitF, Formula.realize_bot, false_iff]
    intro he
    have := congrArg (fun x : XM P A => x.1.1) he
    simp [valElem] at this
  | val k'' =>
    rw [valElem_eq_iff (y := ⟨(.val k'', w), hy⟩) (k := k'') rfl]
    simp only [cElem, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, argBitF, dif_pos hn]
    split_ifs with hk
    · rw [realize_agreeCF]
      subst hk
      rw [decode_projK_iff hle]
      simp [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    · simp only [Formula.realize_bot, false_iff]
      intro he
      apply hk
      have := congrArg kindOf he
      rw [kindOf_decode, kindOf_projV, kindOf_decode] at this
      exact this

end Proof
