import Proof.Rank

/-!
# Columns: scores and lexicographic comparisons
-/

namespace Thm16

open FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

variable {q : Problem.Param} {A : Type} [Language.graph.Structure A] [LinearOrder A]

theorem vxCol_inj {a a' : A} (h : vxCol (q := q) a = vxCol a') : a = a' :=
  congrArg (fun b : B q A => b.1.2 0) h

theorem fyCol_inj {i i' : Fin 3} {a a' b b' : A} (h : fyCol (q := q) i a b = fyCol i' a' b') :
    i = i' ∧ a = a' ∧ b = b' := by
  have h0 := congrArg (fun c : B q A => c.1.1) h
  have h1 := congrArg (fun c : B q A => c.1.2 0) h
  have h2 := congrArg (fun c : B q A => c.1.2 1) h
  simp only [fyCol, Tg.fy.injEq] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

theorem vxCol_ne_fyCol (a : A) (i : Fin 3) (b b' : A) : vxCol (q := q) a ≠ fyCol i b b' := by
  intro h
  have h0 := congrArg (fun c : B q A => c.1.1) h
  simp [vxCol, fyCol] at h0

/-- The columns, as a sum type. -/
def colOf : A ⊕ (Fin 3 × A × A) → B q A
  | .inl a => vxCol a
  | .inr t => fyCol t.1 t.2.1 t.2.2

/-- **Counting columns by kind.** -/
theorem card_cols [Finite A] (P : B q A → Prop) :
    Nat.card {c // ¬Spec.IsRow q c ∧ P c} =
      Nat.card {a : A // P (vxCol a)} + Nat.card {t : Fin 3 × A × A // P (fyCol t.1 t.2.1 t.2.2)} := by
  have e1 : {c // ¬Spec.IsRow q c ∧ P c} ≃ {r : A ⊕ (Fin 3 × A × A) // P (colOf r)} :=
    (Equiv.ofBijective (fun r : {r : A ⊕ (Fin 3 × A × A) // P (colOf r)} =>
      (⟨colOf r.1, by
          rcases r with ⟨a | t, h⟩
          · exact ⟨isRow_vxCol a, h⟩
          · exact ⟨isRow_fyCol _ _ _, h⟩⟩ :
        {c // ¬Spec.IsRow q c ∧ P c}))
      ⟨fun r r' h => by
        obtain ⟨r, hr⟩ := r
        obtain ⟨r', hr'⟩ := r'
        have h' := congrArg Subtype.val h
        simp only at h'
        apply Subtype.ext
        rcases r with a | ⟨i, a, b⟩ <;> rcases r' with a' | ⟨i', a', b'⟩ <;>
          simp only [colOf] at h' ⊢
        · rw [vxCol_inj h']
        · exact absurd h' (vxCol_ne_fyCol _ _ _ _)
        · exact absurd h'.symm (vxCol_ne_fyCol _ _ _ _)
        · obtain ⟨rfl, rfl, rfl⟩ := fyCol_inj h'; rfl,
       fun c => by
        obtain ⟨c, hc, hP⟩ := c
        rw [isRow_iff] at hc
        rcases col_cases c (by simpa using hc) with ⟨a, rfl⟩ | ⟨i, a, a', rfl⟩
        · exact ⟨⟨.inl a, hP⟩, rfl⟩
        · exact ⟨⟨.inr (i, a, a'), hP⟩, rfl⟩⟩).symm
  rw [Nat.card_congr (e1.trans Equiv.subtypeSum), Nat.card_sum]
  rfl

/-! ### The order of the columns -/

theorem colLt_vx_vx (a a' : A) : Spec.ColLt q (vxCol (q := q) a') (vxCol a) ↔ a < a' := by
  rw [colLt_iff]
  simp [vxCol, isRowTag, ckey, cgrp, Prod.Lex.toLex_lt_toLex]
  intro h h'; exact absurd (h ▸ h') (lt_irrefl _)

theorem not_colLt_fy_vx (i : Fin 3) (b b' a : A) :
    ¬Spec.ColLt q (fyCol (q := q) i b b') (vxCol a) := by
  rw [colLt_iff]
  simp [vxCol, fyCol, isRowTag, ckey, cgrp, Prod.Lex.toLex_lt_toLex]

/-! ### Scores -/

/-- The number of fresh columns with weight one. -/
noncomputable def F (u : B q A → Bool) : ℕ :=
  Nat.card {t : Fin 3 × A × A // u (fyCol t.1 t.2.1 t.2.2) = true}

/-- The score of the vertex part of an edge row. -/
noncomputable def vs (u : B q A → Bool) (e : Edge A) : ℕ :=
  Nat.card {a : A // (a = e.hi ∨ a = e.lo) ∧ xOf u a = true}

theorem sumScore_c [Finite A] (u : B q A → Bool) (e : Edge A) :
    Spec.sumScore q u (cRow e) = vs u e + F u := by
  unfold Spec.sumScore Spec.Wt
  rw [card_cols]
  simp only [one_c_vx, one_c_fy, true_and]
  rfl

theorem sumScore_t [Finite A] [Nonempty A] (u : B q A → Bool) :
    Spec.sumScore q u tRow = if tFull q = true then F u else 0 := by
  unfold Spec.sumScore Spec.Wt
  rw [card_cols]
  simp only [not_one_t_vx, one_t_fy, false_and]
  split_ifs with h
  · simp only [true_and, Nat.card_of_isEmpty, zero_add, h]; rfl
  · simp [h]

theorem sumScore_o [Finite A] [Nonempty A] (u : B q A → Bool) (e : Edge A) : Spec.sumScore q u (oRow e) = 0 :=
  sumScore_zero u _ (not_hasOne_o u e)

theorem sumScore_o2 [Finite A] [Nonempty A] (u : B q A → Bool) (e : Edge A) :
    Spec.sumScore q u (o2Row e) = 0 :=
  sumScore_zero u _ (not_hasOne_o2 u e)

theorem F_pos [Finite A] (u : B q A → Bool) (h : Ynz u) : 0 < F u := by
  obtain ⟨i, a, a', h⟩ := h
  exact Nat.card_pos_iff.mpr ⟨⟨⟨(i, a, a'), h⟩⟩, inferInstance⟩

theorem vs_one [Finite A] (e : Edge A) : vs (q := q) (fun _ => true) e = 2 := by
  unfold vs xOf
  simp only [and_true]
  have : {a : A // a = e.hi ∨ a = e.lo} ≃ Fin 2 :=
    { toFun := fun a => if a.1 = e.hi then 0 else 1
      invFun := fun i => if i = 0 then ⟨e.hi, Or.inl rfl⟩ else ⟨e.lo, Or.inr rfl⟩
      left_inv := by
        rintro ⟨a, rfl | rfl⟩
        · simp
        · simp [e.lo_lt_hi.ne]
      right_inv := by
        intro i; fin_cases i
        · simp
        · simp [e.lo_lt_hi.ne] }
  rw [Nat.card_congr this, Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### Lexicographic comparisons of rows full on the fresh columns -/

/-- A row with entries one on every fresh column. -/
def Full (b : B q A) : Prop := ∀ i a a', Spec.One q b (fyCol i a a')

theorem lexBefore_full (u : B q A → Bool) (b a : B q A) (hb : Full b) (ha : Full a) :
    Spec.LexBefore q u b a ↔ ∃ v : A, ¬Spec.Wt q u b (vxCol v) ∧ Spec.Wt q u a (vxCol v) ∧
      ∀ v', v < v' → (Spec.Wt q u b (vxCol v') ↔ Spec.Wt q u a (vxCol v')) := by
  constructor
  · rintro ⟨c, hc, h1, h2, h3⟩
    rw [isRow_iff] at hc
    rcases col_cases c (by simpa using hc) with ⟨v, rfl⟩ | ⟨i, x, x', rfl⟩
    · refine ⟨v, h1, h2, fun v' hv' => h3 _ (isRow_vxCol v') ((colLt_vx_vx v v').mpr hv')⟩
    · exact absurd ⟨hb i x x', h2.2⟩ h1
  · rintro ⟨v, h1, h2, h3⟩
    refine ⟨vxCol v, isRow_vxCol v, h1, h2, fun c' hc' hlt => ?_⟩
    rw [isRow_iff] at hc'
    rcases col_cases c' (by simpa using hc') with ⟨v', rfl⟩ | ⟨i, x, x', rfl⟩
    · exact h3 v' ((colLt_vx_vx v v').mp hlt)
    · exact absurd hlt (not_colLt_fy_vx i x x' v)

theorem full_c (e : Edge A) : Full (cRow (q := q) e) := fun i a a' => one_c_fy e a a' i

theorem full_t [Finite A] [Nonempty A] (h : tFull q = true) : Full (tRow (q := q) (A := A)) :=
  fun i a a' => (one_t_fy a a' i).mpr h

end Thm16
