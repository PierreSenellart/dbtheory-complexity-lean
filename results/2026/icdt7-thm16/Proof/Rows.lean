import Proof.WF

/-!
# Rows and columns of the interpreted structure
-/

namespace Thm16

open FirstOrder Language Structure DescriptiveComplexity

variable {A : Type} [Language.graph.Structure A] [LinearOrder A]

/-- A pair `(a, b)` with `b < a`, adjacent in some direction. -/
def IsEdgeP (p : A ×ₗ A) : Prop :=
  (ofLex p).2 < (ofLex p).1 ∧ (Adj (ofLex p).1 (ofLex p).2 ∨ Adj (ofLex p).2 (ofLex p).1)

variable (A) in
/-- The edges, ordered lexicographically. -/
abbrev Edge : Type := {p : A ×ₗ A // IsEdgeP p}

/-- The larger end of an edge. -/
def Edge.hi (e : Edge A) : A := (ofLex e.1).1
/-- The smaller end of an edge. -/
def Edge.lo (e : Edge A) : A := (ofLex e.1).2

theorem Edge.lo_lt_hi (e : Edge A) : e.lo < e.hi := e.2.1

theorem Edge.lt_iff (e e' : Edge A) : e' < e ↔ e'.hi < e.hi ∨ (e'.hi = e.hi ∧ e'.lo < e.lo) := by
  change e'.1 < e.1 ↔ _
  rw [Prod.Lex.lt_iff]; rfl

theorem Edge.ext_iff' (e e' : Edge A) : e' = e ↔ e'.hi = e.hi ∧ e'.lo = e.lo := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    apply Subtype.ext
    change toLex (ofLex e'.1) = toLex (ofLex e.1)
    exact congrArg toLex (Prod.ext h1 h2)

variable {q : Problem.Param}

theorem edge_dom (e : Edge A) (tg : Tg) (h : tg = .c ∨ tg = .o ∨ tg = .o2) :
    ((interp q).domFormula tg).Realize ![e.hi, e.lo] := by
  have : (domF tg) = edgeDom := by rcases h with rfl | rfl | rfl <;> rfl
  change (domF tg).Realize _
  rw [this, realize_edgeDom]
  exact e.2

/-- The row `C_e`. -/
def cRow (e : Edge A) : B q A := ⟨(.c, ![e.hi, e.lo]), edge_dom e _ (Or.inl rfl)⟩
/-- The row `O_e`. -/
def oRow (e : Edge A) : B q A := ⟨(.o, ![e.hi, e.lo]), edge_dom e _ (Or.inr (Or.inl rfl))⟩
/-- The row `O'_e`. -/
def o2Row (e : Edge A) : B q A := ⟨(.o2, ![e.hi, e.lo]), edge_dom e _ (Or.inr (Or.inr rfl))⟩

/-- The column of a vertex. -/
def vxCol (a : A) : B q A := ⟨(.vx, ![a, a]), by change (eqF 0 1).Realize _; simp⟩
/-- A fresh column. -/
def fyCol (i : Fin 3) (a b : A) : B q A := ⟨(.fy i, ![a, b]), by change (⊤ : Lgo.Formula _).Realize _; simp⟩

theorem rkey_cRow (e : Edge A) : rkey (cRow (q := q) e).1 = toLex (0, toLex (e.1, 0)) := rfl
theorem rkey_oRow (e : Edge A) : rkey (oRow (q := q) e).1 = toLex (0, toLex (e.1, 1)) := rfl
theorem rkey_o2Row (e : Edge A) : rkey (o2Row (q := q) e).1 = toLex (2, toLex (e.1, 0)) := rfl
theorem rkey_tRow [Finite A] [Nonempty A] :
    (ofLex (rkey (tRow (q := q) (A := A)).1)).1 = 1 ∧
      (ofLex (ofLex (rkey (tRow (q := q) (A := A)).1)).2).2 = 0 := ⟨rfl, rfl⟩

/-- Classification of the rows. -/
theorem row_cases [Finite A] [Nonempty A] (b : B q A) (h : isRowTag b.1.1 = true) :
    (∃ e, b = cRow e) ∨ (∃ e, b = oRow e) ∨ b = tRow ∨ (∃ e, b = o2Row e) := by
  obtain ⟨⟨tg, w⟩, hw⟩ := b
  have mk : ∀ (htg : tg = .c ∨ tg = .o ∨ tg = .o2),
      ∃ e : Edge A, e.hi = w 0 ∧ e.lo = w 1 := by
    intro htg
    have := tuple_edge (q := q) ⟨(tg, w), hw⟩ htg
    exact ⟨⟨toLex (w 0, w 1), this⟩, rfl, rfl⟩
  cases tg
  · obtain ⟨e, h0, h1⟩ := mk (Or.inl rfl)
    refine Or.inl ⟨e, ?_⟩
    apply Subtype.ext; simp only [cRow, h0, h1, vec_eta]
  · obtain ⟨e, h0, h1⟩ := mk (Or.inr (Or.inl rfl))
    refine Or.inr (Or.inl ⟨e, ?_⟩)
    apply Subtype.ext; simp only [oRow, h0, h1, vec_eta]
  · refine Or.inr (Or.inr (Or.inl ?_))
    apply Subtype.ext
    have := tuple_t_eq (q := q) ⟨(.t, w), hw⟩ tRow rfl rfl
    simp only at this
    rw [Prod.mk.injEq]
    exact ⟨rfl, this⟩
  · obtain ⟨e, h0, h1⟩ := mk (Or.inr (Or.inr rfl))
    refine Or.inr (Or.inr (Or.inr ⟨e, ?_⟩))
    apply Subtype.ext; simp only [o2Row, h0, h1, vec_eta]
  all_goals simp [isRowTag] at h

/-- Classification of the columns. -/
theorem col_cases (b : B q A) (h : isRowTag b.1.1 = false) :
    (∃ a, b = vxCol a) ∨ (∃ i a a', b = fyCol i a a') := by
  obtain ⟨⟨tg, w⟩, hw⟩ := b
  cases tg
  all_goals simp [isRowTag] at h
  · refine Or.inl ⟨w 0, Subtype.ext ?_⟩
    have := tuple_vx (q := q) ⟨(.vx, w), hw⟩ rfl
    simp only [vxCol]
    rw [Prod.mk.injEq]
    refine ⟨rfl, ?_⟩
    funext i; fin_cases i
    · rfl
    · exact this.symm
  · rename_i i
    exact Or.inr ⟨i, w 0, w 1, Subtype.ext (by simp [fyCol, vec_eta])⟩

theorem cRow_inj {e e' : Edge A} (h : cRow (q := q) e = cRow e') : e = e' := by
  have h1 := congrArg (fun b : B q A => b.1.2 0) h
  have h2 := congrArg (fun b : B q A => b.1.2 1) h
  exact (Edge.ext_iff' e' e).mpr ⟨h1, h2⟩
theorem oRow_inj {e e' : Edge A} (h : oRow (q := q) e = oRow e') : e = e' := by
  have h1 := congrArg (fun b : B q A => b.1.2 0) h
  have h2 := congrArg (fun b : B q A => b.1.2 1) h
  exact (Edge.ext_iff' e' e).mpr ⟨h1, h2⟩
theorem o2Row_inj {e e' : Edge A} (h : o2Row (q := q) e = o2Row e') : e = e' := by
  have h1 := congrArg (fun b : B q A => b.1.2 0) h
  have h2 := congrArg (fun b : B q A => b.1.2 1) h
  exact (Edge.ext_iff' e' e).mpr ⟨h1, h2⟩

instance [Finite A] : Finite (Edge A) := by
  have : Finite (A ×ₗ A) := Finite.of_equiv (A × A) toLex
  exact Subtype.finite

/-- The rows, as a sum type. -/
noncomputable def rowOf [Finite A] [Nonempty A] : Edge A ⊕ Edge A ⊕ Unit ⊕ Edge A → B q A
  | .inl e => cRow e
  | .inr (.inl e) => oRow e
  | .inr (.inr (.inl _)) => tRow
  | .inr (.inr (.inr e)) => o2Row e

theorem rowOf_injective [Finite A] [Nonempty A] : Function.Injective (rowOf (q := q) (A := A)) := by
  intro r r' h
  have ht := congrArg (fun b : B q A => b.1.1) h
  rcases r with e | e | u | e <;> rcases r' with e' | e' | u' | e' <;>
    simp [rowOf, cRow, oRow, o2Row, tRow] at ht ⊢
  · exact cRow_inj h
  · exact oRow_inj h
  · exact o2Row_inj h

theorem isRow_rowOf [Finite A] [Nonempty A] (r : Edge A ⊕ Edge A ⊕ Unit ⊕ Edge A) :
    Spec.IsRow q (rowOf (q := q) r) := by
  rw [isRow_iff]; rcases r with e | e | u | e <;> rfl

theorem exists_rowOf [Finite A] [Nonempty A] (b : B q A) (h : Spec.IsRow q b) :
    ∃ r, rowOf r = b := by
  rw [isRow_iff] at h
  rcases row_cases b h with ⟨e, rfl⟩ | ⟨e, rfl⟩ | rfl | ⟨e, rfl⟩
  · exact ⟨.inl e, rfl⟩
  · exact ⟨.inr (.inl e), rfl⟩
  · exact ⟨.inr (.inr (.inl ())), rfl⟩
  · exact ⟨.inr (.inr (.inr e)), rfl⟩

open Classical in
/-- **Counting rows by kind.** -/
theorem card_rows [Finite A] [Nonempty A] (P : B q A → Prop) :
    Nat.card {b // Spec.IsRow q b ∧ P b} = Nat.card {e : Edge A // P (cRow e)} +
      Nat.card {e : Edge A // P (oRow e)} + (if P tRow then 1 else 0) +
      Nat.card {e : Edge A // P (o2Row e)} := by
  classical
  have e1 : {b // Spec.IsRow q b ∧ P b} ≃ {r : Edge A ⊕ Edge A ⊕ Unit ⊕ Edge A // P (rowOf r)} :=
    (Equiv.ofBijective (fun r : {r : Edge A ⊕ Edge A ⊕ Unit ⊕ Edge A // P (rowOf r)} =>
      (⟨rowOf r.1, isRow_rowOf (q := q) r.1, r.2⟩ : {b // Spec.IsRow q b ∧ P b}))
      ⟨fun r r' h => Subtype.ext (rowOf_injective (congrArg Subtype.val h)),
       fun b => by
        obtain ⟨r, hr⟩ := exists_rowOf b.1 b.2.1
        exact ⟨⟨r, hr ▸ b.2.2⟩, Subtype.ext hr⟩⟩).symm
  rw [Nat.card_congr (e1.trans (Equiv.subtypeSum.trans (Equiv.sumCongr (Equiv.refl _)
    (Equiv.subtypeSum.trans (Equiv.sumCongr (Equiv.refl _) Equiv.subtypeSum)))))]
  rw [Nat.card_sum, Nat.card_sum, Nat.card_sum]
  have hu : Nat.card {u : Unit // P (rowOf (q := q) (.inr (.inr (.inl u))))} =
      if P tRow then 1 else 0 := by
    split_ifs with h
    · exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => Subtype.ext rfl⟩, ⟨⟨(), h⟩⟩⟩
    · exact Nat.card_eq_zero.mpr (Or.inl ⟨fun u => h u.2⟩)
  rw [hu]
  simp only [rowOf]
  ring

/-! ### The order of the rows, by keys -/

/-- The order of the rows in the ascending layout. -/
def KLt (b a : B q A) : Prop := rkey b.1 < rkey a.1

section KLt

variable (e e' : Edge A)

@[simp] theorem klt_cc : KLt (cRow (q := q) e') (cRow e) ↔ e' < e := by
  simp [KLt, rkey_cRow, Prod.Lex.toLex_lt_toLex]
@[simp] theorem klt_oc : KLt (oRow (q := q) e') (cRow e) ↔ e' < e := by
  simp [KLt, rkey_cRow, rkey_oRow, Prod.Lex.toLex_lt_toLex]
@[simp] theorem klt_co : KLt (cRow (q := q) e') (oRow e) ↔ e' ≤ e := by
  simp [KLt, rkey_cRow, rkey_oRow, Prod.Lex.toLex_lt_toLex]
  rw [le_iff_lt_or_eq]
  exact or_congr Iff.rfl ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
@[simp] theorem klt_oo : KLt (oRow (q := q) e') (oRow e) ↔ e' < e := by
  simp [KLt, rkey_oRow, Prod.Lex.toLex_lt_toLex]
@[simp] theorem klt_o2o2 : KLt (o2Row (q := q) e') (o2Row e) ↔ e' < e := by
  simp [KLt, rkey_o2Row, Prod.Lex.toLex_lt_toLex]
@[simp] theorem klt_o2c : ¬KLt (o2Row (q := q) e') (cRow e) := by
  simp [KLt, rkey_o2Row, rkey_cRow, Prod.Lex.toLex_lt_toLex]
@[simp] theorem klt_o2o : ¬KLt (o2Row (q := q) e') (oRow e) := by
  simp [KLt, rkey_o2Row, rkey_oRow, Prod.Lex.toLex_lt_toLex]
@[simp] theorem klt_co2 : KLt (cRow (q := q) e') (o2Row e) := by
  simp [KLt, rkey_o2Row, rkey_cRow, Prod.Lex.toLex_lt_toLex]
@[simp] theorem klt_oo2 : KLt (oRow (q := q) e') (o2Row e) := by
  simp [KLt, rkey_o2Row, rkey_oRow, Prod.Lex.toLex_lt_toLex]
@[simp] theorem klt_tc [Finite A] [Nonempty A] : ¬KLt (tRow (q := q) (A := A)) (cRow e) := by
  simp [KLt, rkey_cRow, Prod.Lex.lt_iff, rkey_tRow]
@[simp] theorem klt_to [Finite A] [Nonempty A] : ¬KLt (tRow (q := q) (A := A)) (oRow e) := by
  simp [KLt, rkey_oRow, Prod.Lex.lt_iff, rkey_tRow]
@[simp] theorem klt_ct [Finite A] [Nonempty A] : KLt (cRow (q := q) e) tRow := by
  simp [KLt, rkey_cRow, Prod.Lex.lt_iff, rkey_tRow]
@[simp] theorem klt_ot [Finite A] [Nonempty A] : KLt (oRow (q := q) e) tRow := by
  simp [KLt, rkey_oRow, Prod.Lex.lt_iff, rkey_tRow]
@[simp] theorem klt_to2 [Finite A] [Nonempty A] : KLt (tRow (q := q) (A := A)) (o2Row e) := by
  simp [KLt, rkey_o2Row, Prod.Lex.lt_iff, rkey_tRow]
@[simp] theorem klt_o2t [Finite A] [Nonempty A] : ¬KLt (o2Row (q := q) e) tRow := by
  simp [KLt, rkey_o2Row, Prod.Lex.lt_iff, rkey_tRow]
@[simp] theorem klt_tt [Finite A] [Nonempty A] : ¬KLt (tRow (q := q) (A := A)) tRow := lt_irrefl _

end KLt

end Thm16
