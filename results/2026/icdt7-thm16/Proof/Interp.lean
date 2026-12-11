import Spec
import DescriptiveComplexity.Problems.Sat.CountingRestricted
import DescriptiveComplexity.Counting.Restrict

/-!
# The interpretation of the reduction from vertex covers to `EXP⟨r, e_md⟩`
-/

namespace Thm16

open FirstOrder Language Structure DescriptiveComplexity

/-- The tags of the interpretation. -/
inductive Tg : Type
  | c | o | t | o2 | vx | fy (i : Fin 3)
  deriving DecidableEq, Fintype

/-- The ordered vocabulary of graphs. -/
abbrev Lgo : Language := Language.graph.sum Language.order

/-- The row tags. -/
def isRowTag : Tg → Bool
  | .c | .o | .t | .o2 => true
  | _ => false

section Builders

variable {α : Type}

def adjF (x y : α) : Lgo.Formula α :=
  Relations.formula₂ gAdjOSym (Term.var x) (Term.var y)
def leF (x y : α) : Lgo.Formula α := Relations.formula₂ leSymb (Term.var x) (Term.var y)
def ltF (x y : α) : Lgo.Formula α := ∼(leF y x)
def eqF (x y : α) : Lgo.Formula α := Term.equal (Term.var x) (Term.var y)
def lexLtF (x0 x1 y0 y1 : α) : Lgo.Formula α := ltF x0 y0 ⊔ (eqF x0 y0 ⊓ ltF x1 y1)
def lexLeF (x0 x1 y0 y1 : α) : Lgo.Formula α := ltF x0 y0 ⊔ (eqF x0 y0 ⊓ leF x1 y1)

variable {A : Type} [Language.graph.Structure A] [LinearOrder A]

@[simp] theorem realize_adjF (x y : α) (v : α → A) :
    (adjF x y).Realize v ↔ RelMap Language.adj ![v x, v y] := by
  rw [adjF, Formula.realize_rel₂]; rfl

@[simp] theorem realize_leF (x y : α) (v : α → A) : (leF x y).Realize v ↔ v x ≤ v y := by
  simp [leF, Formula.realize_rel₂]

@[simp] theorem realize_ltF (x y : α) (v : α → A) : (ltF x y).Realize v ↔ v x < v y := by
  simp [ltF]

@[simp] theorem realize_eqF (x y : α) (v : α → A) : (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF]

@[simp] theorem realize_lexLtF (x0 x1 y0 y1 : α) (v : α → A) :
    (lexLtF x0 x1 y0 y1).Realize v ↔ v x0 < v y0 ∨ (v x0 = v y0 ∧ v x1 < v y1) := by
  simp [lexLtF]

@[simp] theorem realize_lexLeF (x0 x1 y0 y1 : α) (v : α → A) :
    (lexLeF x0 x1 y0 y1).Realize v ↔ v x0 < v y0 ∨ (v x0 = v y0 ∧ v x1 ≤ v y1) := by
  simp [lexLeF]

end Builders

/-! ### The interpretation -/

/-- The domain of the edge rows: pairs `(a, b)` with `b < a` adjacent in some direction. -/
def edgeDom : Lgo.Formula (Fin 2) := ltF 1 0 ⊓ (adjF 0 1 ⊔ adjF 1 0)

/-- The domain of the row `T`: the pair `(min, min)`. -/
def tDom : Lgo.Formula (Fin 2) :=
  eqF 0 1 ⊓ BoundedFormula.all (Term.le (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0)))

/-- The domain formulas. -/
def domF : Tg → Lgo.Formula (Fin 2)
  | .c | .o | .o2 => edgeDom
  | .t => tDom
  | .vx => eqF 0 1
  | .fy _ => ⊤

/-- The order of the rows in the ascending layout, on generic variable names. -/
def rowLtGen {α : Type} (x0 x1 y0 y1 : α) : Tg → Tg → Lgo.Formula α
  | .c, .c | .o, .c | .o, .o | .o2, .o2 => lexLtF x0 x1 y0 y1
  | .c, .o => lexLeF x0 x1 y0 y1
  | .c, .t | .c, .o2 | .o, .t | .o, .o2 | .t, .o2 => ⊤
  | _, _ => ⊥

/-- The order of the rows: ascending layout, reversed for `r^dsc_Max`. -/
def rowLtF (q : Problem.Param) (t1 t2 : Tg) : Lgo.Formula (Fin 2 × Fin 2) :=
  if q = .maxDsc then rowLtGen (1, 0) (1, 1) (0, 0) (0, 1) t2 t1
  else rowLtGen (0, 0) (0, 1) (1, 0) (1, 1) t1 t2

/-- The order of the columns: vertices in decreasing order, then the fresh columns. -/
def colLtF : Tg → Tg → Lgo.Formula (Fin 2 × Fin 2)
  | .vx, .vx => ltF (1, 0) (0, 0)
  | .vx, .fy _ => ⊤
  | .fy i, .fy j =>
    if i < j then ⊤ else if i = j then ltF (1, 0) (0, 0) ⊔ (eqF (0, 0) (1, 0) ⊓ ltF (0, 1) (1, 1))
    else ⊥
  | _, _ => ⊥

/-- Whether the row `T` has its ones on the fresh columns. -/
def tFull (q : Problem.Param) : Bool := q = .sum || q = .lex

/-- The entries `1`. -/
def oneF (q : Problem.Param) : Tg → Tg → Lgo.Formula (Fin 2 × Fin 2)
  | .c, .vx => eqF (1, 0) (0, 0) ⊔ eqF (1, 0) (0, 1)
  | .c, .fy _ => ⊤
  | .t, .fy _ => if tFull q then ⊤ else ⊥
  | _, _ => ⊥

/-- The entries. -/
def cellF (t1 t2 : Tg) : Lgo.Formula (Fin 2 × Fin 2) :=
  if isRowTag t1 = true ∧ isRowTag t2 = false then ⊤ else ⊥

/-- The rows. -/
def rowF (tg : Tg) : Lgo.Formula (Fin 1 × Fin 2) := if isRowTag tg = true then ⊤ else ⊥

/-- **The interpretation.** -/
def interp (q : Problem.Param) : RelFOInterpretation Lgo (Spec.L q) Tg 2 where
  relFormula {n} R :=
    match n, R with
    | _, .row => fun t => rowF (t 0)
    | _, .rowLt => fun t => rowLtF q (t 0) (t 1)
    | _, .colLt => fun t => colLtF (t 0) (t 1)
    | _, .cell => fun t => cellF (t 0) (t 1)
    | _, .one => fun t => oneF q (t 0) (t 1)
  domFormula := domF

/-! ### The relations of the interpreted structure -/

/-- Adjacency. -/
def Adj {A : Type} [Language.graph.Structure A] (a b : A) : Prop := RelMap Language.adj ![a, b]

/-- The group of a row tag in the ascending layout. -/
def grp : Tg → ℕ
  | .t => 1
  | .o2 => 2
  | _ => 0

/-- The rank of a row tag inside its pair. -/
def sub : Tg → ℕ
  | .o => 1
  | _ => 0

/-- The key of a row in the ascending layout. -/
def rkey {A : Type} (x : Tg × (Fin 2 → A)) : ℕ ×ₗ ((A ×ₗ A) ×ₗ ℕ) :=
  toLex (grp x.1, toLex (toLex (x.2 0, x.2 1), sub x.1))

/-- The group of a column tag. -/
def cgrp : Tg → ℕ
  | .fy i => 1 + i
  | _ => 0

/-- The key of a column. -/
def ckey {A : Type} (x : Tg × (Fin 2 → A)) : ℕ ×ₗ (Aᵒᵈ ×ₗ A) :=
  toLex (cgrp x.1, toLex (OrderDual.toDual (x.2 0), x.2 1))

section Rel

variable {q : Problem.Param} {A : Type} [Language.graph.Structure A] [LinearOrder A]

/-- The interpreted structure. -/
abbrev B (q : Problem.Param) (A : Type) [Language.graph.Structure A] [LinearOrder A] : Type :=
  (interp q).MapRel A

theorem realize_edgeDom (w : Fin 2 → A) :
    edgeDom.Realize w ↔ w 1 < w 0 ∧ (Adj (w 0) (w 1) ∨ Adj (w 1) (w 0)) := by
  simp [edgeDom, Adj]

theorem realize_tDom (w : Fin 2 → A) : tDom.Realize w ↔ w 0 = w 1 ∧ ∀ v, w 0 ≤ v := by
  simp [tDom, Formula.Realize, BoundedFormula.realize_all, Term.realize_le]
  rfl

theorem isRow_iff (b : B q A) : Spec.IsRow q b ↔ isRowTag b.1.1 = true := by
  unfold Spec.IsRow
  rw [RelFOInterpretation.relMap_mapRel]
  simp only [interp, rowF, Matrix.cons_val_zero]
  split_ifs with h <;> simp_all

theorem realize_rowLtGen {α : Type} (x0 x1 y0 y1 : α) (t1 t2 : Tg) (v : α → A)
    (hT : t1 = .t → t2 = .t → v x0 = v y0 ∧ v x1 = v y1) :
    (rowLtGen x0 x1 y0 y1 t1 t2).Realize v ↔ isRowTag t1 = true ∧ isRowTag t2 = true ∧
      rkey (t1, ![v x0, v x1]) < rkey (t2, ![v y0, v y1]) := by
  cases t1 <;> cases t2 <;>
    simp [rowLtGen, rkey, grp, sub, Prod.Lex.toLex_lt_toLex, isRowTag] at hT ⊢
  · rw [le_iff_lt_or_eq]
    tauto
  · obtain ⟨h1, h2⟩ := hT
    simp [h1, h2]

theorem tuple_t (b : B q A) (h : b.1.1 = .t) : b.1.2 0 = b.1.2 1 ∧ ∀ v, b.1.2 0 ≤ v := by
  have := b.2
  have h' : (domF b.1.1).Realize b.1.2 := this
  rw [h] at h'
  exact (realize_tDom _).mp h'

theorem tuple_t_eq (b b' : B q A) (h : b.1.1 = .t) (h' : b'.1.1 = .t) : b.1.2 = b'.1.2 := by
  obtain ⟨h1, h2⟩ := tuple_t b h
  obtain ⟨h1', h2'⟩ := tuple_t b' h'
  have e0 : b.1.2 0 = b'.1.2 0 := le_antisymm (h2 _) (h2' _)
  funext i
  fin_cases i
  · exact e0
  · simp only [Fin.mk_one]; rw [← h1, ← h1', e0]

omit [Language.graph.Structure A] [LinearOrder A] in
theorem vec_eta (w : Fin 2 → A) : ![w 0, w 1] = w := by
  funext i; fin_cases i <;> rfl

theorem rowLt_iff (b b' : B q A) : Spec.RowLt q b b' ↔ isRowTag b.1.1 = true ∧
    isRowTag b'.1.1 = true ∧ (if q = .maxDsc then rkey b'.1 < rkey b.1 else rkey b.1 < rkey b'.1) := by
  unfold Spec.RowLt
  rw [RelFOInterpretation.relMap_mapRel]
  simp only [interp, rowLtF]
  split_ifs with hq
  · rw [realize_rowLtGen]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vec_eta]
      tauto
    · intro h1 h2
      have := tuple_t_eq b b' (by simpa using h2) (by simpa using h1)
      simp [this]
  · rw [realize_rowLtGen]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vec_eta]
    · intro h1 h2
      have := tuple_t_eq b b' (by simpa using h1) (by simpa using h2)
      simp [this]

theorem tuple_vx (b : B q A) (h : b.1.1 = .vx) : b.1.2 0 = b.1.2 1 := by
  have h' : (domF b.1.1).Realize b.1.2 := b.2
  rw [h] at h'
  simpa [domF] using h'

theorem tuple_edge (b : B q A) (h : b.1.1 = .c ∨ b.1.1 = .o ∨ b.1.1 = .o2) :
    b.1.2 1 < b.1.2 0 ∧ (Adj (b.1.2 0) (b.1.2 1) ∨ Adj (b.1.2 1) (b.1.2 0)) := by
  have h' : (domF b.1.1).Realize b.1.2 := b.2
  rcases h with h | h | h <;> rw [h] at h' <;> exact (realize_edgeDom _).mp h'

theorem colLt_iff (b b' : B q A) : Spec.ColLt q b b' ↔ isRowTag b.1.1 = false ∧
    isRowTag b'.1.1 = false ∧ ckey b.1 < ckey b'.1 := by
  unfold Spec.ColLt
  rw [RelFOInterpretation.relMap_mapRel]
  simp only [interp, Matrix.cons_val_zero, Matrix.cons_val_one]
  obtain ⟨⟨t1, w1⟩, h1⟩ := b
  obtain ⟨⟨t2, w2⟩, h2⟩ := b'
  cases t1 <;> cases t2 <;> simp [colLtF, isRowTag, ckey, cgrp, Prod.Lex.toLex_lt_toLex]
  · have e1 : w1 0 = w1 1 := tuple_vx ⟨(.vx, w1), h1⟩ rfl
    have e2 : w2 0 = w2 1 := tuple_vx ⟨(.vx, w2), h2⟩ rfl
    intro h h'
    rw [← e1, ← e2, h] at h'
    exact absurd h' (lt_irrefl _)
  · rename_i i j
    split_ifs with hij hij'
    · simp [hij]
    · subst hij'
      simp only [Formula.realize_sup, Formula.realize_inf, realize_ltF, realize_eqF]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, lt_self_iff_false, true_and, false_or]
      constructor
      · rintro (h | ⟨h, h'⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h, h'⟩
      · rintro (h | ⟨h, h'⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h, h'⟩
    · have : j < i := lt_of_le_of_ne (not_lt.mp hij) (Ne.symm hij')
      simp only [Formula.realize_bot, false_iff, not_or, not_and]
      refine ⟨hij, fun h => absurd h (Fin.val_ne_of_ne hij')⟩

theorem one_iff (b c : B q A) : Spec.One q b c ↔
    (b.1.1 = .c ∧ c.1.1 = .vx ∧ (c.1.2 0 = b.1.2 0 ∨ c.1.2 0 = b.1.2 1)) ∨
    (b.1.1 = .c ∧ ∃ i, c.1.1 = .fy i) ∨ (b.1.1 = .t ∧ (∃ i, c.1.1 = .fy i) ∧ tFull q = true) := by
  unfold Spec.One
  rw [RelFOInterpretation.relMap_mapRel]
  simp only [interp, Matrix.cons_val_zero, Matrix.cons_val_one]
  obtain ⟨⟨t1, w1⟩, h1⟩ := b
  obtain ⟨⟨t2, w2⟩, h2⟩ := c
  cases t1 <;> cases t2 <;> simp [oneF]
  split_ifs with h <;> simp [h]

theorem cell_iff (b c : B q A) : Spec.Cell q b c ↔
    isRowTag b.1.1 = true ∧ isRowTag c.1.1 = false := by
  unfold Spec.Cell
  rw [RelFOInterpretation.relMap_mapRel]
  simp only [interp, Matrix.cons_val_zero, Matrix.cons_val_one, cellF]
  split_ifs with h <;> simp [h]

end Rel

end Thm16
