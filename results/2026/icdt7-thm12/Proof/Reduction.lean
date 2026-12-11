import Spec
import DescriptiveComplexity.Problems.Sat.CountingRestricted

/-!
# The reduction of Theorem 12

Lemma 14 of the paper, from counting the models of a positive CNF formula, in the shape of
counting the vertex covers of a graph (the models of the positive 2-CNF formula with one clause
`x ∨ y` per edge, one-call `#P`-hard in the library).

The matrix has one column per vertex, one clause row per edge (its incidence vector), and one
all-zero selected row. Since `k` is part of the input, Lemma 14 is used with `k = 1`: no
all-zero padding rows are needed.

* Ascending ranking functions (`r^asc_Max`, `r_Sum`, `r_Lex`): the selected row is last in the
  row order and `k = 1`. Under a weight vector, the rows before it are the clause rows that
  became zero, so it is at position `≤ 1` exactly when the vertex set is a cover.
* `r^dsc_Max`: the paper goes through `P(r^dsc(t) ≤ k) = 1 - P(r^asc(t) ≤ n - k - 1)`, which is
  not exact when ties are broken by index the same way in both directions. Here the selected row
  is instead first in the row order and `k` is the number of clause rows. The rows before it are
  the nonzero clause rows, so it is at position `≤ k` exactly when some clause row became zero,
  that is, when the vertex set is *not* a cover. The count of covers is `2 ^ |V|` minus the
  answer, which the post-processing term computes.
-/

namespace Thm12

open FirstOrder Language Structure DescriptiveComplexity Spec

/-- The tags of the interpretation: columns (the vertices), clause rows (the edges), the
selected all-zero row, and the marked elements. -/
inductive Tg
  | col
  | row
  | sel
  | mk
  deriving DecidableEq

instance : Fintype Tg := ⟨{.col, .row, .sel, .mk}, by intro x; cases x <;> simp⟩

/-- The source vocabulary, ordered. -/
abbrev GrO : Language := Language.graph.sum Language.order

/-- Adjacency, over the ordered expansion. -/
abbrev adjO : GrO.Relations 2 := Sum.inl Language.adj

/-- The order symbol. -/
abbrev leO : GrO.Relations 2 := leSymb

section Formulas

variable {α : Type}

/-- Equality of two variables. -/
noncomputable def eqF (a b : α) : GrO.Formula α := (Term.var a).equal (Term.var b)

/-- Strict order of two variables. -/
noncomputable def ltF (a b : α) : GrO.Formula α :=
  Relations.formula₂ leO (Term.var a) (Term.var b) ⊓ ∼(eqF a b)

/-- The edges. -/
noncomputable def edgeF : GrO.Formula (Fin 2) :=
  ∼(eqF 0 1) ⊓ Relations.formula₂ adjO (Term.var 0) (Term.var 1)

/-- The diagonal at the least element. -/
noncomputable def minF : GrO.Formula (Fin 2) :=
  eqF 0 1 ⊓ Formula.iAlls Unit
    (Relations.formula₂ leO (Term.var (Sum.inl 0)) (Term.var (Sum.inr ())))

end Formulas

/-- The domain formulas. With `d = true` (ascending) there is one marked element; with
`d = false` there is one per edge. -/
noncomputable def domF (d : Bool) : Tg → GrO.Formula (Fin 2)
  | .col => eqF 0 1
  | .row => edgeF
  | .sel => minF
  | .mk => if d then minF else edgeF

/-- The row order between two tags. -/
noncomputable def rowLtF (d : Bool) : Tg → Tg → GrO.Formula (Fin 2 × Fin 2)
  | .row, .row => ltF (0, 0) (1, 0) ⊔ (eqF (0, 0) (1, 0) ⊓ ltF (0, 1) (1, 1))
  | .row, .sel => if d then ⊤ else ⊥
  | .sel, .row => if d then ⊥ else ⊤
  | _, _ => ⊥

/-- **The interpretation**: a graph becomes the matrix of its edges against its vertices, with
an all-zero selected row, last in the row order if `d` and first otherwise. -/
noncomputable def interp (d : Bool) : RelFOInterpretation GrO Language.rankMatrix Tg 2 where
  relFormula {n} R :=
    match n, R with
    | _, .col => fun t => if t 0 = .col then ⊤ else ⊥
    | _, .row => fun t => if t 0 = .row ∨ t 0 = .sel then ⊤ else ⊥
    | _, .kmark => fun t => if t 0 = .mk then ⊤ else ⊥
    | _, .sel => fun t => if t 0 = .sel then ⊤ else ⊥
    | _, .one => fun t => if t 0 = .row ∧ t 1 = .col then
        eqF (1, 0) (0, 0) ⊔ eqF (1, 0) (0, 1) else ⊥
    | _, .rowLt => fun t => rowLtF d (t 0) (t 1)
    | _, .colLt => fun t => if t 0 = .col ∧ t 1 = .col then ltF (0, 0) (1, 0) else ⊥
  domFormula := domF d

section Realize

variable {A : Type} [Language.graph.Structure A] [LinearOrder A] {d : Bool}

theorem realize_eqF {α : Type} (a b : α) (v : α → A) : (eqF a b).Realize v ↔ v a = v b := by
  simp [eqF]

theorem realize_ltF {α : Type} (a b : α) (v : α → A) : (ltF a b).Realize v ↔ v a < v b := by
  simp [ltF, eqF, leO, lt_iff_le_and_ne]

theorem realize_edgeF (w : Fin 2 → A) : edgeF.Realize w ↔ GEdge (w 0) (w 1) := by
  simp [edgeF, eqF, GEdge, Formula.realize_rel₂]

theorem realize_minF (w : Fin 2 → A) : minF.Realize w ↔ w 0 = w 1 ∧ ∀ z, w 0 ≤ z := by
  simp only [minF, Formula.realize_inf, realize_eqF, Formula.realize_iAlls,
    Formula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr, leO,
    relMap_leSymb]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun z => h2 fun _ => z⟩, fun ⟨h1, h2⟩ => ⟨h1, fun i => h2 _⟩⟩

end Realize

section Struct

variable {A : Type} [Language.graph.Structure A] [LinearOrder A] {d : Bool}

variable (p c : (interp d).MapRel A)

theorem isCol_iff : IsCol p ↔ p.1.1 = .col := by
  rw [IsCol, RelFOInterpretation.relMap_mapRel]
  obtain ⟨⟨t, w⟩, hw⟩ := p
  cases t <;> simp [interp]

theorem isRow_iff : IsRow p ↔ p.1.1 = .row ∨ p.1.1 = .sel := by
  rw [IsRow, RelFOInterpretation.relMap_mapRel]
  obtain ⟨⟨t, w⟩, hw⟩ := p
  cases t <;> simp [interp]

theorem isK_iff : IsK p ↔ p.1.1 = .mk := by
  rw [IsK, RelFOInterpretation.relMap_mapRel]
  obtain ⟨⟨t, w⟩, hw⟩ := p
  cases t <;> simp [interp]

theorem isSel_iff : IsSel p ↔ p.1.1 = .sel := by
  rw [IsSel, RelFOInterpretation.relMap_mapRel]
  obtain ⟨⟨t, w⟩, hw⟩ := p
  cases t <;> simp [interp]

theorem one_iff : Spec.One p c ↔
    p.1.1 = .row ∧ c.1.1 = .col ∧ (c.1.2 0 = p.1.2 0 ∨ c.1.2 0 = p.1.2 1) := by
  rw [Spec.One, RelFOInterpretation.relMap_mapRel]
  obtain ⟨⟨t, w⟩, hw⟩ := p
  obtain ⟨⟨t', w'⟩, hw'⟩ := c
  cases t <;> cases t' <;> simp [interp, realize_eqF]

theorem rowLt_iff : RowLt p c ↔
    (p.1.1 = .row ∧ c.1.1 = .row ∧
      (p.1.2 0 < c.1.2 0 ∨ (p.1.2 0 = c.1.2 0 ∧ p.1.2 1 < c.1.2 1))) ∨
    (p.1.1 = .row ∧ c.1.1 = .sel ∧ d = true) ∨ (p.1.1 = .sel ∧ c.1.1 = .row ∧ d = false) := by
  rw [RowLt, RelFOInterpretation.relMap_mapRel]
  obtain ⟨⟨t, w⟩, hw⟩ := p
  obtain ⟨⟨t', w'⟩, hw'⟩ := c
  cases t <;> cases t' <;> cases d <;> simp [interp, rowLtF, realize_eqF, realize_ltF]

theorem colLt_iff : ColLt p c ↔ p.1.1 = .col ∧ c.1.1 = .col ∧ p.1.2 0 < c.1.2 0 := by
  rw [ColLt, RelFOInterpretation.relMap_mapRel]
  obtain ⟨⟨t, w⟩, hw⟩ := p
  obtain ⟨⟨t', w'⟩, hw'⟩ := c
  cases t <;> cases t' <;> simp [interp, realize_ltF]

variable {p c}

theorem dom_col (h : p.1.1 = .col) : p.1.2 0 = p.1.2 1 := by
  obtain ⟨⟨t, w⟩, hw⟩ := p
  subst h
  simpa [interp, domF, realize_eqF] using hw

theorem dom_row (h : p.1.1 = .row) : GEdge (p.1.2 0) (p.1.2 1) := by
  obtain ⟨⟨t, w⟩, hw⟩ := p
  subst h
  exact (realize_edgeF w).mp hw

theorem dom_sel (h : p.1.1 = .sel) : p.1.2 0 = p.1.2 1 ∧ ∀ z, p.1.2 0 ≤ z := by
  obtain ⟨⟨t, w⟩, hw⟩ := p
  subst h
  exact (realize_minF w).mp hw

theorem dom_mk_asc (hd : d = true) (h : p.1.1 = .mk) : p.1.2 0 = p.1.2 1 ∧ ∀ z, p.1.2 0 ≤ z := by
  obtain ⟨⟨t, w⟩, hw⟩ := p
  subst h hd
  exact (realize_minF w).mp hw

theorem dom_mk_dsc (hd : d = false) (h : p.1.1 = .mk) : GEdge (p.1.2 0) (p.1.2 1) := by
  obtain ⟨⟨t, w⟩, hw⟩ := p
  subst h hd
  exact (realize_edgeF w).mp hw

theorem ext' (h : p.1.1 = c.1.1) (h0 : p.1.2 0 = c.1.2 0) (h1 : p.1.2 1 = c.1.2 1) : p = c := by
  obtain ⟨⟨t, w⟩, hw⟩ := p
  obtain ⟨⟨t', w'⟩, hw'⟩ := c
  refine Subtype.ext (Prod.ext h (funext fun i => ?_))
  fin_cases i
  · exact h0
  · exact h1

end Struct

section WFProof

variable {A : Type} [Language.graph.Structure A] [LinearOrder A] {d : Bool}

omit [Language.graph.Structure A] in
private theorem lex_trans {a b c a' b' c' : A} (h : a < b ∨ (a = b ∧ a' < b'))
    (h' : b < c ∨ (b = c ∧ b' < c')) : a < c ∨ (a = c ∧ a' < c') := by
  rcases h with h | ⟨rfl, h⟩ <;> rcases h' with h' | ⟨rfl, h'⟩
  · exact Or.inl (h.trans h')
  · exact Or.inl h
  · exact Or.inl h'
  · exact Or.inr ⟨rfl, h.trans h'⟩

/-- The selected row, at the least element `m`. -/
def selPt (d : Bool) (m : A) (hm : ∀ z, m ≤ z) : (interp d).MapRel A :=
  ⟨(.sel, ![m, m]), (realize_minF _).mpr ⟨rfl, hm⟩⟩

/-- The column of a vertex. -/
def colPt (d : Bool) (v : A) : (interp d).MapRel A :=
  ⟨(.col, ![v, v]), (realize_eqF (0 : Fin 2) 1 ![v, v]).mpr rfl⟩

/-- The row of an edge. -/
def rowPt (d : Bool) (x y : A) (h : GEdge x y) : (interp d).MapRel A :=
  ⟨(.row, ![x, y]), (realize_edgeF ![x, y]).mpr h⟩

theorem sel_unique {x y : (interp d).MapRel A} (hx : x.1.1 = .sel) (hy : y.1.1 = .sel) :
    x = y := by
  obtain ⟨hx1, hx2⟩ := dom_sel hx
  obtain ⟨hy1, hy2⟩ := dom_sel hy
  have h0 : x.1.2 0 = y.1.2 0 := le_antisymm (hx2 _) (hy2 _)
  exact ext' (hx.trans hy.symm) h0 (hx1.symm.trans (h0.trans hy1))

theorem wf_interp [Finite A] [Nonempty A] : WF ((interp d).MapRel A) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [isCol_iff, isRow_iff, isK_iff]
    cases x.1.1 <;> simp
  · intro x y h
    rw [one_iff] at h
    simp [isRow_iff, isCol_iff, h.1, h.2.1]
  · intro x y h
    rw [rowLt_iff] at h
    rw [isRow_iff, isRow_iff]
    rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> simp [h1, h2]
  · intro x h
    rw [rowLt_iff] at h
    rcases h with ⟨-, -, h | ⟨-, h⟩⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · exact lt_irrefl _ h
    · exact lt_irrefl _ h
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2
  · intro x y z hxy hyz
    rw [rowLt_iff] at hxy hyz ⊢
    rcases hxy with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
      rcases hyz with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
    · exact Or.inl ⟨a1, b2, lex_trans a3 b3⟩
    · exact Or.inr (Or.inl ⟨a1, b2, b3⟩)
    · rw [a2] at b1; cases b1
    · rw [a2] at b1; cases b1
    · rw [a2] at b1; cases b1
    · rw [a3] at b3; cases b3
    · exact Or.inr (Or.inr ⟨a1, b2, a3⟩)
    · rw [a3] at b3; cases b3
    · rw [a2] at b1; cases b1
  · intro x y hx hy
    rw [isRow_iff] at hx hy
    rw [rowLt_iff, rowLt_iff]
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rcases lt_trichotomy (x.1.2 0) (y.1.2 0) with h0 | h0 | h0
      · exact Or.inl (Or.inl ⟨hx, hy, Or.inl h0⟩)
      · rcases lt_trichotomy (x.1.2 1) (y.1.2 1) with h1 | h1 | h1
        · exact Or.inl (Or.inl ⟨hx, hy, Or.inr ⟨h0, h1⟩⟩)
        · exact Or.inr (Or.inl (ext' (hx.trans hy.symm) h0 h1))
        · exact Or.inr (Or.inr (Or.inl ⟨hy, hx, Or.inr ⟨h0.symm, h1⟩⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hy, hx, Or.inl h0⟩))
    · cases d
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hy, hx, rfl⟩)))
      · exact Or.inl (Or.inr (Or.inl ⟨hx, hy, rfl⟩))
    · cases d
      · exact Or.inl (Or.inr (Or.inr ⟨hx, hy, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hy, hx, rfl⟩)))
    · exact Or.inr (Or.inl (sel_unique hx hy))
  · intro x y h
    rw [colLt_iff] at h
    rw [isCol_iff, isCol_iff]
    exact ⟨h.1, h.2.1⟩
  · intro x h
    rw [colLt_iff] at h
    exact lt_irrefl _ h.2.2
  · intro x y z hxy hyz
    rw [colLt_iff] at hxy hyz ⊢
    exact ⟨hxy.1, hyz.2.1, hxy.2.2.trans hyz.2.2⟩
  · intro x y hx hy
    rw [isCol_iff] at hx hy
    rw [colLt_iff, colLt_iff]
    rcases lt_trichotomy (x.1.2 0) (y.1.2 0) with h0 | h0 | h0
    · exact Or.inl ⟨hx, hy, h0⟩
    · exact Or.inr (Or.inl (ext' (hx.trans hy.symm) h0
        ((dom_col hx).symm.trans (h0.trans (dom_col hy)))))
    · exact Or.inr (Or.inr ⟨hy, hx, h0⟩)
  · obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
    refine ⟨selPt d m hm, (isSel_iff _).mpr rfl, (isRow_iff _).mpr (Or.inr rfl), fun y hy => ?_⟩
    exact sel_unique ((isSel_iff _).mp hy) rfl

end WFProof

/-- A generic count: among the `P`, fewer satisfy `Q` exactly when one does not. -/
theorem card_and_lt {α : Type} [Finite α] (P Q : α → Prop) :
    Nat.card {x // P x ∧ Q x} + 1 ≤ Nat.card {x // P x} ↔ ∃ x, P x ∧ ¬Q x := by
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P Q), Nat.add_one_le_iff]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun y : {x // P x} => hc y.1 y.2))] at h
    exact lt_irrefl _ h
  · rintro ⟨x, hp, hq⟩
    exact Finite.card_subtype_lt (p := fun y : {x // P x} => Q y.1) (x := ⟨x, hp⟩) hq

section Count

variable {A : Type} [Language.graph.Structure A] [LinearOrder A] {d : Bool}

/-- The set of columns of a set of vertices. -/
def UC (d : Bool) (C : A → Prop) : Set ((interp d).MapRel A) := {p | p.1.1 = .col ∧ C (p.1.2 0)}

theorem hasOne_UC (C : A → Prop) (p : (interp d).MapRel A) :
    HasOne (UC d C) p ↔ p.1.1 = .row ∧ (C (p.1.2 0) ∨ C (p.1.2 1)) := by
  constructor
  · rintro ⟨c, -, hone, hmem⟩
    obtain ⟨hp, -, h⟩ := (one_iff _ _).mp hone
    refine ⟨hp, ?_⟩
    rcases h with h | h
    · exact Or.inl (h ▸ hmem.2)
    · exact Or.inr (h ▸ hmem.2)
  · rintro ⟨hp, h | h⟩
    · exact ⟨colPt d (p.1.2 0), (isCol_iff _).mpr rfl, (one_iff _ _).mpr ⟨hp, rfl, Or.inl rfl⟩,
        rfl, h⟩
    · exact ⟨colPt d (p.1.2 1), (isCol_iff _).mpr rfl, (one_iff _ _).mpr ⟨hp, rfl, Or.inr rfl⟩,
        rfl, h⟩

theorem row_of_hasOne {U : Set ((interp d).MapRel A)} {p : (interp d).MapRel A}
    (h : HasOne U p) : p.1.1 = .row := by
  obtain ⟨c, -, hone, -⟩ := h
  exact ((one_iff _ _).mp hone).1

theorem not_wOne_sel {U : Set ((interp d).MapRel A)} {s : (interp d).MapRel A}
    (hs : s.1.1 = .sel) (c : (interp d).MapRel A) : ¬WOne U s c := by
  rintro ⟨hone, -⟩
  have := ((one_iff _ _).mp hone).1
  rw [hs] at this
  cases this

theorem rowSumN_eq_zero [Finite A] (U : Set ((interp d).MapRel A)) (p : (interp d).MapRel A) :
    rowSumN U p = 0 ↔ ¬HasOne U p := by
  have := (interp d).mapRel_finite A
  rw [rowSumN, Finite.card_eq_zero_iff, isEmpty_subtype]
  simp only [HasOne, not_exists, not_and]

/-- The rows before the selected row, ascending ranking functions (selected row last). -/
theorem prec_asc [Finite A] (q : Problem.Param) (hq : q ≠ .maxDsc) (U : Set ((interp true).MapRel A))
    {s : (interp true).MapRel A} (hs : s.1.1 = .sel) (b : (interp true).MapRel A) :
    Prec q U b s ↔ b.1.1 = .row ∧ ¬HasOne U b := by
  have hs1 : ¬HasOne U s := fun ⟨c, _, h⟩ => not_wOne_sel hs c h
  have hlt : RowLt b s ↔ b.1.1 = .row := by
    rw [rowLt_iff, hs]
    simp
  cases q
  · simp only [Prec, hs1, hlt]
    tauto
  · exact absurd rfl hq
  · have h0 : rowSumN U s = 0 := (rowSumN_eq_zero U s).mpr hs1
    simp only [Prec, h0, Nat.not_lt_zero, false_or, rowSumN_eq_zero, hlt]
    tauto
  · have hl : ¬LexLtS U b s := fun ⟨c, _, _, _, h⟩ => not_wOne_sel hs c h
    have hsame : SameRow U b s ↔ ¬HasOne U b := by
      simp only [SameRow, HasOne, not_exists, not_and]
      exact forall_congr' fun c => imp_congr_right fun _ =>
        ⟨fun h h' => not_wOne_sel hs c (h.mp h'), fun h => iff_of_false h (not_wOne_sel hs c)⟩
    simp only [Prec, hl, hsame, hlt, false_or]
    tauto

/-- The rows before the selected row, `r^dsc_Max` (selected row first). -/
theorem prec_dsc (U : Set ((interp false).MapRel A))
    {s : (interp false).MapRel A} (hs : s.1.1 = .sel) (b : (interp false).MapRel A) :
    Prec .maxDsc U b s ↔ HasOne U b := by
  have hs1 : ¬HasOne U s := fun ⟨c, _, h⟩ => not_wOne_sel hs c h
  have hlt : ¬RowLt b s := by
    rw [rowLt_iff, hs]
    simp
  simp only [Prec, hs1, hlt]
  tauto

theorem good_asc [Finite A] [Nonempty A] (q : Problem.Param) (hq : q ≠ .maxDsc)
    (U : Set ((interp true).MapRel A)) :
    Good q U ↔ ∀ b : (interp true).MapRel A, b.1.1 = .row → HasOne U b := by
  have := (interp true).mapRel_finite A
  obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
  have hk : Nat.card {x : (interp true).MapRel A // IsK x} = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨⟨(.mk, ![m, m]), (realize_minF _).mpr ⟨rfl, hm⟩⟩, (isK_iff _).mpr rfl⟩, fun y => ?_⟩
    obtain ⟨y, hy⟩ := y
    rw [isK_iff] at hy
    obtain ⟨h1, h2⟩ := dom_mk_asc rfl hy
    have h0 : y.1.2 0 = m := le_antisymm (h2 m) (hm _)
    exact Subtype.ext (ext' hy h0 (h1.symm.trans h0))
  unfold Good pos
  rw [hk]
  constructor
  · rintro ⟨s, hs, hpos⟩ b hb
    rw [isSel_iff] at hs
    have h0 : Nat.card {b // IsRow b ∧ Prec q U b s} = 0 := by omega
    rw [Finite.card_eq_zero_iff, isEmpty_subtype] at h0
    by_contra hc
    exact h0 b ⟨(isRow_iff _).mpr (Or.inl hb), (prec_asc q hq U hs b).mpr ⟨hb, hc⟩⟩
  · intro h
    refine ⟨selPt true m hm, (isSel_iff _).mpr rfl, ?_⟩
    have : Nat.card {b // IsRow b ∧ Prec q U b (selPt true m hm)} = 0 := by
      rw [Finite.card_eq_zero_iff, isEmpty_subtype]
      rintro b ⟨-, hp⟩
      rw [prec_asc q hq U rfl b] at hp
      exact hp.2 (h b hp.1)
    omega

theorem good_dsc [Finite A] [Nonempty A] (U : Set ((interp false).MapRel A)) :
    Good .maxDsc U ↔ ∃ b : (interp false).MapRel A, b.1.1 = .row ∧ ¬HasOne U b := by
  have := (interp false).mapRel_finite A
  have hk : Nat.card {x : (interp false).MapRel A // IsK x} =
      Nat.card {x : (interp false).MapRel A // x.1.1 = .row} := by
    refine Nat.card_congr
      { toFun := fun x => ⟨⟨(.row, x.1.1.2),
          (realize_edgeF _).mpr (dom_mk_dsc rfl ((isK_iff _).mp x.2))⟩, rfl⟩
        invFun := fun x => ⟨⟨(.mk, x.1.1.2), (realize_edgeF _).mpr (dom_row x.2)⟩,
          (isK_iff _).mpr rfl⟩
        left_inv := fun x => Subtype.ext (Subtype.ext (Prod.ext ((isK_iff _).mp x.2).symm rfl))
        right_inv := fun x => Subtype.ext (Subtype.ext (Prod.ext x.2.symm rfl)) }
  have hr : ∀ s : (interp false).MapRel A, s.1.1 = .sel →
      Nat.card {b // IsRow b ∧ Prec .maxDsc U b s} =
        Nat.card {b : (interp false).MapRel A // b.1.1 = .row ∧ HasOne U b} := fun s hs =>
    Nat.card_congr (Equiv.subtypeEquivRight fun b => by
      rw [prec_dsc U hs b, isRow_iff]
      exact ⟨fun h => ⟨row_of_hasOne h.2, h.2⟩, fun h => ⟨Or.inl h.1, h.2⟩⟩)
  unfold Good pos
  rw [hk]
  constructor
  · rintro ⟨s, hs, hpos⟩
    rw [hr s ((isSel_iff _).mp hs)] at hpos
    exact (card_and_lt _ _).mp hpos
  · intro h
    obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
    refine ⟨selPt false m hm, (isSel_iff _).mpr rfl, ?_⟩
    rw [hr _ rfl]
    exact (card_and_lt _ _).mpr h

theorem UC_left (U : Set ((interp d).MapRel A)) (hU : ∀ c ∈ U, IsCol c) :
    UC d (fun v => colPt d v ∈ U) = U := by
  ext p
  constructor
  · rintro ⟨ht, h⟩
    have : p = colPt d (p.1.2 0) := ext' ht rfl (dom_col ht).symm
    rw [this]
    exact h
  · intro hp
    have ht := (isCol_iff _).mp (hU p hp)
    refine ⟨ht, ?_⟩
    have : p = colPt d (p.1.2 0) := ext' ht rfl (dom_col ht).symm
    show colPt d (p.1.2 0) ∈ U
    rw [← this]
    exact hp

theorem countOn_eq' (q : Problem.Param) (Φ : (A → Prop) → Prop)
    (hΦ : ∀ C, Good q (UC d C) ↔ Φ C) :
    countOn q ((interp d).MapRel A) = Nat.card {C : A → Prop // Φ C} := by
  unfold countOn
  refine Nat.card_congr
    { toFun := fun U => ⟨fun v => colPt d v ∈ U.1,
        (hΦ _).mp (by rw [UC_left U.1 U.2.1]; exact U.2.2)⟩
      invFun := fun C => ⟨UC d C.1, fun c hc => (isCol_iff _).mpr hc.1, (hΦ _).mpr C.2⟩
      left_inv := fun U => Subtype.ext (UC_left U.1 U.2.1)
      right_inv := fun C => Subtype.ext (funext fun v => propext ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩) }

theorem count_asc [Finite A] [Nonempty A] (q : Problem.Param) (hq : q ≠ .maxDsc) :
    countOn q ((interp true).MapRel A) = Nat.card {C : A → Prop // GVertexCover A C} :=
  countOn_eq' q _ fun C => by
    rw [good_asc q hq]
    constructor
    · intro h x y hne hadj
      exact ((hasOne_UC C (rowPt true x y ⟨hne, hadj⟩)).mp (h _ rfl)).2
    · intro h b hb
      exact (hasOne_UC C b).mpr ⟨hb, h _ _ (dom_row hb).1 (dom_row hb).2⟩

theorem count_dsc [Finite A] [Nonempty A] :
    countOn .maxDsc ((interp false).MapRel A) = Nat.card {C : A → Prop // ¬GVertexCover A C} :=
  countOn_eq' .maxDsc _ fun C => by
    rw [good_dsc]
    simp only [GVertexCover, not_forall]
    constructor
    · rintro ⟨b, hb, h⟩
      rw [hasOne_UC] at h
      exact ⟨_, _, (dom_row hb).1, (dom_row hb).2, fun h' => h ⟨hb, h'⟩⟩
    · rintro ⟨x, y, hne, hadj, h⟩
      exact ⟨rowPt false x y ⟨hne, hadj⟩, rfl, fun h' => h ((hasOne_UC C _).mp h').2⟩

omit [LinearOrder A] in
theorem card_cover_add [Finite A] :
    Nat.card {C : A → Prop // GVertexCover A C} + Nat.card {C : A → Prop // ¬GVertexCover A C} =
      2 ^ Nat.card A := by
  classical
  rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl _), Nat.card_fun,
    Nat.card_eq_fintype_card (α := Prop), Fintype.card_prop]

end Count

/-- The direction of the ranking function: ascending, except for `r^dsc_Max`. -/
def asc : Problem.Param → Bool
  | .maxDsc => false
  | _ => true

/-- **The reduction** from counting the vertex covers of a graph. -/
noncomputable def red (q : Problem.Param) : SharpAllVertexCovers ≤ᶜ[≤] problem q where
  Tag := Tg
  dim := 2
  toRelInterpretation := interp (asc q)
  dom_nonempty := fun A _ _ _ _ =>
    ⟨.col, fun _ => Classical.arbitrary A, (realize_eqF (0 : Fin 2) 1 _).mpr rfl⟩
  post := match q with
    | .maxDsc => .sub (.pow2 .univ) .oracle
    | _ => .oracle
  correct := fun A _ _ _ _ => by
    cases q
    · exact (count_asc _ (by decide)).symm
    · change Nat.card {C : A → Prop // GVertexCover A C} =
        2 ^ PolyTerm.univ.eval A - countOn .maxDsc ((interp false).MapRel A)
      rw [PolyTerm.eval_univ, count_dsc, ← card_cover_add]
      omega
    · exact (count_asc _ (by decide)).symm
    · exact (count_asc _ (by decide)).symm

end Thm12

/-- **Theorem 12**, through the reduction of Lemma 14. -/
theorem thm12 : MainStatement := fun q =>
  DescriptiveComplexity.CountingClass.OneCallHard.of_oneCall
    ((Thm12.red q).restrict (Spec.wfSentence q) fun _ _ _ _ _ =>
      (Spec.realize_wfSentence q).mpr Thm12.wf_interp)
    DescriptiveComplexity.sharpAllVertexCovers_sharpP_oneCallComplete.2
