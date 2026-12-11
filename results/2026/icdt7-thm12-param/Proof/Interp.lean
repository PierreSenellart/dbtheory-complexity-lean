import Spec
import DescriptiveComplexity.Problems.Sat.CountingRestricted

/-!
# The matrix of Lemma 14, as a first-order interpretation of a graph

Lemma 14 of the paper builds, from a positive CNF formula `φ = D₁ ∧ … ∧ D_ℓ` over the
variables `X₁, …, X_m` and a number `k ≥ 1`, the `{0,1}`-matrix whose columns are the
variables and whose rows are `k - 1` zero rows, the incidence rows of the clauses, and a last
zero row. We start from a graph, i.e., the monotone 2-CNF formula with one clause `x ∨ y` per
edge `{x, y}`, whose models are the vertex covers of the graph (counting them is one-call
`#P`-hard in the library: `sharpAllVertexCovers_sharpP_oneCallComplete`).

The interpretation has dimension `2` and the tags `Tg n` (`n = k - 1`):
* `zero j` (`j < n`): the `j`-th leading zero row, on the single tuple `(min, min)`;
* `edge`: one row per pair `(x, y)` with `x ≠ y` adjacent, with `1`s in the columns `x`, `y`;
* `target`: the last zero row, on `(min, min)`;
* `col`: one column per vertex `x`, on the tuple `(x, x)`.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

/-- The tags of the interpretation. -/
inductive Tg (n : ℕ) where
  | zero : Fin n → Tg n
  | edge
  | target
  | col
deriving DecidableEq, Fintype

variable {n : ℕ}

/-- The position of a row tag in the order of the rows. -/
def Tg.rank : Tg n → ℕ
  | .zero j => j.1
  | .edge => n
  | .target => n + 1
  | .col => n + 2

/-- The tag of a row (not a column). -/
def Tg.isRow : Tg n → Bool
  | .col => false
  | _ => true

/-- The ordered expansion of graphs. -/
abbrev GLo : Language := Language.graph.sum Language.order

/-- `x < y`, as a formula. -/
noncomputable def ltF {α : Type} (x y : α) : GLo.Formula α :=
  Relations.formula₂ leSymb (Term.var x) (Term.var y) ⊓ ∼((Term.var x).equal (Term.var y))

/-- `x = y`, as a formula. -/
def eqF {α : Type} (x y : α) : GLo.Formula α := (Term.var x).equal (Term.var y)

/-- The domain of a singleton tag: `w 0 = w 1` is the minimum. -/
noncomputable def minDomF : GLo.Formula (Fin 2) :=
  eqF 0 1 ⊓
    BoundedFormula.all (Relations.boundedFormula₂ leSymb (Term.var (Sum.inl 0))
      (Term.var (Sum.inr 0)))

/-- The lexicographic order on pairs. -/
noncomputable def lexF : GLo.Formula (Fin 2 × Fin 2) :=
  ltF (0, 0) (1, 0) ⊔ (eqF (0, 0) (1, 0) ⊓ ltF (0, 1) (1, 1))

/-- The column of the second argument is an end of the edge of the first. -/
def oneF : GLo.Formula (Fin 2 × Fin 2) :=
  eqF (1, 0) (0, 0) ⊔ eqF (1, 0) (0, 1)

/-- The interpretation. -/
noncomputable def interp (n : ℕ) : RelFOInterpretation GLo Language.rankedMatrix (Tg n) 2 where
  relFormula {l} R :=
    match l, R with
    | _, .row => fun t => if (t 0).isRow then ⊤ else ⊥
    | _, .upto => fun t => if (t 0).isRow then ⊤ else ⊥
    | _, .col => fun t => if t 0 = .col then ⊤ else ⊥
    | _, .colLt => fun t => if t 0 = .col ∧ t 1 = .col then ltF (0, 0) (1, 0) else ⊥
    | _, .one => fun t => if t 0 = .edge ∧ t 1 = .col then oneF else ⊥
    | _, .rowLt => fun t =>
        if t 0 = .edge ∧ t 1 = .edge then lexF
        else if (t 0).isRow ∧ (t 1).isRow ∧ (t 0).rank < (t 1).rank then ⊤ else ⊥
  domFormula := fun t =>
    match t with
    | .zero _ => minDomF
    | .target => minDomF
    | .edge => edgeDomF
    | .col => eqF 0 1

section Realize

variable {A : Type} [Language.graph.Structure A] [LinearOrder A]

@[simp] theorem realize_ltF {α : Type} {x y : α} {v : α → A} :
    (ltF x y).Realize v ↔ v x < v y := by
  simp [ltF, Formula.realize_rel₂, lt_iff_le_and_ne]

@[simp] theorem realize_eqF {α : Type} {x y : α} {v : α → A} :
    (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF]

theorem realize_minDomF {w : Fin 2 → A} :
    minDomF.Realize w ↔ w 0 = w 1 ∧ ∀ z, w 0 ≤ z := by
  simp only [minDomF, Formula.realize_inf, realize_eqF]
  simp [Formula.Realize, BoundedFormula.realize_rel₂, Fin.snoc]

/-- The interpreted structure. -/
abbrev B (n : ℕ) (A : Type) [Language.graph.Structure A] [LinearOrder A] : Type := (interp n).MapRel A

open Spec

variable {n : ℕ}

theorem dom_iff (p : B n A) : ((interp n).domFormula p.1.1).Realize p.1.2 := p.2

theorem rmRow_iff (p : B n A) : RMRow p ↔ p.1.1.isRow = true := by
  unfold RMRow
  rw [RelFOInterpretation.relMap_mapRel]
  simp only [interp]
  split_ifs with h <;> simp_all

theorem rmUpto_iff (p : B n A) : RMUpto p ↔ p.1.1.isRow = true := by
  unfold RMUpto
  rw [RelFOInterpretation.relMap_mapRel]
  simp only [interp]
  split_ifs with h <;> simp_all

theorem rmCol_iff (p : B n A) : RMCol p ↔ p.1.1 = .col := by
  unfold RMCol
  rw [RelFOInterpretation.relMap_mapRel]
  simp only [interp]
  split_ifs with h <;> simp_all

theorem rmColLt_iff (p q : B n A) :
    RMColLt p q ↔ p.1.1 = .col ∧ q.1.1 = .col ∧ p.1.2 0 < q.1.2 0 := by
  unfold RMColLt
  rw [RelFOInterpretation.relMap_mapRel]
  simp only [interp]
  split_ifs with h <;> simp_all

theorem rmOne_iff (p q : B n A) :
    RMOne p q ↔ p.1.1 = .edge ∧ q.1.1 = .col ∧ (q.1.2 0 = p.1.2 0 ∨ q.1.2 0 = p.1.2 1) := by
  unfold RMOne
  rw [RelFOInterpretation.relMap_mapRel]
  simp only [interp]
  split_ifs with h <;> simp_all [oneF]

theorem rmRowLt_iff (p q : B n A) :
    RMRowLt p q ↔ (p.1.1 = .edge ∧ q.1.1 = .edge ∧
        (p.1.2 0 < q.1.2 0 ∨ (p.1.2 0 = q.1.2 0 ∧ p.1.2 1 < q.1.2 1))) ∨
      (¬(p.1.1 = .edge ∧ q.1.1 = .edge) ∧ p.1.1.isRow = true ∧ q.1.1.isRow = true ∧
        p.1.1.rank < q.1.1.rank) := by
  unfold RMRowLt
  rw [RelFOInterpretation.relMap_mapRel]
  simp only [interp]
  split_ifs with h h' <;> simp_all [lexF]

theorem dom_min {p : B n A} (h : p.1.1.isRow = true) (he : p.1.1 ≠ .edge) :
    p.1.2 0 = p.1.2 1 ∧ ∀ z, p.1.2 0 ≤ z := by
  obtain ⟨⟨t, w⟩, hw⟩ := p
  cases t with
  | zero j => exact realize_minDomF.mp hw
  | target => exact realize_minDomF.mp hw
  | edge => exact absurd rfl he
  | col => simp [Tg.isRow] at h

theorem dom_edge {p : B n A} (he : p.1.1 = .edge) :
    p.1.2 0 ≠ p.1.2 1 ∧ RelMap Language.adj ![p.1.2 0, p.1.2 1] := by
  obtain ⟨⟨t, w⟩, hw⟩ := p
  subst he
  simpa [interp, edgeDomF, Formula.realize_rel₂] using hw

theorem dom_col {p : B n A} (he : p.1.1 = .col) : p.1.2 0 = p.1.2 1 := by
  obtain ⟨⟨t, w⟩, hw⟩ := p
  subst he
  simpa [interp] using hw

theorem B_ext {p q : B n A} (h : p.1.1 = q.1.1) (h0 : p.1.2 0 = q.1.2 0)
    (h1 : p.1.2 1 = q.1.2 1) : p = q := by
  obtain ⟨⟨t, w⟩, hw⟩ := p
  obtain ⟨⟨t', w'⟩, hw'⟩ := q
  simp only at h h0 h1
  subst h
  refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
  fin_cases i
  · exact h0
  · exact h1

/-- The key of a row in the order of the rows. -/
def key (p : B n A) : ℕ ×ₗ (A ×ₗ A) := toLex (p.1.1.rank, toLex (p.1.2 0, p.1.2 1))

theorem rank_inj {t t' : Tg n} (h : t.isRow = true) (h' : t'.isRow = true)
    (hr : t.rank = t'.rank) : t = t' := by
  cases t <;> cases t' <;> simp_all [Tg.rank, Tg.isRow, Fin.ext_iff] <;> omega

theorem key_inj {p q : B n A} (hp : p.1.1.isRow = true) (hq : q.1.1.isRow = true)
    (h : key p = key q) : p = q := by
  simp only [key, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨hr, h0, h1⟩ := h
  have ht := rank_inj hp hq hr
  by_cases he : p.1.1 = .edge
  · exact B_ext ht h0 h1
  · have hq' : q.1.1 ≠ .edge := ht ▸ he
    obtain ⟨a0, a1⟩ := dom_min hp he
    obtain ⟨b0, b1⟩ := dom_min hq hq'
    have : p.1.2 0 = q.1.2 0 := le_antisymm (a1 _) (b1 _)
    exact B_ext ht this (a0.symm.trans (this.trans b0))

theorem rmRowLt_iff_key (p q : B n A) :
    RMRowLt p q ↔ p.1.1.isRow = true ∧ q.1.1.isRow = true ∧ key p < key q := by
  rw [rmRowLt_iff]
  simp only [key, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (⟨hp, hq, h⟩ | ⟨hn, hp, hq, h⟩)
    · rw [hp, hq]
      exact ⟨rfl, rfl, Or.inr ⟨rfl, h⟩⟩
    · exact ⟨hp, hq, Or.inl h⟩
  · rintro ⟨hp, hq, h | ⟨hr, h⟩⟩
    · by_cases hb : p.1.1 = .edge ∧ q.1.1 = .edge
      · rw [hb.1, hb.2] at h
        exact absurd h (lt_irrefl _)
      · exact Or.inr ⟨hb, hp, hq, h⟩
    · by_cases he : p.1.1 = .edge
      · have hq' : q.1.1 = .edge := rank_inj hp hq hr ▸ he
        exact Or.inl ⟨he, hq', h⟩
      · exfalso
        have ht := rank_inj hp hq hr
        have hq' : q.1.1 ≠ .edge := ht ▸ he
        obtain ⟨a0, a1⟩ := dom_min hp he
        obtain ⟨b0, b1⟩ := dom_min hq hq'
        have e0 : p.1.2 0 = q.1.2 0 := le_antisymm (a1 _) (b1 _)
        have e1 : p.1.2 1 = q.1.2 1 := a0.symm.trans (e0.trans b0)
        rw [e0, e1] at h
        simp at h

theorem wf_B [Nonempty A] [Finite A] : WF (B n A) := by
  have hmin : ∃ a : A, ∀ z, a ≤ z := by
    have := Fintype.ofFinite A
    exact ⟨Finset.univ.min' Finset.univ_nonempty, fun z => Finset.min'_le _ _ (Finset.mem_univ _)⟩
  obtain ⟨a, ha⟩ := hmin
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [rmRow_iff, rmCol_iff]
    cases h : p.1.1 <;> simp [Tg.isRow]
  · intro p q h
    rw [rmRowLt_iff_key] at h
    exact ⟨(rmRow_iff p).mpr h.1, (rmRow_iff q).mpr h.2.1⟩
  · intro p q h
    rw [rmColLt_iff] at h
    exact ⟨(rmCol_iff p).mpr h.1, (rmCol_iff q).mpr h.2.1⟩
  · intro p q h
    rw [rmOne_iff] at h
    refine ⟨(rmRow_iff p).mpr (by rw [h.1]; rfl), (rmCol_iff q).mpr h.2.1⟩
  · intro p h
    exact (rmRow_iff p).mpr ((rmUpto_iff p).mp h)
  · intro p h
    rw [rmRowLt_iff_key] at h
    exact lt_irrefl _ h.2.2
  · intro p q r h
    simp only [rmRowLt_iff_key] at h ⊢
    exact ⟨h.1.1, h.2.2.1, h.1.2.2.trans h.2.2.2⟩
  · intro p q h
    rw [rmRow_iff, rmRow_iff] at h
    rw [rmRowLt_iff_key, rmRowLt_iff_key]
    rcases lt_trichotomy (key p) (key q) with h' | h' | h'
    · exact Or.inr (Or.inl ⟨h.1, h.2, h'⟩)
    · exact Or.inl (key_inj h.1 h.2 h')
    · exact Or.inr (Or.inr ⟨h.2, h.1, h'⟩)
  · intro p h
    rw [rmColLt_iff] at h
    exact lt_irrefl _ h.2.2
  · intro p q r h
    simp only [rmColLt_iff] at h ⊢
    exact ⟨h.1.1, h.2.2.1, h.1.2.2.trans h.2.2.2⟩
  · intro p q h
    rw [rmCol_iff, rmCol_iff] at h
    rw [rmColLt_iff, rmColLt_iff]
    rcases lt_trichotomy (p.1.2 0) (q.1.2 0) with h' | h' | h'
    · exact Or.inr (Or.inl ⟨h.1, h.2, h'⟩)
    · exact Or.inl (B_ext (h.1.trans h.2.symm) h' ((dom_col h.1).symm.trans (h'.trans (dom_col h.2))))
    · exact Or.inr (Or.inr ⟨h.2, h.1, h'⟩)
  · refine ⟨⟨(.target, ![a, a]), ?_⟩, ?_⟩
    · simp [interp, realize_minDomF, ha]
    · exact (rmUpto_iff _).mpr rfl
  · intro p q h
    rw [rmUpto_iff]
    rw [rmRowLt_iff_key] at h
    exact h.2.1

end Realize

end Proof
