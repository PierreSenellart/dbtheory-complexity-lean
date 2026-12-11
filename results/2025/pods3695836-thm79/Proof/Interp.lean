import Proof.Comb
import DescriptiveComplexity.Problems.MaxCut

/-!
# The first-order interpretation of the reduction from Max Cut

From an ordered arc-marked graph `A`, the structure `(interp q).Map A` (tags `Tg`, dimension 2)
has

* a constant element `pt vtx v` for every vertex `v`,
* single constant elements for `c₁`, `c₂` (the same as `c₁` when `q.c₁ = q.c₂`), `d` and `⊥`,
  built on the minimum of the order,
* a `T`-fact element `eP u v` for every arc `u → v` with `u ≠ v` (key `(u, v)`, value `-1`),
  a `T`-fact element `pt df v` for every vertex (key `(v, v)`, value `m`), and one fact element
  for `⊥` (key `(⊥, ⊥)`, value `K`, the number of marked pairs),
* the bit positions `(pos1, w)` and `(pos2, w)`; the order on positions is empty, so that every
  position has rank `0` and a value is the number of its bits (a unary encoding).
-/

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity
open Problem Spec

set_option linter.unusedSimpArgs false

namespace Proof79

/-- The tags of the interpretation. -/
inductive Tg
  | vtx | c1 | c2 | d | bot | ef | df | bf | pos1 | pos2
  deriving DecidableEq, Inhabited

instance : Fintype Tg :=
  ⟨{.vtx, .c1, .c2, .d, .bot, .ef, .df, .bf, .pos1, .pos2}, by intro x; cases x <;> simp⟩

/-- The source vocabulary: arc-marked graphs with a linear order. -/
abbrev SL : FirstOrder.Language.{0, 0} := Language.markedArcGraph.sum Language.order

section Formulas

variable {α : Type}

/-- Equality of two free variables. -/
def eqF (x y : α) : SL.Formula α := Term.equal (Term.var x) (Term.var y)

/-- The free variable `x` is the minimum. -/
def minF (x : α) : SL.Formula α :=
  BoundedFormula.all (Term.le (Term.var (Sum.inl x)) (Term.var (Sum.inr 0)))

/-- The arc symbol, in the ordered vocabulary. -/
abbrev sAdj : SL.Relations 2 := Sum.inl magAdj

/-- The marked-pair symbol, in the ordered vocabulary. -/
abbrev sMarked : SL.Relations 2 := Sum.inl magMarked

/-- An arc. -/
def adjF (x y : α) : SL.Formula α :=
  Relations.formula₂ sAdj (Term.var x) (Term.var y)

/-- A marked pair. -/
def markedF (x y : α) : SL.Formula α :=
  Relations.formula₂ sMarked (Term.var x) (Term.var y)

variable {A : Type} [Language.markedArcGraph.Structure A] [LinearOrder A] (v : α → A)

@[simp] theorem realize_eqF (x y : α) : (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF]

@[simp] theorem realize_minF (x : α) : (minF x).Realize v ↔ ∀ y, v x ≤ y := by
  simp [minF, Formula.Realize, Fin.snoc]

@[simp] theorem realize_adjF (x y : α) : (adjF x y).Realize v ↔ MAGAdj (v x) (v y) := by
  unfold adjF
  rw [Formula.realize_rel₂]
  exact Iff.rfl

@[simp] theorem realize_markedF (x y : α) :
    (markedF x y).Realize v ↔ MAGMarked (v x) (v y) := by
  unfold markedF
  rw [Formula.realize_rel₂]
  exact Iff.rfl

end Formulas

/-- Argument `i` is a diagonal pair. -/
def diagF {n : ℕ} (i : Fin n) : SL.Formula (Fin n × Fin 2) := eqF (i, 0) (i, 1)

/-- Argument `i` is the pair `(min, min)`. -/
def cstF {n : ℕ} (i : Fin n) : SL.Formula (Fin n × Fin 2) := minF (i, 0) ⊓ minF (i, 1)

/-- The tag of the element standing for `c₂`: that of `c₁` when the constants coincide. -/
def c2T (q : Param) : Tg := if q.c₁ = q.c₂ then .c1 else .c2

/-- The interpretation. -/
def interp (q : Param) : FOInterpretation SL (Spec.L q) Tg 2 where
  relFormula {n} R :=
    match n, (R : Spec.Rel n) with
    | _, .s1 => fun t =>
        if t 0 = .vtx ∧ (t 1 = .c1 ∨ t 1 = .d) then diagF 0 ⊓ cstF 1
        else if t 0 = .bot ∧ t 1 = .c1 then cstF 0 ⊓ cstF 1 else ⊥
    | _, .s2 => fun t =>
        if t 0 = .vtx ∧ (t 1 = c2T q ∨ t 1 = .d) then diagF 0 ⊓ cstF 1
        else if t 0 = .bot ∧ t 1 = c2T q then cstF 0 ⊓ cstF 1 else ⊥
    | _, .tkey => fun t =>
        if t 0 = .ef ∧ t 1 = .vtx ∧ t 2 = .vtx then
          adjF (0, 0) (0, 1) ⊓ ∼(eqF (0, 0) (0, 1)) ⊓ diagF 1 ⊓ diagF 2 ⊓ eqF (1, 0) (0, 0) ⊓
            eqF (2, 0) (0, 1)
        else if t 0 = .df ∧ t 1 = .vtx ∧ t 2 = .vtx then
          diagF 0 ⊓ diagF 1 ⊓ diagF 2 ⊓ eqF (1, 0) (0, 0) ⊓ eqF (2, 0) (0, 0)
        else if t 0 = .bf ∧ t 1 = .bot ∧ t 2 = .bot then cstF 0 ⊓ cstF 1 ⊓ cstF 2
        else ⊥
    | _, .tneg => fun t => if t 0 = .ef then ⊤ else ⊥
    | _, .tbit => fun t =>
        if t 0 = .df ∧ (t 1 = .pos1 ∨ t 1 = .pos2) then ⊤
        else if t 0 = .bf ∧ t 1 = .pos1 then markedF (1, 0) (1, 1) else ⊥
    | _, .kneg => fun _ => ⊥
    | _, .kbit => fun _ => ⊥
    | _, .posn => fun t => if t 0 = .pos1 ∨ t 0 = .pos2 then ⊤ else ⊥
    | _, .le => fun _ => ⊥
    | _, .mark1 => fun t => if t 0 = .c1 then cstF 0 else ⊥
    | _, .mark2 => fun t => if t 0 = c2T q then cstF 0 else ⊥

section Unfold

variable (q : Param)

theorem interp_s1 (t : Fin 2 → Tg) : (interp q).relFormula rS1 t =
    if t 0 = .vtx ∧ (t 1 = .c1 ∨ t 1 = .d) then diagF 0 ⊓ cstF 1
    else if t 0 = .bot ∧ t 1 = .c1 then cstF 0 ⊓ cstF 1 else ⊥ := rfl

theorem interp_s2 (t : Fin 2 → Tg) : (interp q).relFormula rS2 t =
    if t 0 = .vtx ∧ (t 1 = c2T q ∨ t 1 = .d) then diagF 0 ⊓ cstF 1
    else if t 0 = .bot ∧ t 1 = c2T q then cstF 0 ⊓ cstF 1 else ⊥ := rfl

theorem interp_tkey (t : Fin 3 → Tg) : (interp q).relFormula rTKey t =
    if t 0 = .ef ∧ t 1 = .vtx ∧ t 2 = .vtx then
      adjF (0, 0) (0, 1) ⊓ ∼(eqF (0, 0) (0, 1)) ⊓ diagF 1 ⊓ diagF 2 ⊓ eqF (1, 0) (0, 0) ⊓
        eqF (2, 0) (0, 1)
    else if t 0 = .df ∧ t 1 = .vtx ∧ t 2 = .vtx then
      diagF 0 ⊓ diagF 1 ⊓ diagF 2 ⊓ eqF (1, 0) (0, 0) ⊓ eqF (2, 0) (0, 0)
    else if t 0 = .bf ∧ t 1 = .bot ∧ t 2 = .bot then cstF 0 ⊓ cstF 1 ⊓ cstF 2
    else ⊥ := rfl

theorem interp_tneg (t : Fin 1 → Tg) : (interp q).relFormula rTNeg t =
    if t 0 = .ef then ⊤ else ⊥ := rfl

theorem interp_tbit (t : Fin 2 → Tg) : (interp q).relFormula rTBit t =
    if t 0 = .df ∧ (t 1 = .pos1 ∨ t 1 = .pos2) then ⊤
    else if t 0 = .bf ∧ t 1 = .pos1 then markedF (1, 0) (1, 1) else ⊥ := rfl

theorem interp_kneg (t : Fin 0 → Tg) : (interp q).relFormula rKNeg t = ⊥ := rfl

theorem interp_kbit (t : Fin 1 → Tg) : (interp q).relFormula rKBit t = ⊥ := rfl

theorem interp_posn (t : Fin 1 → Tg) : (interp q).relFormula rPosn t =
    if t 0 = .pos1 ∨ t 0 = .pos2 then ⊤ else ⊥ := rfl

theorem interp_le (t : Fin 2 → Tg) : (interp q).relFormula rLe t = ⊥ := rfl

theorem interp_mark1 (t : Fin 1 → Tg) : (interp q).relFormula rMark1 t =
    if t 0 = .c1 then cstF 0 else ⊥ := rfl

theorem interp_mark2 (t : Fin 1 → Tg) : (interp q).relFormula rMark2 t =
    if t 0 = c2T q then cstF 0 else ⊥ := rfl

end Unfold

section Map

variable {q : Param} {A : Type} [Language.markedArcGraph.Structure A] [LinearOrder A]

/-- The point of tag `t` on the constant pair `(v, v)`. -/
def pt (q : Param) (t : Tg) (v : A) : (interp q).Map A := (t, fun _ => v)

/-- The fact element of the arc `u → v`. -/
def eP (q : Param) (u v : A) : (interp q).Map A := (Tg.ef, ![u, v])

/-- The tag of a point. -/
def tg (a : (interp q).Map A) : Tg := a.1

/-- The coordinates of a point. -/
def cd (a : (interp q).Map A) : Fin 2 → A := a.2

omit [Language.markedArcGraph.Structure A] [LinearOrder A] in
theorem eq_pt' {a : Tg × (Fin 2 → A)} {t : Tg} {v : A} :
    a = (t, fun _ => v) ↔ a.1 = t ∧ a.2 0 = v ∧ a.2 1 = v := by
  simp [Prod.ext_iff, funext_iff, Fin.forall_fin_two]

omit [Language.markedArcGraph.Structure A] [LinearOrder A] in
theorem eq_pt {a : (interp q).Map A} {t : Tg} {v : A} :
    a = pt q t v ↔ tg a = t ∧ cd a 0 = v ∧ cd a 1 = v := eq_pt'

omit [Language.markedArcGraph.Structure A] [LinearOrder A] in
theorem eq_eP' {a : Tg × (Fin 2 → A)} {u v : A} :
    a = (Tg.ef, ![u, v]) ↔ a.1 = .ef ∧ a.2 0 = u ∧ a.2 1 = v := by
  simp [Prod.ext_iff, funext_iff, Fin.forall_fin_two]

omit [Language.markedArcGraph.Structure A] [LinearOrder A] in
theorem eq_eP {a : (interp q).Map A} {u v : A} :
    a = eP q u v ↔ tg a = .ef ∧ cd a 0 = u ∧ cd a 1 = v := eq_eP'

theorem relMap1 (R : (L q).Relations 1) (a : (interp q).Map A) :
    RelMap R ![a] ↔ ((interp q).relFormula R ![tg a]).Realize
      (fun p : Fin 1 × Fin 2 => ![cd a] p.1 p.2) := by
  rw [FOInterpretation.relMap_map]
  have h1 : (fun i => (![a] i).1) = ![tg a] := by funext i; fin_cases i; rfl
  have h2 : (fun p : Fin 1 × Fin 2 => (![a] p.1).2 p.2) = fun p => ![cd a] p.1 p.2 := by
    funext p; obtain ⟨i, j⟩ := p; fin_cases i; rfl
  rw [h1, h2]

theorem relMap2 (R : (L q).Relations 2) (a b : (interp q).Map A) :
    RelMap R ![a, b] ↔ ((interp q).relFormula R ![tg a, tg b]).Realize
      (fun p : Fin 2 × Fin 2 => ![cd a, cd b] p.1 p.2) := by
  rw [FOInterpretation.relMap_map]
  have h1 : (fun i => (![a, b] i).1) = ![tg a, tg b] := by funext i; fin_cases i <;> rfl
  have h2 : (fun p : Fin 2 × Fin 2 => (![a, b] p.1).2 p.2) = fun p => ![cd a, cd b] p.1 p.2 := by
    funext p; obtain ⟨i, j⟩ := p; fin_cases i <;> rfl
  rw [h1, h2]

theorem relMap3 (R : (L q).Relations 3) (a b c : (interp q).Map A) :
    RelMap R ![a, b, c] ↔ ((interp q).relFormula R ![tg a, tg b, tg c]).Realize
      (fun p : Fin 3 × Fin 2 => ![cd a, cd b, cd c] p.1 p.2) := by
  rw [FOInterpretation.relMap_map]
  have h1 : (fun i => (![a, b, c] i).1) = ![tg a, tg b, tg c] := by
    funext i; fin_cases i <;> rfl
  have h2 : (fun p : Fin 3 × Fin 2 => (![a, b, c] p.1).2 p.2) =
      fun p => ![cd a, cd b, cd c] p.1 p.2 := by
    funext p; obtain ⟨i, j⟩ := p; fin_cases i <;> rfl
  rw [h1, h2]

variable {mn : A} (hmn : ∀ y, mn ≤ y)
include hmn

omit [Language.markedArcGraph.Structure A] in
theorem min_iff (x : A) : (∀ y, x ≤ y) ↔ x = mn :=
  ⟨fun h => le_antisymm (h mn) (hmn x), fun h => h ▸ hmn⟩

theorem realize_cstF {n : ℕ} (i : Fin n) (v : Fin n × Fin 2 → A) :
    (cstF i).Realize v ↔ v (i, 0) = mn ∧ v (i, 1) = mn := by
  rw [cstF, Formula.realize_inf, realize_minF, realize_minF, min_iff hmn, min_iff hmn]

omit hmn in
theorem realize_diagF {n : ℕ} (i : Fin n) (v : Fin n × Fin 2 → A) :
    (diagF i).Realize v ↔ v (i, 0) = v (i, 1) := realize_eqF _ _ _

theorem S1_iff (a b : (interp q).Map A) :
    S1 a b ↔ (∃ v, a = pt q .vtx v ∧ (b = pt q .c1 mn ∨ b = pt q .d mn)) ∨
      (a = pt q .bot mn ∧ b = pt q .c1 mn) := by
  unfold S1
  rw [relMap2, interp_s1]
  split_ifs <;>
    simp only [Formula.realize_inf, realize_diagF, realize_cstF hmn, realize_eqF,
      Formula.realize_bot] <;>
    simp only [eq_pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;>
    aesop

theorem S2_iff (a b : (interp q).Map A) :
    S2 a b ↔ (∃ v, a = pt q .vtx v ∧ (b = pt q (c2T q) mn ∨ b = pt q .d mn)) ∨
      (a = pt q .bot mn ∧ b = pt q (c2T q) mn) := by
  unfold S2
  rw [relMap2, interp_s2]
  split_ifs <;>
    simp only [Formula.realize_inf, realize_diagF, realize_cstF hmn, realize_eqF,
      Formula.realize_bot] <;>
    simp only [eq_pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;>
    aesop

theorem TKey_iff (e a b : (interp q).Map A) :
    TKey e a b ↔ (∃ u v, MAGAdj u v ∧ u ≠ v ∧ e = eP q u v ∧ a = pt q .vtx u ∧ b = pt q .vtx v) ∨
      (∃ v, e = pt q .df v ∧ a = pt q .vtx v ∧ b = pt q .vtx v) ∨
      (e = pt q .bf mn ∧ a = pt q .bot mn ∧ b = pt q .bot mn) := by
  unfold TKey
  rw [relMap3, interp_tkey]
  split_ifs <;>
    simp only [Formula.realize_inf, realize_diagF, realize_cstF hmn, realize_eqF,
      Formula.realize_bot, Formula.realize_not, realize_adjF] <;>
    simp only [eq_pt, eq_eP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] <;>
    aesop

omit hmn in
theorem TNeg_iff (e : (interp q).Map A) : TNeg e ↔ tg e = .ef := by
  unfold TNeg
  rw [relMap1, interp_tneg]
  split_ifs <;> simp_all [Formula.realize_bot, Formula.realize_top]

omit hmn in
theorem TBit_iff (e p : (interp q).Map A) :
    TBit e p ↔ (tg e = .df ∧ (tg p = .pos1 ∨ tg p = .pos2)) ∨
      (tg e = .bf ∧ tg p = .pos1 ∧ MAGMarked (cd p 0) (cd p 1)) := by
  unfold TBit
  rw [relMap2, interp_tbit]
  split_ifs <;>
    simp only [Formula.realize_bot, Formula.realize_top, realize_markedF] <;>
    (try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]) <;>
    aesop

omit hmn in
theorem Posn_iff (p : (interp q).Map A) : Posn p ↔ tg p = .pos1 ∨ tg p = .pos2 := by
  unfold Posn
  rw [relMap1, interp_posn]
  split_ifs <;> simp_all [Formula.realize_bot, Formula.realize_top]

omit hmn in
theorem not_PLe (p p' : (interp q).Map A) : ¬PLe p p' := by
  unfold PLe
  rw [relMap2, interp_le]
  simp [Formula.realize_bot]

omit hmn in
theorem not_KBit (p : (interp q).Map A) : ¬KBit p := by
  unfold KBit
  rw [relMap1, interp_kbit]
  simp [Formula.realize_bot]

omit hmn in
theorem not_KNeg : ¬KNeg ((interp q).Map A) := by
  unfold KNeg
  rw [FOInterpretation.relMap_map, interp_kneg]
  simp [Formula.realize_bot]

theorem Mark1_iff (a : (interp q).Map A) : Mark1 a ↔ a = pt q .c1 mn := by
  unfold Mark1
  rw [relMap1, interp_mark1]
  split_ifs <;>
    simp only [realize_cstF hmn, Formula.realize_bot] <;>
    simp only [eq_pt, Matrix.cons_val_zero] <;>
    aesop

theorem Mark2_iff (a : (interp q).Map A) : Mark2 a ↔ a = pt q (c2T q) mn := by
  unfold Mark2
  rw [relMap1, interp_mark2]
  split_ifs <;>
    simp only [realize_cstF hmn, Formula.realize_bot] <;>
    simp only [eq_pt, Matrix.cons_val_zero] <;>
    aesop

end Map

end Proof79
