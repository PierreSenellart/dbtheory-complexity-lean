import Proof.CoreTile
import Proof.Struct
import DescriptiveComplexity.OrderWalk
import DescriptiveComplexity.Relativized

/-!
# The hardness interpretation: definitions

The reduction from `DescriptiveComplexity.WideTiling` to the complement of
`⪯^cod`-generalization-existence, as a relativized interpretation of dimension 3. Its output
encodes, in the format of `Spec`, the annotated CQ of `Proof.Core`: the query block carries one
loop per symbol, one positive block per digit carries `A_j`, and one negative block carries `B`.

* Points: `p0`, `p1` (the list positions 0 and 1, also the two bits of the elements of `A_j`),
  `pf` (the flag bit of the elements of `B`), one marker `pm F` per family of symbols, and the
  copies `pi1 a`, `pi2 a` (bits naming the indices of a symbol) and `pt a` (the tile bits).
* Blocks `bq`, `bp j` (for each digit `j`), `bn`.
* Atoms `at sd F pat` (side, family, bit pattern) with their entries `en sd F pat k`.
-/

set_option linter.unusedSectionVars false

namespace Proof

open DescriptiveComplexity FirstOrder Language Structure

/-- Families of symbols. -/
inductive Fm | cell | st | tr | el | er | h | v | w | s | nz | nyy
  deriving DecidableEq

instance : Fintype Fm :=
  ⟨{.cell, .st, .tr, .el, .er, .h, .v, .w, .s, .nz, .nyy}, by intro x; cases x <;> simp⟩

/-- Sides: the query, a positive example, the negative example. -/
inductive Sd | q | p | n deriving DecidableEq

instance : Fintype Sd := ⟨{.q, .p, .n}, by intro x; cases x <;> simp⟩

/-- Bit patterns. -/
abbrev Pat := Bool × Bool × Bool × Bool

/-- The tags. -/
inductive Tg
  | p0 | p1 | pf | pm (F : Fm) | pi1 | pi2 | pt
  | bq | bp | bn
  | at (sd : Sd) (F : Fm) (pat : Pat)
  | en (sd : Sd) (F : Fm) (pat : Pat) (k : Bool)
  deriving DecidableEq

/-- An injective code of tags. -/
def Tg.code : Tg → (Fin 9 ⊕ Fm) ⊕ (Sd × Fm × Pat × Option Bool)
  | .p0 => .inl (.inl 0) | .p1 => .inl (.inl 1) | .pf => .inl (.inl 2) | .pm F => .inl (.inr F)
  | .pi1 => .inl (.inl 3) | .pi2 => .inl (.inl 4) | .pt => .inl (.inl 5)
  | .bq => .inl (.inl 6) | .bp => .inl (.inl 7) | .bn => .inl (.inl 8)
  | .at sd F pat => .inr (sd, F, pat, none) | .en sd F pat k => .inr (sd, F, pat, some k)

theorem Tg.code_inj : Function.Injective Tg.code := by
  intro a b h; cases a <;> cases b <;> simp_all [Tg.code]

instance : Finite Tg := Finite.of_injective _ Tg.code_inj

/-! ### Families -/

/-- Binary families. -/
def Fm.bin : Fm → Bool
  | .h | .v | .w => true
  | _ => false

/-- The number of indices of a family. -/
def Fm.nIdx : Fm → ℕ
  | .cell | .st | .tr | .el | .er => 0
  | .h | .v | .w | .s | .nz => 1
  | .nyy => 2

/-- A code of families, for the order of the marker points. -/
def Fm.idx : Fm → ℕ
  | .cell => 0 | .st => 1 | .tr => 2 | .el => 3 | .er => 4 | .h => 5 | .v => 6 | .w => 7
  | .s => 8 | .nz => 9 | .nyy => 10

theorem Fm.idx_inj : Function.Injective Fm.idx := by
  intro a b h; cases a <;> cases b <;> simp_all [Fm.idx]

variable {A : Type}

/-- The symbol of a family at given indices. -/
def symOf : Fm → A → A → Sym A
  | .cell, _, _ => .cell | .st, _, _ => .st | .tr, _, _ => .tr | .el, _, _ => .el
  | .er, _, _ => .er | .h, i, _ => .h i | .v, i, _ => .v i | .w, i, _ => .w i
  | .s, d, _ => .s d | .nz, z, _ => .nz z | .nyy, y, y' => .nyy y y'

/-- The argument list (pairs of bits) a pattern stands for. -/
def patL (F : Fm) (pat : Pat) : List (Bool × Bool) :=
  if F.bin then [(pat.1, pat.2.1), (pat.2.2.1, pat.2.2.2)] else [(pat.1, pat.2.1)]

/-- The coordinate of the tile of argument `k`, on the negative side. -/
def tpos (F : Fm) (k : Bool) : Fin 3 :=
  if F.bin then (if k then 2 else 1) else
    match F.nIdx with
    | 0 => 0
    | 1 => 1
    | _ => 2

/-- The flag of argument `k` of a pattern. -/
def flagOf (pat : Pat) (k : Bool) : Bool := if k then pat.2.2.1 else pat.1

/-- The argument list (tiles with flags) a pattern stands for, on the negative side. -/
def tileL (F : Fm) (c : Fin 3 → A) (pat : Pat) : List (A × Bool) :=
  if F.bin then [(c (tpos F false), flagOf pat false), (c (tpos F true), flagOf pat true)]
  else [(c (tpos F false), flagOf pat false)]

/-- The bits of argument `k` of a pattern, on the positive side. -/
def bitsOf (pat : Pat) (k : Bool) : Bool × Bool :=
  if k then (pat.2.2.1, pat.2.2.2) else (pat.1, pat.2.1)

/-! ### Formulas -/

/-- The ordered vocabulary of wide tilings. -/
abbrev LO := Language.wtile.sum Language.order

section Formulas

variable {α : Type}

/-- A unary symbol of the ordered vocabulary. -/
abbrev lo1 (r : Language.wtile.Relations 1) : LO.Relations 1 := Sum.inl r

/-- A binary symbol of the ordered vocabulary. -/
abbrev lo2 (r : Language.wtile.Relations 2) : LO.Relations 2 := Sum.inl r

/-- A unary symbol. -/
noncomputable def r1F (r : Language.wtile.Relations 1) (x : α) : LO.Formula α :=
  Relations.formula₁ (lo1 r) (Term.var x)

/-- A binary symbol. -/
noncomputable def r2F (r : Language.wtile.Relations 2) (x y : α) : LO.Formula α :=
  Relations.formula₂ (lo2 r) (Term.var x) (Term.var y)

/-- Equality. -/
noncomputable def eqF (x y : α) : LO.Formula α := Term.equal (Term.var x) (Term.var y)

/-- A Lean proposition. -/
noncomputable def pF (P : Prop) [Decidable P] : LO.Formula α := if P then ⊤ else ⊥

/-- The strict order of the instance. -/
noncomputable def wltF (x y : α) : LO.Formula α := r2F wtLe x y ⊓ ∼(r2F wtLe y x)

/-- Having a bottom-row description. -/
noncomputable def hfF (x : α) : LO.Formula α :=
  (r2F wtFirst (Sum.inl x) (Sum.inr (0 : Fin 1))).iExs (Fin 1)

/-- Reflexivity of the order of the instance. -/
noncomputable def reflF : LO.Formula α :=
  (show LO.Formula (α ⊕ Fin 1) from r2F wtLe (Sum.inr 0) (Sum.inr 0)).iAlls (Fin 1)

/-- Transitivity of the order of the instance. -/
noncomputable def transF : LO.Formula α :=
  (show LO.Formula (α ⊕ Fin 3) from
    (r2F wtLe (Sum.inr 0) (Sum.inr 1) ⊓ r2F wtLe (Sum.inr 1) (Sum.inr 2)) ⟹
      r2F wtLe (Sum.inr 0) (Sum.inr 2)).iAlls (Fin 3)

/-- Antisymmetry of the order of the instance. -/
noncomputable def antiF : LO.Formula α :=
  (show LO.Formula (α ⊕ Fin 2) from
    (r2F wtLe (Sum.inr 0) (Sum.inr 1) ⊓ r2F wtLe (Sum.inr 1) (Sum.inr 0)) ⟹
      eqF (Sum.inr 0) (Sum.inr 1)).iAlls (Fin 2)

/-- Totality of the order of the instance. -/
noncomputable def totF : LO.Formula α :=
  (show LO.Formula (α ⊕ Fin 2) from
    r2F wtLe (Sum.inr 0) (Sum.inr 1) ⊔ r2F wtLe (Sum.inr 1) (Sum.inr 0)).iAlls (Fin 2)

/-- The order of the instance is linear. -/
noncomputable def linF : LO.Formula α := reflF ⊓ (transF ⊓ (antiF ⊓ totF))

/-- One coordinate of an increment. -/
noncomputable def incrF (j i : α) (b b' : Bool) : LO.Formula α :=
  (wltF i j ⟹ pF (b = true ∧ ¬b' = true)) ⊓
    ((eqF j i ⟹ pF (¬b = true ∧ b' = true)) ⊓ (wltF j i ⟹ pF (b = true ↔ b' = true)))

/-- A formula or its negation. -/
noncomputable def iffF (b : Bool) (φ : LO.Formula α) : LO.Formula α := if b then φ else ∼φ

/-- The flag rule `f' ↔ f ∨ acc t'`. -/
noncomputable def flagF (f f' : Bool) (t' : α) : LO.Formula α :=
  iffF f' (pF (f = true) ⊔ r1F wtAcc t')

/-- The symbol of a family at given indices occurs. -/
noncomputable def validF : Fm → α → α → LO.Formula α
  | .cell, _, _ | .st, _, _ | .tr, _, _ | .el, _, _ | .er, _, _ => ⊤
  | .h, i, _ | .v, i, _ | .w, i, _ => r1F wtDig i
  | .s, d, _ => hfF d ⊓
      (show LO.Formula (α ⊕ Fin 1) from
        (hfF (Sum.inr 0) ⊓ r2F wtLe (Sum.inr 0) (Sum.inl d)) ⟹ r1F wtDig (Sum.inr 0)).iAlls (Fin 1)
  | .nz, z, _ => r1F wtDig z ⊓ ∼(hfF z)
  | .nyy, y, y' => hfF y ⊓ (r1F wtDig y' ⊓ wltF y y')

/-- The facts of `A_j`. -/
noncomputable def pAllowF : Fm → Pat → α → α → α → LO.Formula α
  | .cell, _, _, _, _ => ⊤
  | .st, (a, b, _, _), _, _, _ => pF (a = false ∧ b = false)
  | .tr, (a, b, _, _), _, _, _ => pF (a = true ∧ b = true)
  | .el, (a, _, _, _), _, _, _ => pF (a = false)
  | .er, (a, _, _, _), _, _, _ => pF (a = true)
  | .h, (a, b, c, d), j, i, _ => pF (b = d) ⊓ incrF j i a c
  | .v, (a, b, c, d), j, i, _ => pF (a = c) ⊓ incrF j i b d
  | .w, (a, b, c, d), j, i, _ => pF (a = true ∧ c = false) ⊓ incrF j i b d
  | .s, (a, b, _, _), j, d, _ => pF (b = false) ⊓ iffF a (r2F wtLe j d ⊓ hfF j)
  | .nz, (a, b, _, _), j, z, _ => pF (b = false) ⊓ (eqF j z ⟹ pF (a = true))
  | .nyy, (a, b, _, _), j, y, y' =>
      pF (b = false) ⊓ ((eqF j y' ⟹ pF (a = true)) ⊓ (eqF j y ⟹ pF (a = false)))

/-- The facts of `B`. -/
noncomputable def nAllowF : Fm → Pat → α → α → α → LO.Formula α
  | .cell, _, c0, _, _ => r1F wtTile c0
  | .st, (a, _, _, _), c0, _, _ => r1F wtTile c0 ⊓ (r1F wtStart c0 ⊓ iffF a (r1F wtAcc c0))
  | .tr, (a, _, _, _), c0, _, _ => r1F wtTile c0 ⊓ pF (a = true)
  | .el, _, c0, _, _ => r1F wtTile c0 ⊓ r1F wtEdgeL c0
  | .er, _, c0, _, _ => r1F wtTile c0 ⊓ r1F wtEdgeR c0
  | .h, (a, _, c, _), _, c1, c2 =>
      r1F wtTile c1 ⊓ (r1F wtTile c2 ⊓ (r2F wtHoriz c1 c2 ⊓ flagF a c c2))
  | .v, _, _, c1, c2 => r1F wtTile c1 ⊓ (r1F wtTile c2 ⊓ r2F wtVert c1 c2)
  | .w, (a, _, c, _), _, c1, c2 => r1F wtTile c1 ⊓ (r1F wtTile c2 ⊓ flagF a c c2)
  | .s, _, c0, c1, _ => r1F wtTile c1 ⊓ r2F wtFirst c0 c1
  | .nz, _, _, c1, _ => r1F wtTile c1 ⊓ r1F wtBase c1
  | .nyy, _, _, _, c2 => r1F wtTile c2 ⊓ r1F wtBase c2

end Formulas

/-! ### Reading the formulas -/

section Realize

variable {α : Type} {M : Type} [Language.wtile.Structure M] [LinearOrder M] {v : α → M}

@[simp] theorem realize_r1F (r : Language.wtile.Relations 1) (x : α) :
    (r1F r x).Realize v ↔ RelMap r ![v x] := by
  rw [r1F, Formula.realize_rel₁, Term.realize_var]; exact relMap_sumInl r _

@[simp] theorem realize_r2F (r : Language.wtile.Relations 2) (x y : α) :
    (r2F r x y).Realize v ↔ RelMap r ![v x, v y] := by
  rw [r2F, Formula.realize_rel₂, Term.realize_var, Term.realize_var]; exact relMap_sumInl r _

@[simp] theorem realize_eqF (x y : α) : (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF]

@[simp] theorem realize_pF (P : Prop) [Decidable P] : (pF P : LO.Formula α).Realize v ↔ P := by
  unfold pF; split <;> simp_all

@[simp] theorem realize_wltF (x y : α) : (wltF x y).Realize v ↔ WMLt WTLe (v x) (v y) := by
  simp [wltF, WMLt]; rfl

@[simp] theorem realize_hfF (x : α) : (hfF x).Realize v ↔ WTHasFirst (v x) := by
  simp only [hfF, Formula.realize_iExs, realize_r2F, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨i, h⟩ => ⟨i 0, h⟩, fun ⟨t, h⟩ => ⟨fun _ => t, h⟩⟩

@[simp] theorem realize_linF : (linF : LO.Formula α).Realize v ↔ IsLinOrd (WTLe (A := M)) := by
  simp only [linF, reflF, transF, antiF, totF, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_sup, realize_r2F, realize_eqF, Sum.elim_inr]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun a => h1 fun _ => a, fun a b c hab hbc => h2 ![a, b, c] ⟨hab, hbc⟩,
      fun a b hab hba => h3 ![a, b] ⟨hab, hba⟩, fun a b => h4 ![a, b]⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun i => h1 _, fun i h => h2 _ _ _ h.1 h.2, fun i h => h3 _ _ h.1 h.2,
      fun i => h4 _ _⟩

@[simp] theorem realize_incrF (j i : α) (b b' : Bool) :
    (incrF j i b b').Realize v ↔ IncrB (v j) (v i) b b' := by
  simp only [incrF, Formula.realize_inf, Formula.realize_imp, realize_wltF, realize_eqF,
    realize_pF, IncrB, IncrP]

@[simp] theorem realize_iffF (b : Bool) (φ : LO.Formula α) :
    (iffF b φ).Realize v ↔ (b = true ↔ φ.Realize v) := by
  unfold iffF; cases b <;> simp

@[simp] theorem realize_flagF (f f' : Bool) (t : α) :
    (flagF f f' t).Realize v ↔ (f' = true ↔ (f = true ∨ WTAcc (v t))) := by
  simp only [flagF, realize_iffF, Formula.realize_sup, realize_pF, realize_r1F]; rfl

theorem realize_validF (F : Fm) (i1 i2 : α) :
    (validF F i1 i2).Realize v ↔ Valid (symOf F (v i1) (v i2)) := by
  cases F <;> simp only [validF, symOf, Valid, Formula.realize_top, realize_r1F,
    Formula.realize_inf, Formula.realize_not, realize_hfF, realize_wltF] <;> try rfl
  simp only [Formula.realize_iAlls, Formula.realize_imp, Formula.realize_inf, realize_hfF,
    realize_r2F, realize_r1F, Sum.elim_inr, Sum.elim_inl]
  refine and_congr Iff.rfl ⟨fun h y hy hle => h (fun _ => y) ⟨hy, hle⟩, fun h i hi => h _ hi.1 hi.2⟩

theorem realize_pAllowF (F : Fm) (pat : Pat) (j i1 i2 : α) :
    (pAllowF F pat j i1 i2).Realize v ↔
      PAllowed (v j) (symOf F (v i1) (v i2)) (patL F pat) := by
  obtain ⟨a, b, c, d⟩ := pat
  cases F <;> simp only [pAllowF, PAllowed, symOf, patL, Fm.bin, Formula.realize_top,
    Formula.realize_inf, Formula.realize_imp, realize_pF, realize_incrF, realize_iffF,
    realize_r2F, realize_hfF, realize_eqF, if_true, if_false, Bool.false_eq_true]
  · simp
  · simp
  · simp
  · simp
  · simp
  · constructor
    · rintro ⟨rfl, h⟩; exact ⟨a, c, b, rfl, h⟩
    · rintro ⟨b0, b0', y, h, hi⟩
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
      exact ⟨rfl, hi⟩
  · constructor
    · rintro ⟨rfl, h⟩; exact ⟨a, b, d, rfl, h⟩
    · rintro ⟨x, b0, b0', h, hi⟩
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
      exact ⟨rfl, hi⟩
  · constructor
    · rintro ⟨⟨rfl, rfl⟩, h⟩; exact ⟨b, d, rfl, h⟩
    · rintro ⟨b0, b0', h, hi⟩
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
      exact ⟨⟨rfl, rfl⟩, hi⟩
  · constructor
    · rintro ⟨rfl, h⟩; exact ⟨a, rfl, h⟩
    · rintro ⟨b0, h, hi⟩
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, hi⟩
  · constructor
    · rintro ⟨rfl, h⟩; exact ⟨a, rfl, h⟩
    · rintro ⟨b0, h, hi⟩
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, hi⟩
  · constructor
    · rintro ⟨rfl, h⟩; exact ⟨a, rfl, h⟩
    · rintro ⟨b0, h, hi⟩
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, hi⟩

theorem realize_nAllowF (F : Fm) (pat : Pat) (c : Fin 3 → M) :
    (nAllowF F pat (0 : Fin 3) 1 2).Realize c ↔
      NAllowed (symOf F (c 0) (c 1)) (tileL F c pat) := by
  obtain ⟨a, b, c', d⟩ := pat
  cases F <;> simp only [nAllowF, NAllowed, symOf, tileL, tpos, flagOf, Fm.bin, Fm.nIdx,
    Formula.realize_top, Formula.realize_inf, realize_pF, realize_iffF, realize_flagF,
    realize_r1F, realize_r2F, if_true, if_false, Bool.false_eq_true, WTTile, WTStart, WTAcc,
    WTEdgeL, WTEdgeR, WTHoriz, WTVert, WTFirst, WTBase, List.cons.injEq, Prod.mk.injEq,
    and_true, exists_and_left, exists_eq_left', existsAndEq, true_and]
  all_goals first
    | exact Iff.rfl
    | (constructor <;> intro h <;> simp_all)

end Realize

/-! ### The interpretation -/

/-- Being a point tag. -/
def Tg.isPt : Tg → Bool
  | .p0 | .p1 | .pf | .pm _ | .pi1 | .pi2 | .pt => true
  | _ => false

/-- The order of the point tags. -/
def Tg.ord : Tg → ℕ
  | .p0 => 0 | .p1 => 1 | .pf => 2 | .pm F => 3 + F.idx | .pi1 => 14 | .pi2 => 15 | .pt => 16
  | _ => 0

/-- The point tags with one point per element. -/
def Tg.multi : Tg → Bool
  | .pi1 | .pi2 | .pt => true
  | _ => false

/-- The coordinate of the first index of an atom. -/
def i1pos : Sd → Fin 3 | .q => 0 | .p => 1 | .n => 0

/-- The coordinate of the second index of an atom. -/
def i2pos : Sd → Fin 3 | .q => 1 | .p => 2 | .n => 1

/-- The domain of the atoms of a side. -/
noncomputable def domAt : Sd → Fm → Pat → LO.Formula (Fin 3)
  | .q, F, _ => validF F 0 1
  | .p, F, pat => r1F wtDig 0 ⊓ (validF F 1 2 ⊓ pAllowF F pat 0 1 2)
  | .n, F, pat => linF ⊓ (validF F 0 1 ⊓ nAllowF F pat 0 1 2)

/-- All coordinates are the least element. -/
noncomputable def minAll : LO.Formula (Fin 3) := minF 0 ⊓ (minF 1 ⊓ minF 2)

/-- The last two coordinates are the least element. -/
noncomputable def min12 : LO.Formula (Fin 3) := minF 1 ⊓ minF 2

/-- The domain formulas. -/
noncomputable def domF : Tg → LO.Formula (Fin 3)
  | .p0 | .p1 | .pf | .pm _ | .bq | .bn => minAll
  | .pi1 | .pi2 | .pt => min12
  | .bp => r1F wtDig 0 ⊓ min12
  | .at sd F pat => domAt sd F pat
  | .en sd F pat k => domAt sd F pat ⊓ pF (k = true → F.bin = true)

/-- The order of the points. -/
noncomputable def ltRel (t t' : Tg) : LO.Formula (Fin 2 × Fin 3) :=
  if t.isPt = true ∧ t'.isPt = true then
    (if t.ord < t'.ord then ⊤ else if t = t' ∧ t.multi = true then ltF (0, 0) (1, 0) else ⊥)
  else ⊥

/-- Atoms in blocks. -/
noncomputable def inbRel : Tg → Tg → LO.Formula (Fin 2 × Fin 3)
  | .at .q _ _, .bq => ⊤
  | .at .p _ _, .bp => eqF (0, 0) (1, 0)
  | .at .n _ _, .bn => ⊤
  | _, _ => ⊥

/-- Entries of atoms. -/
noncomputable def argRel : Tg → Tg → LO.Formula (Fin 2 × Fin 3)
  | .en sd F pat _, .at sd' F' pat' =>
      if sd = sd' ∧ F = F' ∧ pat = pat' then
        eqF (0, 0) (1, 0) ⊓ (eqF (0, 1) (1, 1) ⊓ eqF (0, 2) (1, 2))
      else ⊥
  | _, _ => ⊥

/-- Positions of entries. -/
noncomputable def idxRel : Tg → Tg → LO.Formula (Fin 2 × Fin 3)
  | .en _ _ _ k, .p0 => pF (k = false)
  | .en _ _ _ k, .p1 => pF (k = true)
  | _, _ => ⊥

/-- Bits. -/
noncomputable def bitRel : Tg → Tg → LO.Formula (Fin 2 × Fin 3)
  | .at _ F _, .pm F' => pF (F = F')
  | .at sd F _, .pi1 => pF (1 ≤ F.nIdx) ⊓ eqF (1, 0) (0, i1pos sd)
  | .at sd F _, .pi2 => pF (F.nIdx = 2) ⊓ eqF (1, 0) (0, i2pos sd)
  | .en .p _ pat k, .p0 => pF ((bitsOf pat k).1 = true)
  | .en .p _ pat k, .p1 => pF ((bitsOf pat k).2 = true)
  | .en .n F _ k, .pt => eqF (1, 0) (0, tpos F k)
  | .en .n _ pat k, .pf => pF (flagOf pat k = true)
  | _, _ => ⊥

/-- The defining formulas. -/
noncomputable def relF : ∀ {n : ℕ}, Language.codGen.Relations n → (Fin n → Tg) →
    LO.Formula (Fin n × Fin 3)
  | _, .pt, τ => pF ((τ 0).isPt = true)
  | _, .lt, τ => ltRel (τ 0) (τ 1)
  | _, .qry, τ => pF (τ 0 = .bq)
  | _, .pex, τ => pF (τ 0 = .bp)
  | _, .nex, τ => pF (τ 0 = .bn)
  | _, .inb, τ => inbRel (τ 0) (τ 1)
  | _, .arg, τ => argRel (τ 0) (τ 1)
  | _, .tup, _ => ⊥
  | _, .idx, τ => idxRel (τ 0) (τ 1)
  | _, .bit, τ => bitRel (τ 0) (τ 1)

/-- **The hardness interpretation.** -/
noncomputable def interp : RelFOInterpretation LO Language.codGen Tg 3 where
  relFormula := relF
  domFormula := domF

end Proof
