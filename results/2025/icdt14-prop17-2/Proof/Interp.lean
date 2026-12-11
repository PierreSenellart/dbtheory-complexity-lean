import Spec

/-!
# The interpretation of the paper's reduction (Proposition 17, case 2)

From a CNF formula (a `Language.sat`-structure, with a linear order) we build the instance
of the paper's proof:

* points: one per clause `f_c` (tag `cl`), one per variable `x_a` (tag `vr`), and the two
  literal points `x_a^T`, `x_a^F` (tags `lt`, `lf`);
* the graph joins `x_a` to `x_a^T` and `x_a^F`, and `f_c` to `x_a^T` (resp. `x_a^F`)
  when `a` occurs positively (resp. negatively) in `c`; the distance is `0` on the
  diagonal, `1` on edges and `2` elsewhere (a metric for any graph), and `τ = 1`;
* an `A₁`-cell on each clause point (tag `c1`) and an `A₂`-cell on each variable point
  (tag `c2`).

Two additions make the construction first-order and total:

* a dummy gadget, two adjacent points `dA`, `dB` with an `A₁`-cell on `dA` (tag `e1`) and
  an `A₂`-cell on `dB` (tag `e2`): it makes the database inconsistent even when the
  formula has no clause, and it is always repairable;
* two bit positions (tags `p0`, `p1`) on which the distances `1 = 01₂`, `2 = 10₂` and the
  threshold are written in binary.

The gadget, the bit positions and the dummy cells live on the copy of the minimum of the
input order, which is why the reduction is an *ordered* one. Every other element of the
interpreted universe is an index element that is not a point.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

/-- The tags of the interpretation. -/
inductive Tg
  | cl | vr | lt | lf | dA | dB | c1 | c2 | e1 | e2 | p0 | p1
  deriving DecidableEq

instance : Fintype Tg :=
  ⟨{.cl, .vr, .lt, .lf, .dA, .dB, .c1, .c2, .e1, .e2, .p0, .p1}, fun t => by cases t <;> decide⟩

instance : Nonempty Tg := ⟨.cl⟩

/-- The ordered expansion of the SAT vocabulary. -/
abbrev SL : Language := Language.sat.sum Language.order

/-! ### The semantics of the interpretation, tag by tag -/

section Sem

variable {A : Type} [Language.sat.Structure A] [LinearOrder A]

/-- `c` is a clause. -/
def IsCl (c : A) : Prop := RelMap satIsClause ![c]
/-- `x` occurs positively in `c`. -/
def PIn (c x : A) : Prop := RelMap satPosIn ![c, x]
/-- `x` occurs negatively in `c`. -/
def NIn (c x : A) : Prop := RelMap satNegIn ![c, x]
/-- `a` is the minimum. -/
def IsMin (a : A) : Prop := ∀ b : A, a ≤ b

/-- Points. -/
def PtS : Tg → A → Prop
  | .cl, a => IsCl a
  | .vr, _ => True
  | .lt, _ => True
  | .lf, _ => True
  | .dA, a => IsMin a
  | .dB, a => IsMin a
  | _, _ => False

/-- Bit positions. -/
def PosS : Tg → A → Prop
  | .p0, a => IsMin a
  | .p1, a => IsMin a
  | _, _ => False

/-- `A₁`-cells. -/
def Cell1S : Tg → A → Prop
  | .c1, a => IsCl a
  | .e1, a => IsMin a
  | _, _ => False

/-- `A₂`-cells. -/
def Cell2S : Tg → A → Prop
  | .c2, _ => True
  | .e2, a => IsMin a
  | _, _ => False

/-- Index elements: everything else. -/
def IdxS (t : Tg) (a : A) : Prop := ¬ PosS t a ∧ ¬ Cell1S t a ∧ ¬ Cell2S t a

/-- The rank of a bit position. -/
def rk : Tg → ℕ
  | .p1 => 1
  | _ => 0

/-- The order of the bit positions. -/
def LeS (t t' : Tg) (a b : A) : Prop := PosS t a ∧ PosS t' b ∧ rk t ≤ rk t'

/-- The edges of the graph, in one direction. -/
def Adj1 : Tg → Tg → A → A → Prop
  | .vr, .lt, a, b => a = b
  | .vr, .lf, a, b => a = b
  | .cl, .lt, c, x => IsCl c ∧ PIn c x
  | .cl, .lf, c, x => IsCl c ∧ NIn c x
  | .dA, .dB, a, b => IsMin a ∧ IsMin b
  | _, _, _, _ => False

/-- The edges of the graph. -/
def AdjS (t t' : Tg) (a b : A) : Prop := Adj1 t t' a b ∨ Adj1 t' t b a

/-- Equality of tagged elements. -/
def EqS (t t' : Tg) (a b : A) : Prop := t = t' ∧ a = b

/-- The bit position of rank `0`. -/
def B0S (t : Tg) (a : A) : Prop := t = .p0 ∧ IsMin a
/-- The bit position of rank `1`. -/
def B1S (t : Tg) (a : A) : Prop := t = .p1 ∧ IsMin a

/-- The bits of the numerators of the distances. -/
def NumS (t t' tp : Tg) (a b p : A) : Prop :=
  PtS t a ∧ PtS t' b ∧ ((¬ EqS t t' a b ∧ AdjS t t' a b ∧ B0S tp p) ∨
    (¬ EqS t t' a b ∧ ¬ AdjS t t' a b ∧ B1S tp p))

/-- The bits of the denominators of the distances. -/
def DenS (t t' tp : Tg) (a b p : A) : Prop := PtS t a ∧ PtS t' b ∧ B0S tp p

/-- The values of the cells. -/
def ValS : Tg → Tg → A → A → Prop
  | .c1, .cl, a, b => IsCl a ∧ a = b
  | .c2, .vr, a, b => a = b
  | .e1, .dA, a, b => IsMin a ∧ IsMin b
  | .e2, .dB, a, b => IsMin a ∧ IsMin b
  | _, _, _, _ => False

end Sem

/-! ### The defining formulas -/

/-- The clause symbol over the ordered expansion. -/
abbrev oCl : SL.Relations 1 := Sum.inl satIsClause
/-- The positive-occurrence symbol over the ordered expansion. -/
abbrev oPos : SL.Relations 2 := Sum.inl satPosIn
/-- The negative-occurrence symbol over the ordered expansion. -/
abbrev oNeg : SL.Relations 2 := Sum.inl satNegIn

section Formulas

variable {α : Type}

/-- `x` is a clause. -/
noncomputable def clF (x : α) : SL.Formula α :=
  Relations.formula₁ oCl (Term.var x)
/-- `x` occurs positively in `c`. -/
noncomputable def pinF (c x : α) : SL.Formula α :=
  Relations.formula₂ oPos (Term.var c) (Term.var x)
/-- `x` occurs negatively in `c`. -/
noncomputable def ninF (c x : α) : SL.Formula α :=
  Relations.formula₂ oNeg (Term.var c) (Term.var x)
/-- `x` is the minimum. -/
noncomputable def mnF (x : α) : SL.Formula α := minF (L := Language.sat) x
/-- `x = y`. -/
noncomputable def eqF' (x y : α) : SL.Formula α := Term.equal (Term.var x) (Term.var y)

/-- Formula of `PtS`. -/
noncomputable def ptF : Tg → α → SL.Formula α
  | .cl, x => clF x
  | .vr, _ => ⊤
  | .lt, _ => ⊤
  | .lf, _ => ⊤
  | .dA, x => mnF x
  | .dB, x => mnF x
  | _, _ => ⊥

/-- Formula of `PosS`. -/
noncomputable def posF : Tg → α → SL.Formula α
  | .p0, x => mnF x
  | .p1, x => mnF x
  | _, _ => ⊥

/-- Formula of `Cell1S`. -/
noncomputable def cell1F : Tg → α → SL.Formula α
  | .c1, x => clF x
  | .e1, x => mnF x
  | _, _ => ⊥

/-- Formula of `Cell2S`. -/
noncomputable def cell2F : Tg → α → SL.Formula α
  | .c2, _ => ⊤
  | .e2, x => mnF x
  | _, _ => ⊥

/-- Formula of `IdxS`. -/
noncomputable def idxF (t : Tg) (x : α) : SL.Formula α :=
  ∼(posF t x) ⊓ (∼(cell1F t x) ⊓ ∼(cell2F t x))

/-- Formula of `LeS`. -/
noncomputable def leTF (t t' : Tg) (x y : α) : SL.Formula α :=
  posF t x ⊓ (posF t' y ⊓ (if rk t ≤ rk t' then ⊤ else ⊥))

/-- Formula of `Adj1`. -/
noncomputable def adj1F : Tg → Tg → α → α → SL.Formula α
  | .vr, .lt, x, y => eqF' x y
  | .vr, .lf, x, y => eqF' x y
  | .cl, .lt, c, x => clF c ⊓ pinF c x
  | .cl, .lf, c, x => clF c ⊓ ninF c x
  | .dA, .dB, x, y => mnF x ⊓ mnF y
  | _, _, _, _ => ⊥

/-- Formula of `AdjS`. -/
noncomputable def adjF (t t' : Tg) (x y : α) : SL.Formula α := adj1F t t' x y ⊔ adj1F t' t y x

/-- Formula of `EqS`. -/
noncomputable def eqTF (t t' : Tg) (x y : α) : SL.Formula α := if t = t' then eqF' x y else ⊥

/-- Formula of `B0S`. -/
noncomputable def b0F (t : Tg) (x : α) : SL.Formula α := if t = .p0 then mnF x else ⊥
/-- Formula of `B1S`. -/
noncomputable def b1F (t : Tg) (x : α) : SL.Formula α := if t = .p1 then mnF x else ⊥

/-- Formula of `NumS`. -/
noncomputable def numF (t t' tp : Tg) (x y p : α) : SL.Formula α :=
  ptF t x ⊓ (ptF t' y ⊓ ((∼(eqTF t t' x y) ⊓ (adjF t t' x y ⊓ b0F tp p)) ⊔
    (∼(eqTF t t' x y) ⊓ (∼(adjF t t' x y) ⊓ b1F tp p))))

/-- Formula of `DenS`. -/
noncomputable def denF (t t' tp : Tg) (x y p : α) : SL.Formula α :=
  ptF t x ⊓ (ptF t' y ⊓ b0F tp p)

/-- Formula of `ValS`. -/
noncomputable def valF : Tg → Tg → α → α → SL.Formula α
  | .c1, .cl, x, y => clF x ⊓ eqF' x y
  | .c2, .vr, x, y => eqF' x y
  | .e1, .dA, x, y => mnF x ⊓ mnF y
  | .e2, .dB, x, y => mnF x ⊓ mnF y
  | _, _, _, _ => ⊥

variable {A : Type} [Language.sat.Structure A] [LinearOrder A] (v : α → A)

@[simp] theorem realize_clF (x : α) : (clF x).Realize v ↔ IsCl (v x) := by
  unfold clF IsCl
  rw [Formula.realize_rel₁]
  exact Iff.rfl

@[simp] theorem realize_pinF (c x : α) : (pinF c x).Realize v ↔ PIn (v c) (v x) := by
  unfold pinF PIn
  rw [Formula.realize_rel₂]
  exact Iff.rfl

@[simp] theorem realize_ninF (c x : α) : (ninF c x).Realize v ↔ NIn (v c) (v x) := by
  unfold ninF NIn
  rw [Formula.realize_rel₂]
  exact Iff.rfl

@[simp] theorem realize_mnF (x : α) : (mnF x).Realize v ↔ IsMin (v x) := by
  simp [mnF, IsMin]

@[simp] theorem realize_eqF' (x y : α) : (eqF' x y).Realize v ↔ v x = v y := by
  simp [eqF']

@[simp] theorem realize_ptF (t : Tg) (x : α) : (ptF t x).Realize v ↔ PtS t (v x) := by
  cases t <;> simp [ptF, PtS]

@[simp] theorem realize_posF (t : Tg) (x : α) : (posF t x).Realize v ↔ PosS t (v x) := by
  cases t <;> simp [posF, PosS]

@[simp] theorem realize_cell1F (t : Tg) (x : α) : (cell1F t x).Realize v ↔ Cell1S t (v x) := by
  cases t <;> simp [cell1F, Cell1S]

@[simp] theorem realize_cell2F (t : Tg) (x : α) : (cell2F t x).Realize v ↔ Cell2S t (v x) := by
  cases t <;> simp [cell2F, Cell2S]

@[simp] theorem realize_idxF (t : Tg) (x : α) : (idxF t x).Realize v ↔ IdxS t (v x) := by
  simp [idxF, IdxS]

@[simp] theorem realize_leTF (t t' : Tg) (x y : α) :
    (leTF t t' x y).Realize v ↔ LeS t t' (v x) (v y) := by
  unfold leTF LeS
  split_ifs with h <;> simp [h]

@[simp] theorem realize_adj1F (t t' : Tg) (x y : α) :
    (adj1F t t' x y).Realize v ↔ Adj1 t t' (v x) (v y) := by
  cases t <;> cases t' <;> simp [adj1F, Adj1]

@[simp] theorem realize_adjF (t t' : Tg) (x y : α) :
    (adjF t t' x y).Realize v ↔ AdjS t t' (v x) (v y) := by
  simp [adjF, AdjS]

@[simp] theorem realize_eqTF (t t' : Tg) (x y : α) :
    (eqTF t t' x y).Realize v ↔ EqS t t' (v x) (v y) := by
  unfold eqTF EqS
  split_ifs with h <;> simp [h]

@[simp] theorem realize_b0F (t : Tg) (x : α) : (b0F t x).Realize v ↔ B0S t (v x) := by
  unfold b0F B0S
  split_ifs with h <;> simp [h]

@[simp] theorem realize_b1F (t : Tg) (x : α) : (b1F t x).Realize v ↔ B1S t (v x) := by
  unfold b1F B1S
  split_ifs with h <;> simp [h]

@[simp] theorem realize_numF (t t' tp : Tg) (x y p : α) :
    (numF t t' tp x y p).Realize v ↔ NumS t t' tp (v x) (v y) (v p) := by
  simp [numF, NumS]

@[simp] theorem realize_denF (t t' tp : Tg) (x y p : α) :
    (denF t t' tp x y p).Realize v ↔ DenS t t' tp (v x) (v y) (v p) := by
  simp [denF, DenS]

@[simp] theorem realize_valF (t t' : Tg) (x y : α) :
    (valF t t' x y).Realize v ↔ ValS t t' (v x) (v y) := by
  cases t <;> cases t' <;> simp [valF, ValS]

end Formulas

/-! ### The interpretation -/

/-- The first-order interpretation of the reduction. -/
noncomputable def interp : FOInterpretation SL Spec.L Tg 1 where
  relFormula {n} R :=
    match n, R with
    | _, .idx => fun t => idxF (t 0) ((0 : Fin 1), (0 : Fin 1))
    | _, .pos => fun t => posF (t 0) ((0 : Fin 1), (0 : Fin 1))
    | _, .le => fun t => leTF (t 0) (t 1) ((0 : Fin 2), (0 : Fin 1)) ((1 : Fin 2), (0 : Fin 1))
    | _, .point => fun t => ptF (t 0) ((0 : Fin 1), (0 : Fin 1))
    | _, .row => fun t => ptF (t 0) ((0 : Fin 1), (0 : Fin 1))
    | _, .entry => fun t =>
        ptF (t 0) ((0 : Fin 2), (0 : Fin 1)) ⊓ ptF (t 1) ((1 : Fin 2), (0 : Fin 1))
    | _, .neg => fun _ => ⊥
    | _, .num => fun t => numF (t 0) (t 1) (t 2) ((0 : Fin 3), (0 : Fin 1))
        ((1 : Fin 3), (0 : Fin 1)) ((2 : Fin 3), (0 : Fin 1))
    | _, .den => fun t => denF (t 0) (t 1) (t 2) ((0 : Fin 3), (0 : Fin 1))
        ((1 : Fin 3), (0 : Fin 1)) ((2 : Fin 3), (0 : Fin 1))
    | _, .tauNeg => fun _ => ⊥
    | _, .tauNum => fun t => b0F (t 0) ((0 : Fin 1), (0 : Fin 1))
    | _, .tauDen => fun t => b0F (t 0) ((0 : Fin 1), (0 : Fin 1))
    | _, .cell1 => fun t => cell1F (t 0) ((0 : Fin 1), (0 : Fin 1))
    | _, .cell2 => fun t => cell2F (t 0) ((0 : Fin 1), (0 : Fin 1))
    | _, .val => fun t => valF (t 0) (t 1) ((0 : Fin 2), (0 : Fin 1)) ((1 : Fin 2), (0 : Fin 1))

/-! ### Reading the interpreted structure -/

section Read

variable {A : Type}

open Spec

/-- The element of tag `t` over `a`. -/
def mk (t : Tg) (a : A) : interp.Map A := (t, fun _ => a)

@[simp] theorem mk_fst (t : Tg) (a : A) : (mk t a).1 = t := rfl
@[simp] theorem mk_snd (t : Tg) (a : A) : (mk t a).2 0 = a := rfl

theorem eta (x : interp.Map A) : x = mk x.1 (x.2 0) :=
  Prod.ext rfl (funext fun j => congrArg x.2 (Subsingleton.elim j 0))

@[simp] theorem mk_eq_mk (t t' : Tg) (a b : A) : mk t a = mk t' b ↔ t = t' ∧ a = b := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg (fun x : interp.Map A => x.2 0) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem ext_iff' (x y : interp.Map A) : x = y ↔ x.1 = y.1 ∧ x.2 0 = y.2 0 := by
  conv_lhs => rw [eta x, eta y]
  exact mk_eq_mk _ _ _ _

variable [Language.sat.Structure A] [LinearOrder A]

theorem idx_iff (x : interp.Map A) : BRIdx x ↔ IdxS x.1 (x.2 0) := by
  change RelMap (M := interp.Map A) brIdx ![x] ↔ _
  rw [FOInterpretation.relMap_map]
  simp [interp]

theorem pos_iff (x : interp.Map A) : BRPos x ↔ PosS x.1 (x.2 0) := by
  change RelMap (M := interp.Map A) brPos ![x] ↔ _
  rw [FOInterpretation.relMap_map]
  simp [interp]

theorem le_iff (x y : interp.Map A) : BRLe x y ↔ LeS x.1 y.1 (x.2 0) (y.2 0) := by
  change RelMap (M := interp.Map A) brLe ![x, y] ↔ _
  rw [FOInterpretation.relMap_map]
  simp [interp]

theorem point_iff (x : interp.Map A) : BRPoint x ↔ PtS x.1 (x.2 0) := by
  change RelMap (M := interp.Map A) brPoint ![x] ↔ _
  rw [FOInterpretation.relMap_map]
  simp [interp]

theorem row_iff (x : interp.Map A) : BRRow x ↔ PtS x.1 (x.2 0) := by
  change RelMap (M := interp.Map A) brRow ![x] ↔ _
  rw [FOInterpretation.relMap_map]
  simp [interp]

theorem entry_iff (x y : interp.Map A) :
    BREntry x y ↔ PtS x.1 (x.2 0) ∧ PtS y.1 (y.2 0) := by
  change RelMap (M := interp.Map A) brEntry ![x, y] ↔ _
  rw [FOInterpretation.relMap_map]
  simp [interp]

theorem neg_iff (x y : interp.Map A) : BRNeg x y ↔ False := by
  change RelMap (M := interp.Map A) brNeg ![x, y] ↔ _
  rw [FOInterpretation.relMap_map]
  simp [interp]

theorem num_iff (x y p : interp.Map A) :
    BRNum x y p ↔ NumS x.1 y.1 p.1 (x.2 0) (y.2 0) (p.2 0) := by
  change RelMap (M := interp.Map A) brNum ![x, y, p] ↔ _
  rw [FOInterpretation.relMap_map]
  simp [interp]

theorem den_iff (x y p : interp.Map A) :
    BRDen x y p ↔ DenS x.1 y.1 p.1 (x.2 0) (y.2 0) (p.2 0) := by
  change RelMap (M := interp.Map A) brDen ![x, y, p] ↔ _
  rw [FOInterpretation.relMap_map]
  simp [interp]

theorem tauNeg_iff : BRTauNeg (interp.Map A) ↔ False := by
  change RelMap (M := interp.Map A) brTauNeg ![] ↔ _
  rw [FOInterpretation.relMap_map]
  simp [interp]

theorem tauNum_iff (x : interp.Map A) : BRTauNum x ↔ B0S x.1 (x.2 0) := by
  change RelMap (M := interp.Map A) brTauNum ![x] ↔ _
  rw [FOInterpretation.relMap_map]
  simp [interp]

theorem tauDen_iff (x : interp.Map A) : BRTauDen x ↔ B0S x.1 (x.2 0) := by
  change RelMap (M := interp.Map A) brTauDen ![x] ↔ _
  rw [FOInterpretation.relMap_map]
  simp [interp]

theorem cell1_iff (x : interp.Map A) : BRCell1 x ↔ Cell1S x.1 (x.2 0) := by
  change RelMap (M := interp.Map A) brCell1 ![x] ↔ _
  rw [FOInterpretation.relMap_map]
  simp [interp]

theorem cell2_iff (x : interp.Map A) : BRCell2 x ↔ Cell2S x.1 (x.2 0) := by
  change RelMap (M := interp.Map A) brCell2 ![x] ↔ _
  rw [FOInterpretation.relMap_map]
  simp [interp]

theorem val_iff (x y : interp.Map A) : BRVal x y ↔ ValS x.1 y.1 (x.2 0) (y.2 0) := by
  change RelMap (M := interp.Map A) brVal ![x, y] ↔ _
  rw [FOInterpretation.relMap_map]
  simp [interp]

end Read

end Proof
