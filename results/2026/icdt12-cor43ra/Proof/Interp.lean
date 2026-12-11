import Proof.Equiv
import Proof.Read
import DescriptiveComplexity.OrderedComposition

/-!
# The interpretation: an encoded input as a structure built from the instance

The output of the reduction is the structure, over `Spec.L`, encoding the input
`⟨S, Q, ∅, ()⟩` where `Q` is the template `T` with its holes filled by constant tables.
Its universe is `Tg × A^dim`, ordered lexicographically. Most elements are junk; the
others are:

* `(bit j, ⊥)`, `(sym j, ⊥)`: the bit positions and the schema symbols;
* `(yes, ⊥)`, `(no, ⊥)`: the two marker constants; `(cst, (a, …, a))`: the constant `κ a`;
* `(node p, ⊥)`: the node at path `p` of the template; `(ent p j, ⊥)` the entries of
  its projection list;
* for a hole at path `p` and a tuple `ā`: `(node p, ā)`, the union node of the chain,
  `(pr p j, ā)` and `(cn p j, ā)`, the product and constant nodes of the row of `ā`.

`⊥` is the tuple whose entries are all the least element of the instance.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace MAProof

open FirstOrder Language Structure Problem DescriptiveComplexity

/-! ### Paths of templates -/

namespace Tm

variable {H : Type}

/-- The argument `b` of a template node. -/
def childAt : Tm H → Bool → Option (Tm H)
  | selEq _ _ t, false => some t
  | selC _ t, false => some t
  | proj _ t, false => some t
  | prod t _, false => some t
  | prod _ t, true => some t
  | union t _, false => some t
  | union _ t, true => some t
  | diff t _, false => some t
  | diff _ t, true => some t
  | _, _ => none

/-- The node at a path (listed from the node up to the root). -/
def sub (t : Tm H) : List Bool → Option (Tm H)
  | [] => some t
  | b :: p => (sub t p).bind fun r => childAt r b

/-- The paths of the nodes of a template. -/
def paths : Tm H → Finset (List Bool)
  | rel _ => {[]}
  | cst => {[]}
  | hole _ => {[]}
  | selEq _ _ t => insert [] ((paths t).image (· ++ [false]))
  | selC _ t => insert [] ((paths t).image (· ++ [false]))
  | proj _ t => insert [] ((paths t).image (· ++ [false]))
  | prod t₁ t₂ => insert [] ((paths t₁).image (· ++ [false]) ∪ (paths t₂).image (· ++ [true]))
  | union t₁ t₂ => insert [] ((paths t₁).image (· ++ [false]) ∪ (paths t₂).image (· ++ [true]))
  | diff t₁ t₂ => insert [] ((paths t₁).image (· ++ [false]) ∪ (paths t₂).image (· ++ [true]))

theorem sub_append (t : Tm H) (p : List Bool) (b : Bool) :
    sub t (p ++ [b]) = (childAt t b).bind fun r => sub r p := by
  induction p with
  | nil => simp [sub]
  | cons c p ih => simp [sub, ih, Option.bind_assoc]

theorem mem_paths (t : Tm H) (p : List Bool) : p ∈ paths t ↔ (sub t p).isSome := by
  induction t generalizing p with
  | rel R =>
    rcases List.eq_nil_or_concat p with rfl | ⟨p', b, rfl⟩
    · simp [paths, sub]
    · simp [paths, sub_append, childAt]
  | cst =>
    rcases List.eq_nil_or_concat p with rfl | ⟨p', b, rfl⟩
    · simp [paths, sub]
    · simp [paths, sub_append, childAt]
  | hole h =>
    rcases List.eq_nil_or_concat p with rfl | ⟨p', b, rfl⟩
    · simp [paths, sub]
    · simp [paths, sub_append, childAt]
  | selEq a b t ih =>
    rcases List.eq_nil_or_concat p with rfl | ⟨p', c, rfl⟩
    · simp [paths, sub]
    · cases c <;> simp [paths, sub_append, childAt, ih]
  | selC a t ih =>
    rcases List.eq_nil_or_concat p with rfl | ⟨p', d, rfl⟩
    · simp [paths, sub]
    · cases d <;> simp [paths, sub_append, childAt, ih]
  | proj is t ih =>
    rcases List.eq_nil_or_concat p with rfl | ⟨p', d, rfl⟩
    · simp [paths, sub]
    · cases d <;> simp [paths, sub_append, childAt, ih]
  | prod t₁ t₂ ih₁ ih₂ =>
    rcases List.eq_nil_or_concat p with rfl | ⟨p', d, rfl⟩
    · simp [paths, sub]
    · cases d <;> simp [paths, sub_append, childAt, ih₁, ih₂]
  | union t₁ t₂ ih₁ ih₂ =>
    rcases List.eq_nil_or_concat p with rfl | ⟨p', d, rfl⟩
    · simp [paths, sub]
    · cases d <;> simp [paths, sub_append, childAt, ih₁, ih₂]
  | diff t₁ t₂ ih₁ ih₂ =>
    rcases List.eq_nil_or_concat p with rfl | ⟨p', d, rfl⟩
    · simp [paths, sub]
    · cases d <;> simp [paths, sub_append, childAt, ih₁, ih₂]

theorem mem_paths_of_sub {t s : Tm H} {p : List Bool} (h : sub t p = some s) : p ∈ paths t := by
  rw [mem_paths, h]; rfl

theorem sub_cons {t s r : Tm H} {p : List Bool} {b : Bool} (h : sub t p = some s)
    (hc : childAt s b = some r) : sub t (b :: p) = some r := by
  simp [sub, h, hc]

end Tm

/-! ### Raw tags -/

/-- The raw tags of the output universe. -/
inductive TgR where
  | bit (j : ℕ)
  | sym (j : ℕ)
  | yes
  | no
  | cst
  | node (p : List Bool)
  | ent (p : List Bool) (j : ℕ)
  | pr (p : List Bool) (j : ℕ)
  | cn (p : List Bool) (j : ℕ)
  | pad (j : ℕ)
  deriving DecidableEq

namespace TgR

/-- The sorting key of a raw tag. -/
def key : TgR → ℕ ×ₗ ℕ ×ₗ ℕ
  | bit j => toLex (0, toLex (j, 0))
  | sym j => toLex (1, toLex (j, 0))
  | yes => toLex (2, toLex (0, 0))
  | no => toLex (3, toLex (0, 0))
  | cst => toLex (4, toLex (0, 0))
  | node p => toLex (5, toLex (Encodable.encode p, 0))
  | ent p j => toLex (6, toLex (Encodable.encode p, j))
  | pr p j => toLex (7, toLex (Encodable.encode p, j))
  | cn p j => toLex (8, toLex (Encodable.encode p, j))
  | pad j => toLex (9, toLex (j, 0))

theorem key_injective : Function.Injective key := by
  intro s t h
  cases s <;> cases t <;> simp_all [key, Encodable.encode_inj]

end TgR

/-! ### The configuration of an interpretation -/

variable (L : FirstOrder.Language.{0, 0})

/-- The data an output structure is built from. -/
structure Cfg where
  /-- The template. -/
  T : Tm (HD L)
  /-- The schema. -/
  S : List ℕ
  /-- The dimension. -/
  dim : ℕ
  /-- The number of bit positions. -/
  nb : ℕ
  /-- A bound on the lengths of the projection lists. -/
  W : ℕ
  /-- The number of padding tags. -/
  K : ℕ

variable {L} (c : Cfg L)

/-- The valid raw tags. -/
def Cfg.tagSet : Finset TgR :=
  (Finset.range c.nb).image TgR.bit ∪ (Finset.range c.S.length).image TgR.sym ∪
    {TgR.yes, TgR.no, TgR.cst} ∪ (c.T.paths).image TgR.node ∪
    (c.T.paths ×ˢ Finset.range c.W).image (fun q => TgR.ent q.1 q.2) ∪
    (c.T.paths ×ˢ Finset.range (c.dim + 1)).image (fun q => TgR.pr q.1 q.2) ∪
    (c.T.paths ×ˢ Finset.range (c.dim + 1)).image (fun q => TgR.cn q.1 q.2) ∪
    (Finset.range c.K).image TgR.pad

/-- The tags of the output universe. -/
abbrev Cfg.Tg : Type := {t : TgR // t ∈ c.tagSet}

noncomputable instance Cfg.tgOrder : LinearOrder c.Tg :=
  LinearOrder.lift' (fun t => TgR.key t.1) (fun _ _ h => Subtype.ext (TgR.key_injective h))

theorem Cfg.tg_lt_iff (s t : c.Tg) : s < t ↔ TgR.key s.1 < TgR.key t.1 := Iff.rfl

@[simp] theorem Cfg.mem_bit (j : ℕ) : TgR.bit j ∈ c.tagSet ↔ j < c.nb := by
  simp [Cfg.tagSet]
@[simp] theorem Cfg.mem_sym (j : ℕ) : TgR.sym j ∈ c.tagSet ↔ j < c.S.length := by
  simp [Cfg.tagSet]
@[simp] theorem Cfg.mem_yes : TgR.yes ∈ c.tagSet := by simp [Cfg.tagSet]
@[simp] theorem Cfg.mem_no : TgR.no ∈ c.tagSet := by simp [Cfg.tagSet]
@[simp] theorem Cfg.mem_cst : TgR.cst ∈ c.tagSet := by simp [Cfg.tagSet]
@[simp] theorem Cfg.mem_node (p : List Bool) : TgR.node p ∈ c.tagSet ↔ p ∈ c.T.paths := by
  simp [Cfg.tagSet]
@[simp] theorem Cfg.mem_ent (p : List Bool) (j : ℕ) :
    TgR.ent p j ∈ c.tagSet ↔ p ∈ c.T.paths ∧ j < c.W := by
  simp [Cfg.tagSet]
@[simp] theorem Cfg.mem_pr (p : List Bool) (j : ℕ) :
    TgR.pr p j ∈ c.tagSet ↔ p ∈ c.T.paths ∧ j < c.dim + 1 := by
  simp [Cfg.tagSet]
@[simp] theorem Cfg.mem_cn (p : List Bool) (j : ℕ) :
    TgR.cn p j ∈ c.tagSet ↔ p ∈ c.T.paths ∧ j < c.dim + 1 := by
  simp [Cfg.tagSet]
@[simp] theorem Cfg.mem_pad (j : ℕ) : TgR.pad j ∈ c.tagSet ↔ j < c.K := by
  simp [Cfg.tagSet]

theorem Cfg.K_le_card : c.K ≤ c.tagSet.card := by
  have : (Finset.range c.K).image TgR.pad ⊆ c.tagSet := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    simpa using hj
  have h2 := Finset.card_le_card this
  rwa [Finset.card_image_of_injective _ (fun a b h => by cases h; rfl), Finset.card_range] at h2

/-! ### Formula builders -/

section Builders

variable {β : Type}

/-- `x ≤ y`. -/
def leF' (x y : β) : (L.sum Language.order).Formula β := oLeF x y

/-- `x = y`. -/
def eqF' (x y : β) : (L.sum Language.order).Formula β := oEqF x y

/-- `x < y`. -/
def ltF' (x y : β) : (L.sum Language.order).Formula β := oLeF x y ⊓ ∼(oEqF x y)

/-- `x` is the least element. -/
noncomputable def minF (x : β) : (L.sum Language.order).Formula β :=
  Formula.iAlls Unit (oLeF (Sum.inl x) (Sum.inr ()))

/-- Lexicographic comparison of two tuples of variables. -/
noncomputable def lexLtF {d : ℕ} (u w : Fin d → β) : (L.sum Language.order).Formula β :=
  Formula.iSup fun j : Fin d =>
    (Formula.iInf fun i : {i : Fin d // i < j} => eqF' (u i.1) (w i.1)) ⊓ ltF' (u j) (w j)

/-- A guarded formula: `φ` when `c` holds, `⊥` otherwise. -/
noncomputable def gd (c : Prop) (φ : (L.sum Language.order).Formula β) :
    (L.sum Language.order).Formula β := by
  classical exact if c then φ else ⊥

variable {A : Type} [L.Structure A] [LinearOrder A] {v : β → A}

@[simp] theorem realize_leF' {x y : β} : (leF' (L := L) x y).Realize v ↔ v x ≤ v y := by
  simp [leF', oLeF, Formula.realize_rel₂]

@[simp] theorem realize_eqF' {x y : β} : (eqF' (L := L) x y).Realize v ↔ v x = v y := by
  simp [eqF', oEqF]

@[simp] theorem realize_ltF' {x y : β} : (ltF' (L := L) x y).Realize v ↔ v x < v y := by
  simp [ltF', oLeF, oEqF, Formula.realize_rel₂, lt_iff_le_and_ne]

@[simp] theorem realize_minF {x : β} : (minF (L := L) x).Realize v ↔ ∀ z, v x ≤ z := by
  simp only [minF, Formula.realize_iAlls]
  rw [show (oLeF (L := L) (Sum.inl x) (Sum.inr ()) : (L.sum Language.order).Formula (β ⊕ Unit))
    = leF' (Sum.inl x) (Sum.inr ()) from rfl]
  simp only [realize_leF', Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h z => h fun _ => z, fun h i => h _⟩

theorem realize_lexLtF {d : ℕ} {u w : Fin d → β} :
    (lexLtF (L := L) u w).Realize v ↔ toLex (fun i => v (u i)) < toLex (fun i => v (w i)) := by
  simp only [lexLtF, Formula.realize_iSup, Formula.realize_inf, Formula.realize_iInf,
    realize_eqF', realize_ltF', Subtype.forall]
  rfl

@[simp] theorem realize_gd {c : Prop} {φ : (L.sum Language.order).Formula β} :
    (gd c φ).Realize v ↔ c ∧ φ.Realize v := by
  classical
  unfold gd
  by_cases h : c <;> simp [h]

end Builders

/-! ### Tag-level data -/

namespace Cfg

/-- The operator number of a raw tag, in the order of `Spec.readNode` (`8`: none). -/
def kindOf : TgR → ℕ
  | .node p =>
    match c.T.sub p with
    | some (.rel _) => 0
    | some .cst => 1
    | some (.selEq _ _ _) => 2
    | some (.selC _ _) => 3
    | some (.proj _ _) => 4
    | some (.prod _ _) => 5
    | some (.union _ _) => 6
    | some (.diff _ _) => 7
    | some (.hole _) => 6
    | none => 8
  | .pr _ _ => 5
  | .cn _ _ => 1
  | _ => 8

/-- The first number carried by a raw tag. -/
def numAOf : TgR → ℕ
  | .node p =>
    match c.T.sub p with
    | some (.selEq i _ _) => i
    | some (.selC i _) => i
    | _ => 0
  | .ent p j =>
    match c.T.sub p with
    | some (.proj is _) => is.getD j 0
    | _ => 0
  | .sym j => c.S.getD j 0
  | _ => 0

/-- The second number carried by a raw tag. -/
def numBOf : TgR → ℕ
  | .node p =>
    match c.T.sub p with
    | some (.selEq _ j _) => j
    | _ => 0
  | _ => 0

/-- The relation symbol carried by a raw tag. -/
def relOf : TgR → ℕ
  | .node p =>
    match c.T.sub p with
    | some (.rel R) => R
    | _ => 0
  | _ => 0

/-- The hole at a path, if any. -/
def holeAt (p : List Bool) : Option (HD L) :=
  match c.T.sub p with
  | some (.hole h) => some h
  | _ => none

/-- The first node of the row of a hole of arity `k` at `p`. -/
def n0 (p : List Bool) (k : ℕ) : TgR := if k = 0 then .cn p 0 else .pr p 0

/-- The next node of a row after the product node `j`. -/
def nxt (p : List Bool) (k j : ℕ) : TgR := if j + 1 < k then .pr p (j + 1) else .cn p k

/-! ### Coordinate formulas -/

/-- All coordinates of the argument `i` are the least element. -/
noncomputable def canonF {n : ℕ} (i : Fin n) : (L.sum Language.order).Formula (Fin n × Fin c.dim) :=
  Formula.iInf fun j : Fin c.dim => minF (i, j)

/-- The two arguments are the same tuple. -/
noncomputable def eqTF : (L.sum Language.order).Formula (Fin 2 × Fin c.dim) :=
  Formula.iInf fun j : Fin c.dim => eqF' (0, j) (1, j)

/-- All coordinates of the second argument are the coordinate `j` of the first. -/
noncomputable def diagF (j : Fin c.dim) : (L.sum Language.order).Formula (Fin 2 × Fin c.dim) :=
  Formula.iInf fun i : Fin c.dim => eqF' (1, i) (0, j)

/-- The condition of a hole, on the first argument. -/
noncomputable def psiF : HD L → (L.sum Language.order).Formula (Fin 2 × Fin c.dim)
  | ⟨k, Sum.inl R⟩ => by
    classical
    exact if hk : k ≤ c.dim then
      Relations.formula (Sum.inl R : (L.sum Language.order).Relations k)
        (fun j => Term.var (0, Fin.castLE hk j))
    else ⊥
  | ⟨_, Sum.inr _⟩ => ⊤

/-- The first argument is the last tuple. -/
noncomputable def maxF : (L.sum Language.order).Formula (Fin 2 × Fin c.dim) :=
  Formula.iAlls (Fin c.dim) (∼(lexLtF (fun i => Sum.inl (0, i)) (fun i => Sum.inr i)))

/-- The second argument is the tuple following the first one. -/
noncomputable def succF : (L.sum Language.order).Formula (Fin 2 × Fin c.dim) :=
  lexLtF (fun i => (0, i)) (fun i => (1, i)) ⊓
    Formula.iAlls (Fin c.dim) (∼(lexLtF (fun i => Sum.inl (0, i)) (fun i => Sum.inr i) ⊓
      lexLtF (fun i => Sum.inr i) (fun i => Sum.inl (1, i))))

/-! ### The relation formulas -/

/-- The `val` links. -/
noncomputable def valF (t u : TgR) : (L.sum Language.order).Formula (Fin 2 × Fin c.dim) :=
  match t with
  | .node _ => gd ((c.kindOf t = 1 ∨ c.kindOf t = 3) ∧ u = .yes) (c.canonF 1)
  | .cn p 0 =>
    match c.holeAt p with
    | some h => gd (u = .yes) (c.canonF 1 ⊓ c.psiF h) ⊔ gd (u = .no) (c.canonF 1 ⊓ ∼(c.psiF h))
    | none => ⊥
  | .cn _ (j + 1) => by
    classical
    exact if hj : j < c.dim then gd (u = .cst) (c.diagF ⟨j, hj⟩) else ⊥
  | _ => ⊥

/-- The first argument links. -/
noncomputable def ch1F (t u : TgR) : (L.sum Language.order).Formula (Fin 2 × Fin c.dim) :=
  match t with
  | .node p =>
    match c.T.sub p with
    | some (.hole h) => gd (u = n0 p h.1) c.eqTF
    | some s => gd ((Tm.childAt s false).isSome ∧ u = .node (false :: p)) (c.canonF 1)
    | none => ⊥
  | .pr p j => gd (u = .cn p j) c.eqTF
  | _ => ⊥

/-- The second argument links. -/
noncomputable def ch2F (t u : TgR) : (L.sum Language.order).Formula (Fin 2 × Fin c.dim) :=
  match t with
  | .node p =>
    match c.T.sub p with
    | some (.hole h) => gd (u = n0 p h.1) (c.eqTF ⊓ c.maxF) ⊔ gd (u = .node p) c.succF
    | some s => gd ((Tm.childAt s true).isSome ∧ u = .node (true :: p)) (c.canonF 1)
    | none => ⊥
  | .pr p j =>
    match c.holeAt p with
    | some h => gd (u = nxt p h.1 j) c.eqTF
    | none => ⊥
  | _ => ⊥

/-- The entries of projection lists (the entry first, its owner second). -/
noncomputable def entF (t u : TgR) : (L.sum Language.order).Formula (Fin 2 × Fin c.dim) :=
  match u with
  | .node p =>
    match c.T.sub p with
    | some (.proj is _) => gd (∃ j, t = .ent p j ∧ j < is.length) (c.canonF 0)
    | _ => ⊥
  | _ => ⊥

/-- Exchanging the two arguments. -/
def swapArgs (q : Fin 2 × Fin c.dim) : Fin 2 × Fin c.dim := (Fin.rev q.1, q.2)

/-- The defining formulas of the interpretation. -/
noncomputable def relF : ∀ {n : ℕ}, Language.maRARel n → (Fin n → c.Tg) →
    (L.sum Language.order).Formula (Fin n × Fin c.dim)
  | _, .lt, ts => lexLeF L c.dim (ts 0) (ts 1) ⊓
      ∼((lexLeF L c.dim (ts 1) (ts 0)).relabel c.swapArgs)
  | _, .bit, ts => gd (∃ j, (ts 0).1 = .bit j) (c.canonF 0)
  | _, .sym, ts => gd (∃ j, (ts 0).1 = .sym j) (c.canonF 0)
  | _, .fact, _ => ⊥
  | _, .ans, _ => ⊥
  | _, .root, ts => gd ((ts 0).1 = .node []) (c.canonF 0)
  | _, .kRel, ts => gd (c.kindOf (ts 0).1 = 0) ⊤
  | _, .kConst, ts => gd (c.kindOf (ts 0).1 = 1) ⊤
  | _, .kSelEq, ts => gd (c.kindOf (ts 0).1 = 2) ⊤
  | _, .kSelConst, ts => gd (c.kindOf (ts 0).1 = 3) ⊤
  | _, .kProj, ts => gd (c.kindOf (ts 0).1 = 4) ⊤
  | _, .kProd, ts => gd (c.kindOf (ts 0).1 = 5) ⊤
  | _, .kUnion, ts => gd (c.kindOf (ts 0).1 = 6) ⊤
  | _, .kDiff, ts => gd (c.kindOf (ts 0).1 = 7) ⊤
  | _, .numA, ts => gd (∃ l, (ts 1).1 = .bit l ∧ (c.numAOf (ts 0).1).testBit l) (c.canonF 1)
  | _, .numB, ts => gd (∃ l, (ts 1).1 = .bit l ∧ (c.numBOf (ts 0).1).testBit l) (c.canonF 1)
  | _, .symBelow, ts => gd (∃ l, (ts 1).1 = .sym l ∧ l < c.relOf (ts 0).1) (c.canonF 1)
  | _, .val, ts => c.valF (ts 0).1 (ts 1).1
  | _, .child₁, ts => c.ch1F (ts 0).1 (ts 1).1
  | _, .child₂, ts => c.ch2F (ts 0).1 (ts 1).1
  | _, .entry, ts => c.entF (ts 0).1 (ts 1).1

/-- **The interpretation.** -/
noncomputable def interp : FOInterpretation (L.sum Language.order) Spec.L c.Tg c.dim where
  relFormula := fun R ts => c.relF R ts

end Cfg

end MAProof
