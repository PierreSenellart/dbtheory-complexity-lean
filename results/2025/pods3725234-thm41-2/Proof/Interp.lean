import Proof.Knn
import DescriptiveComplexity.Problems.CliqueFamily
import DescriptiveComplexity.Ordered
import DescriptiveComplexity.OrderWalk

/-!
# The reduction from Vertex Cover: the interpretation

For a graph `G = (V, E)` with a marked set `K` (Vertex Cover with threshold `|K|`) and
`m = (k + 1)/2`, the instance of `k`-Minimum Sufficient Reason is built on the graph `G'`,
which is `G` plus a disjoint *dummy* edge `{D₁, D₂}`:

* the components are the vertices of `G'` and one component `c_{e,h}` per edge `e` of `G'`
  and copy `h < m`;
* for each edge `e = {u, v}` of `G'` and copy `h`, the negative example `u + v + c_{e,h}`
  and its two positive *guards* `v + c_{e,h}` and `u + c_{e,h}` (vectors written as sums of
  the components that are `1`);
* `x = 0` and `ℓ = |K| + 1`.

Each element of the interpreted universe `Tg m × A²` is a pair of a tag and two elements
`(u, v)` of the input. Every element that does not stand for anything is marked `pad`.
An edge of `G` is a pair `u < v` with `adj(u, v)` or `adj(v, u)`; the dummy elements sit at
`(min, min)`.
-/

set_option linter.unusedSectionVars false

namespace ProofRed

open FirstOrder Language Structure DescriptiveComplexity

/-- The tags of the interpretation. -/
inductive Tg (m : ℕ) : Type
  /-- a vertex component, at `(a, a)` -/
  | vx
  /-- the first dummy vertex component -/
  | d1
  /-- the second dummy vertex component -/
  | d2
  /-- the input vector `x` -/
  | qry
  /-- the component of copy `h` of an edge -/
  | cc (h : Fin m)
  /-- the component of copy `h` of the dummy edge -/
  | dc (h : Fin m)
  /-- copy `h` of an edge, negative -/
  | neg (h : Fin m)
  /-- copy `h` of an edge `u < v` with `u` flipped (it keeps `v`), positive -/
  | posL (h : Fin m)
  /-- copy `h` of an edge `u < v` with `v` flipped (it keeps `u`), positive -/
  | posR (h : Fin m)
  /-- copy `h` of the dummy edge, negative -/
  | dneg (h : Fin m)
  /-- copy `h` of the dummy edge with `D₁` flipped, positive -/
  | dposL (h : Fin m)
  /-- copy `h` of the dummy edge with `D₂` flipped, positive -/
  | dposR (h : Fin m)
  deriving DecidableEq, Fintype

instance (m : ℕ) : Nonempty (Tg m) := ⟨.vx⟩

/-- The source vocabulary: marked graphs with a linear order. -/
abbrev Lo : Language := Language.markedGraph.sum Language.order

/-- The adjacency symbol over the ordered vocabulary. -/
abbrev adjSym : Lo.Relations 2 := Sum.inl mgAdj

/-- The mark symbol over the ordered vocabulary. -/
abbrev markSym : Lo.Relations 1 := Sum.inl mgMarked

section Formulas

variable {α : Type}

/-- `x = y`. -/
noncomputable def eqF (x y : α) : Lo.Formula α := Term.equal (Term.var x) (Term.var y)

/-- `adj(x, y)`. -/
noncomputable def adjF (x y : α) : Lo.Formula α :=
  Relations.formula₂ adjSym (Term.var x) (Term.var y)

/-- `marked(x)`. -/
noncomputable def markF (x : α) : Lo.Formula α :=
  Relations.formula₁ markSym (Term.var x)

/-- `x < y` and `{x, y}` is an edge. -/
noncomputable def edgeF (x y : α) : Lo.Formula α :=
  ltF (L := Language.markedGraph) x y ⊓ (adjF x y ⊔ adjF y x)

/-- Both `x` and `y` are the minimum. -/
noncomputable def mn2F (x y : α) : Lo.Formula α :=
  minF (L := Language.markedGraph) x ⊓ minF (L := Language.markedGraph) y

variable {m : ℕ}

/-- Being a component. -/
noncomputable def coordF : Tg m → α → α → Lo.Formula α
  | .vx, x, y => eqF x y
  | .cc _, x, y => edgeF x y
  | .d1, x, y => mn2F x y
  | .d2, x, y => mn2F x y
  | .dc _, x, y => mn2F x y
  | _, _, _ => ⊥

/-- Being a negative example. -/
noncomputable def negF : Tg m → α → α → Lo.Formula α
  | .neg _, x, y => edgeF x y
  | .dneg _, x, y => mn2F x y
  | _, _, _ => ⊥

/-- Being a positive example. -/
noncomputable def posF : Tg m → α → α → Lo.Formula α
  | .posL _, x, y => edgeF x y
  | .posR _, x, y => edgeF x y
  | .dposL _, x, y => mn2F x y
  | .dposR _, x, y => mn2F x y
  | _, _, _ => ⊥

/-- Being the input vector. -/
noncomputable def qryF : Tg m → α → α → Lo.Formula α
  | .qry, x, y => mn2F x y
  | _, _, _ => ⊥

/-- Being a budget element. -/
noncomputable def budF : Tg m → α → α → Lo.Formula α
  | .vx, x, y => eqF x y ⊓ markF x
  | .d1, x, y => mn2F x y
  | _, _, _ => ⊥

/-- Being a padding element. -/
noncomputable def padF (t : Tg m) (x y : α) : Lo.Formula α :=
  ∼(coordF t x y ⊔ negF t x y ⊔ posF t x y ⊔ qryF t x y)

/-- The incidence of an example (tag `t`, pair `(u, v)`) with a component (tag `t'`,
pair `(a, b)`), assuming both are valid. -/
noncomputable def hitF : Tg m → Tg m → α → α → α → α → Lo.Formula α
  | .neg _, .vx, u, v, a, _ => eqF a u ⊔ eqF a v
  | .neg h, .cc h', u, v, a, b => if h = h' then eqF a u ⊓ eqF b v else ⊥
  | .posL _, .vx, _, v, a, _ => eqF a v
  | .posL h, .cc h', u, v, a, b => if h = h' then eqF a u ⊓ eqF b v else ⊥
  | .posR _, .vx, u, _, a, _ => eqF a u
  | .posR h, .cc h', u, v, a, b => if h = h' then eqF a u ⊓ eqF b v else ⊥
  | .dneg _, .d1, _, _, _, _ => ⊤
  | .dneg _, .d2, _, _, _, _ => ⊤
  | .dneg h, .dc h', _, _, _, _ => if h = h' then ⊤ else ⊥
  | .dposL _, .d2, _, _, _, _ => ⊤
  | .dposL h, .dc h', _, _, _, _ => if h = h' then ⊤ else ⊥
  | .dposR _, .d1, _, _, _, _ => ⊤
  | .dposR h, .dc h', _, _, _, _ => if h = h' then ⊤ else ⊥
  | _, _, _, _, _, _ => ⊥

/-- The `bit` relation: an example, a component, and incidence. -/
noncomputable def bitF (t t' : Tg m) (u v a b : α) : Lo.Formula α :=
  (negF t u v ⊔ posF t u v) ⊓ coordF t' a b ⊓ hitF t t' u v a b

end Formulas

/-- The interpretation, for the fixed odd `k` given by `q`. -/
noncomputable def interp (q : Problem.Param) :
    FOInterpretation Lo (Spec.L q) (Tg (q.val / 2 + 1)) 2 where
  relFormula {n} R :=
    match n, R with
    | _, .coord => fun t => coordF (t 0) (0, 0) (0, 1)
    | _, .pos => fun t => posF (t 0) (0, 0) (0, 1)
    | _, .neg => fun t => negF (t 0) (0, 0) (0, 1)
    | _, .query => fun t => qryF (t 0) (0, 0) (0, 1)
    | _, .bit => fun t => bitF (t 0) (t 1) (0, 0) (0, 1) (1, 0) (1, 1)
    | _, .budget => fun t => budF (t 0) (0, 0) (0, 1)
    | _, .pad => fun t => padF (t 0) (0, 0) (0, 1)

/-! ### Semantics -/

section Sem

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A] {m : ℕ}

/-- `{u, v}` is an edge with `u < v`. -/
def EdgeOK (u v : A) : Prop := u < v ∧ (MGAdj u v ∨ MGAdj v u)

/-- `a` is the minimum. -/
def IsMn (a : A) : Prop := ∀ b, a ≤ b

/-- Both are the minimum. -/
def Mn2 (u v : A) : Prop := IsMn u ∧ IsMn v

/-- Semantics of `coordF`. -/
def coordS : Tg m → A → A → Prop
  | .vx, x, y => x = y
  | .cc _, x, y => EdgeOK x y
  | .d1, x, y => Mn2 x y
  | .d2, x, y => Mn2 x y
  | .dc _, x, y => Mn2 x y
  | _, _, _ => False

/-- Semantics of `negF`. -/
def negS : Tg m → A → A → Prop
  | .neg _, x, y => EdgeOK x y
  | .dneg _, x, y => Mn2 x y
  | _, _, _ => False

/-- Semantics of `posF`. -/
def posS : Tg m → A → A → Prop
  | .posL _, x, y => EdgeOK x y
  | .posR _, x, y => EdgeOK x y
  | .dposL _, x, y => Mn2 x y
  | .dposR _, x, y => Mn2 x y
  | _, _, _ => False

/-- Semantics of `qryF`. -/
def qryS : Tg m → A → A → Prop
  | .qry, x, y => Mn2 x y
  | _, _, _ => False

/-- Semantics of `budF`. -/
def budS : Tg m → A → A → Prop
  | .vx, x, y => x = y ∧ MGMarked x
  | .d1, x, y => Mn2 x y
  | _, _, _ => False

/-- Semantics of `hitF`. -/
def hitS : Tg m → Tg m → A → A → A → A → Prop
  | .neg _, .vx, u, v, a, _ => a = u ∨ a = v
  | .neg h, .cc h', u, v, a, b => h = h' ∧ a = u ∧ b = v
  | .posL _, .vx, _, v, a, _ => a = v
  | .posL h, .cc h', u, v, a, b => h = h' ∧ a = u ∧ b = v
  | .posR _, .vx, u, _, a, _ => a = u
  | .posR h, .cc h', u, v, a, b => h = h' ∧ a = u ∧ b = v
  | .dneg _, .d1, _, _, _, _ => True
  | .dneg _, .d2, _, _, _, _ => True
  | .dneg h, .dc h', _, _, _, _ => h = h'
  | .dposL _, .d2, _, _, _, _ => True
  | .dposL h, .dc h', _, _, _, _ => h = h'
  | .dposR _, .d1, _, _, _, _ => True
  | .dposR h, .dc h', _, _, _, _ => h = h'
  | _, _, _, _, _, _ => False

/-- Semantics of `bitF`. -/
def bitS (t t' : Tg m) (u v a b : A) : Prop :=
  (negS t u v ∨ posS t u v) ∧ coordS t' a b ∧ hitS t t' u v a b

variable {α : Type} {σ : α → A}

@[simp] theorem realize_eqF (x y : α) : (eqF x y).Realize σ ↔ σ x = σ y := by
  simp [eqF, Formula.realize_equal]

@[simp] theorem realize_adjF (x y : α) : (adjF x y).Realize σ ↔ MGAdj (σ x) (σ y) := by
  simp [adjF, Formula.realize_rel₂, MGAdj]

@[simp] theorem realize_markF (x : α) : (markF x).Realize σ ↔ MGMarked (σ x) := by
  simp [markF, Formula.realize_rel₁, MGMarked]

@[simp] theorem realize_edgeF (x y : α) : (edgeF x y).Realize σ ↔ EdgeOK (σ x) (σ y) := by
  simp [edgeF, EdgeOK]

@[simp] theorem realize_mn2F (x y : α) : (mn2F x y).Realize σ ↔ Mn2 (σ x) (σ y) := by
  simp [mn2F, Mn2, IsMn]

@[simp] theorem realize_coordF (t : Tg m) (x y : α) :
    (coordF t x y).Realize σ ↔ coordS t (σ x) (σ y) := by
  cases t <;> simp [coordF, coordS]

@[simp] theorem realize_negF (t : Tg m) (x y : α) :
    (negF t x y).Realize σ ↔ negS t (σ x) (σ y) := by
  cases t <;> simp [negF, negS]

@[simp] theorem realize_posF (t : Tg m) (x y : α) :
    (posF t x y).Realize σ ↔ posS t (σ x) (σ y) := by
  cases t <;> simp [posF, posS]

@[simp] theorem realize_qryF (t : Tg m) (x y : α) :
    (qryF t x y).Realize σ ↔ qryS t (σ x) (σ y) := by
  cases t <;> simp [qryF, qryS]

@[simp] theorem realize_budF (t : Tg m) (x y : α) :
    (budF t x y).Realize σ ↔ budS t (σ x) (σ y) := by
  cases t <;> simp [budF, budS]

@[simp] theorem realize_padF (t : Tg m) (x y : α) :
    (padF t x y).Realize σ ↔
      ¬(coordS t (σ x) (σ y) ∨ negS t (σ x) (σ y) ∨ posS t (σ x) (σ y) ∨
        qryS t (σ x) (σ y)) := by
  simp [padF, or_assoc]

@[simp] theorem realize_hitF (t t' : Tg m) (u v a b : α) :
    (hitF t t' u v a b).Realize σ ↔ hitS t t' (σ u) (σ v) (σ a) (σ b) := by
  cases t <;> cases t' <;> simp [hitF, hitS] <;> split_ifs <;> simp_all

@[simp] theorem realize_bitF (t t' : Tg m) (u v a b : α) :
    (bitF t t' u v a b).Realize σ ↔ bitS t t' (σ u) (σ v) (σ a) (σ b) := by
  simp [bitF, bitS, and_assoc]

end Sem

/-! ### The relations of the interpreted structure -/

section Char

variable (q : Problem.Param) {A : Type} [Language.markedGraph.Structure A] [LinearOrder A]

/-- The number of copies. -/
abbrev mq : ℕ := q.val / 2 + 1

/-- The interpreted universe. -/
abbrev M (A : Type) : Type := (interp q).Map A

/-- The element with tag `t` and pair `(u, v)`. -/
def pt (t : Tg (mq q)) (u v : A) : M q A := (t, ![u, v])

variable {q}

@[simp] theorem pt_fst (t : Tg (mq q)) (u v : A) : (pt q t u v).1 = t := rfl
@[simp] theorem pt_snd0 (t : Tg (mq q)) (u v : A) : (pt q t u v).2 0 = u := rfl
@[simp] theorem pt_snd1 (t : Tg (mq q)) (u v : A) : (pt q t u v).2 1 = v := rfl

theorem pt_eta (p : M q A) : p = pt q p.1 (p.2 0) (p.2 1) := by
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;> rfl

theorem pt_inj {t t' : Tg (mq q)} {u v u' v' : A} :
    pt q t u v = pt q t' u' v' ↔ t = t' ∧ u = u' ∧ v = v' := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg (fun p : M q A => p.2 0) h,
      congrArg (fun p : M q A => p.2 1) h⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem isCoord_iff (p : M q A) : Spec.IsCoord q p ↔ coordS p.1 (p.2 0) (p.2 1) := by
  unfold Spec.IsCoord
  rw [FOInterpretation.relMap_map]
  simp [interp]

theorem isPos_iff (p : M q A) : Spec.IsPos q p ↔ posS p.1 (p.2 0) (p.2 1) := by
  unfold Spec.IsPos
  rw [FOInterpretation.relMap_map]
  simp [interp]

theorem isNeg_iff (p : M q A) : Spec.IsNeg q p ↔ negS p.1 (p.2 0) (p.2 1) := by
  unfold Spec.IsNeg
  rw [FOInterpretation.relMap_map]
  simp [interp]

theorem isQuery_iff (p : M q A) : Spec.IsQuery q p ↔ qryS p.1 (p.2 0) (p.2 1) := by
  unfold Spec.IsQuery
  rw [FOInterpretation.relMap_map]
  simp [interp]

theorem isBudget_iff (p : M q A) : Spec.IsBudget q p ↔ budS p.1 (p.2 0) (p.2 1) := by
  unfold Spec.IsBudget
  rw [FOInterpretation.relMap_map]
  simp [interp]

theorem isPad_iff (p : M q A) : Spec.IsPad q p ↔
    ¬(coordS p.1 (p.2 0) (p.2 1) ∨ negS p.1 (p.2 0) (p.2 1) ∨ posS p.1 (p.2 0) (p.2 1) ∨
      qryS p.1 (p.2 0) (p.2 1)) := by
  unfold Spec.IsPad
  rw [FOInterpretation.relMap_map]
  simp [interp]

theorem isBit_iff (p c : M q A) :
    Spec.IsBit q p c ↔ bitS p.1 c.1 (p.2 0) (p.2 1) (c.2 0) (c.2 1) := by
  unfold Spec.IsBit
  rw [FOInterpretation.relMap_map]
  simp [interp]

theorem isEx_iff (p : M q A) :
    Spec.IsEx q p ↔ negS p.1 (p.2 0) (p.2 1) ∨ posS p.1 (p.2 0) (p.2 1) := by
  unfold Spec.IsEx
  rw [isPos_iff, isNeg_iff, or_comm]

end Char

end ProofRed
