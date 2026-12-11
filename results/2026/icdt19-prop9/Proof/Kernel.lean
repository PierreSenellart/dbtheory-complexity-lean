import Proof.Cert
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.SecondOrder
import DescriptiveComplexity.Decoding

/-!
# The first-order kernel of the `Σ₁` definition of MinNodeMaxFlow
-/

namespace MFProof

open Spec DescriptiveComplexity FirstOrder Language Structure

set_option linter.unusedSectionVars false

/-- The relation variables of the certificate. -/
inductive MIdx : Type
  | fl
  | ps (b : Bool)
  | cy (b : Bool)
  | cut
  | inj
  deriving DecidableEq

instance : Fintype MIdx where
  elems := {.fl, .ps true, .ps false, .cy true, .cy false, .cut, .inj}
  complete := by
    intro t
    cases t with
    | ps b => cases b <;> decide
    | cy b => cases b <;> decide
    | _ => decide

/-- The existential block: flow bits (edge, wide position), running sums and carries
(vertex, edge, wide position), the cut, and the injection. -/
def mfBlock : SOBlock where
  ι := MIdx
  arity := fun i => match i with
    | .fl => 3
    | .ps _ => 4
    | .cy _ => 4
    | .cut => 1
    | .inj => 2

/-- The kernel vocabulary. -/
abbrev KL : Language := Spec.L.sum mfBlock.lang

abbrev kNode : KL.Relations 1 := Sum.inl mfNode
abbrev kEdge : KL.Relations 1 := Sum.inl mfEdge
abbrev kPos : KL.Relations 1 := Sum.inl mfPos
abbrev kTail : KL.Relations 2 := Sum.inl mfTail
abbrev kHead : KL.Relations 2 := Sum.inl mfHead
abbrev kSrc : KL.Relations 1 := Sum.inl mfSrc
abbrev kSnk : KL.Relations 1 := Sum.inl mfSnk
abbrev kInf : KL.Relations 1 := Sum.inl mfInf
abbrev kBit : KL.Relations 2 := Sum.inl mfBit
abbrev kLe : KL.Relations 2 := Sum.inl mfLe
abbrev kKappa : KL.Relations 1 := Sum.inl mfKappa
abbrev kFl : KL.Relations 3 := Sum.inr ⟨MIdx.fl, rfl⟩
abbrev kPS (b : Bool) : KL.Relations 4 := Sum.inr ⟨MIdx.ps b, rfl⟩
abbrev kCY (b : Bool) : KL.Relations 4 := Sum.inr ⟨MIdx.cy b, rfl⟩
abbrev kCut : KL.Relations 1 := Sum.inr ⟨MIdx.cut, rfl⟩
abbrev kInj : KL.Relations 2 := Sum.inr ⟨MIdx.inj, rfl⟩

/-! ### Reading a kernel structure -/

section Preds

variable {M : Type} [KL.Structure M]

def KNode (x : M) : Prop := RelMap kNode ![x]
def KEdge (x : M) : Prop := RelMap kEdge ![x]
def KPos (x : M) : Prop := RelMap kPos ![x]
def KTail (x y : M) : Prop := RelMap kTail ![x, y]
def KHead (x y : M) : Prop := RelMap kHead ![x, y]
def KSrc (x : M) : Prop := RelMap kSrc ![x]
def KSnk (x : M) : Prop := RelMap kSnk ![x]
def KInf (x : M) : Prop := RelMap kInf ![x]
def KBit (x y : M) : Prop := RelMap kBit ![x, y]
def KLe (x y : M) : Prop := RelMap kLe ![x, y]
def KKappa (x : M) : Prop := RelMap kKappa ![x]
def KFl (e x p : M) : Prop := RelMap kFl ![e, x, p]
def KPS (b : Bool) (v e x p : M) : Prop := RelMap (kPS b) ![v, e, x, p]
def KCY (b : Bool) (v e x p : M) : Prop := RelMap (kCY b) ![v, e, x, p]
def KCut (x : M) : Prop := RelMap kCut ![x]
def KInj (x y : M) : Prop := RelMap kInj ![x, y]

/-- The side of a vertex an edge is on (entering for `true`, leaving for `false`). -/
def KSide (b : Bool) (e v : M) : Prop :=
  match b with
  | true => KHead e v
  | false => KTail e v

end Preds

/-! ### Formula builders -/

section Builders

variable {α : Type}

def nodeF (x : α) : KL.Formula α := Relations.formula₁ kNode (Term.var x)
def edgeF (x : α) : KL.Formula α := Relations.formula₁ kEdge (Term.var x)
def posF (x : α) : KL.Formula α := Relations.formula₁ kPos (Term.var x)
def tailF (x y : α) : KL.Formula α := Relations.formula₂ kTail (Term.var x) (Term.var y)
def headF (x y : α) : KL.Formula α := Relations.formula₂ kHead (Term.var x) (Term.var y)
def srcF (x : α) : KL.Formula α := Relations.formula₁ kSrc (Term.var x)
def snkF (x : α) : KL.Formula α := Relations.formula₁ kSnk (Term.var x)
def infF (x : α) : KL.Formula α := Relations.formula₁ kInf (Term.var x)
def bitF (x y : α) : KL.Formula α := Relations.formula₂ kBit (Term.var x) (Term.var y)
def leF (x y : α) : KL.Formula α := Relations.formula₂ kLe (Term.var x) (Term.var y)
def kappaF (x : α) : KL.Formula α := Relations.formula₁ kKappa (Term.var x)
def eqF (x y : α) : KL.Formula α := Term.equal (Term.var x) (Term.var y)
def flF (e x p : α) : KL.Formula α := kFl.formula ![Term.var e, Term.var x, Term.var p]
def psF (b : Bool) (v e x p : α) : KL.Formula α :=
  (kPS b).formula ![Term.var v, Term.var e, Term.var x, Term.var p]
def cyF (b : Bool) (v e x p : α) : KL.Formula α :=
  (kCY b).formula ![Term.var v, Term.var e, Term.var x, Term.var p]
def cutF (x : α) : KL.Formula α := Relations.formula₁ kCut (Term.var x)
def injF (x y : α) : KL.Formula α := Relations.formula₂ kInj (Term.var x) (Term.var y)

def sideF (b : Bool) (e v : α) : KL.Formula α :=
  match b with
  | true => headF e v
  | false => tailF e v

noncomputable def botF (x : α) : KL.Formula α := fo%[x] ∀ y, leF⟨x, y⟩
noncomputable def topF (x : α) : KL.Formula α := fo%[x] ∀ y, leF⟨y, x⟩

noncomputable def minEdgeF (i : α) : KL.Formula α :=
  fo%[i] edgeF⟨i⟩ ∧ ∀ y, edgeF⟨y⟩ → leF⟨i, y⟩
noncomputable def maxEdgeF (i : α) : KL.Formula α :=
  fo%[i] edgeF⟨i⟩ ∧ ∀ y, edgeF⟨y⟩ → leF⟨y, i⟩
noncomputable def succEdgeF (i j : α) : KL.Formula α :=
  fo%[i, j] edgeF⟨i⟩ ∧ edgeF⟨j⟩ ∧ leF⟨i, j⟩ ∧ ¬ eqF⟨i, j⟩ ∧
    ∀ y, edgeF⟨y⟩ → leF⟨i, y⟩ → leF⟨y, j⟩ → eqF⟨y, i⟩ ∨ eqF⟨y, j⟩
noncomputable def minPosF (p : α) : KL.Formula α :=
  fo%[p] posF⟨p⟩ ∧ ∀ y, posF⟨y⟩ → leF⟨p, y⟩
noncomputable def maxPosF (p : α) : KL.Formula α :=
  fo%[p] posF⟨p⟩ ∧ ∀ y, posF⟨y⟩ → leF⟨y, p⟩
noncomputable def succPosF (p q : α) : KL.Formula α :=
  fo%[p, q] posF⟨p⟩ ∧ posF⟨q⟩ ∧ leF⟨p, q⟩ ∧ ¬ eqF⟨p, q⟩ ∧
    ∀ y, posF⟨y⟩ → leF⟨p, y⟩ → leF⟨y, q⟩ → eqF⟨y, p⟩ ∨ eqF⟨y, q⟩
noncomputable def succAllF (x y : α) : KL.Formula α :=
  fo%[x, y] leF⟨x, y⟩ ∧ ¬ eqF⟨x, y⟩ ∧
    ∀ r, leF⟨x, r⟩ → leF⟨r, y⟩ → eqF⟨r, x⟩ ∨ eqF⟨r, y⟩

noncomputable def wMinF (x p : α) : KL.Formula α := botF x ⊓ minPosF p
noncomputable def wMaxF (x p : α) : KL.Formula α := topF x ⊓ maxPosF p
noncomputable def wSuccF (x p y q : α) : KL.Formula α :=
  (eqF x y ⊓ succPosF p q) ⊔ (succAllF x y ⊓ (maxPosF p ⊓ minPosF q))
/-- The wide order. -/
noncomputable def wLeF (x p y q : α) : KL.Formula α :=
  (leF x y ⊓ ∼(eqF x y)) ⊔ (eqF x y ⊓ leF p q)

/-- The bit an edge adds to the chain of `v` at a wide position. -/
def addF (b : Bool) (v i x p : α) : KL.Formula α := sideF b i v ⊓ flF i x p
/-- The capacity bits on the wide positions. -/
noncomputable def capWF (e x p : α) : KL.Formula α := botF x ⊓ bitF e p
def xor3F (x y z : KL.Formula α) : KL.Formula α := x.iff (y.iff z)
def maj3F (x y z : KL.Formula α) : KL.Formula α := (x ⊓ y) ⊔ ((x ⊓ z) ⊔ (y ⊓ z))

noncomputable def actF (v : α) : KL.Formula α :=
  fo%[v] (∃ e x p, headF⟨e, v⟩ ∧ posF⟨p⟩ ∧ flF⟨e, x, p⟩) ∧
    (∃ e x p, tailF⟨e, v⟩ ∧ posF⟨p⟩ ∧ flF⟨e, x, p⟩)

end Builders

/-! ### Realization of the builders -/

section RealizeBuilders

variable {M : Type} [KL.Structure M] {α : Type} {v : α → M}

@[simp] theorem realize_nodeF {x : α} : (nodeF x).Realize v ↔ KNode (v x) := by
  simp [nodeF, KNode]
@[simp] theorem realize_edgeF {x : α} : (edgeF x).Realize v ↔ KEdge (v x) := by
  simp [edgeF, KEdge]
@[simp] theorem realize_posF {x : α} : (posF x).Realize v ↔ KPos (v x) := by
  simp [posF, KPos]
@[simp] theorem realize_tailF {x y : α} : (tailF x y).Realize v ↔ KTail (v x) (v y) := by
  simp [tailF, KTail]
@[simp] theorem realize_headF {x y : α} : (headF x y).Realize v ↔ KHead (v x) (v y) := by
  simp [headF, KHead]
@[simp] theorem realize_srcF {x : α} : (srcF x).Realize v ↔ KSrc (v x) := by
  simp [srcF, KSrc]
@[simp] theorem realize_snkF {x : α} : (snkF x).Realize v ↔ KSnk (v x) := by
  simp [snkF, KSnk]
@[simp] theorem realize_infF {x : α} : (infF x).Realize v ↔ KInf (v x) := by
  simp [infF, KInf]
@[simp] theorem realize_bitF {x y : α} : (bitF x y).Realize v ↔ KBit (v x) (v y) := by
  simp [bitF, KBit]
@[simp] theorem realize_leF {x y : α} : (leF x y).Realize v ↔ KLe (v x) (v y) := by
  simp [leF, KLe]
@[simp] theorem realize_kappaF {x : α} : (kappaF x).Realize v ↔ KKappa (v x) := by
  simp [kappaF, KKappa]
@[simp] theorem realize_eqF {x y : α} : (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF]
@[simp] theorem realize_flF {e x p : α} : (flF e x p).Realize v ↔ KFl (v e) (v x) (v p) := by
  rw [flF, realize_rel₃]; rfl
@[simp] theorem realize_psF {b : Bool} {w e x p : α} :
    (psF b w e x p).Realize v ↔ KPS b (v w) (v e) (v x) (v p) := by
  rw [psF, realize_rel₄]; rfl
@[simp] theorem realize_cyF {b : Bool} {w e x p : α} :
    (cyF b w e x p).Realize v ↔ KCY b (v w) (v e) (v x) (v p) := by
  rw [cyF, realize_rel₄]; rfl
@[simp] theorem realize_cutF {x : α} : (cutF x).Realize v ↔ KCut (v x) := by
  simp [cutF, KCut]
@[simp] theorem realize_injF {x y : α} : (injF x y).Realize v ↔ KInj (v x) (v y) := by
  simp [injF, KInj]
@[simp] theorem realize_sideF {b : Bool} {e w : α} :
    (sideF b e w).Realize v ↔ KSide b (v e) (v w) := by
  cases b <;> simp [sideF, KSide]

@[simp] theorem realize_botF {x : α} : (botF x).Realize v ↔ ∀ y, KLe (v x) y := by
  simp only [botF, Formula.realize_iAlls, realize_leF, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h y => h fun _ => y, fun h ys => h (ys 0)⟩
@[simp] theorem realize_topF {x : α} : (topF x).Realize v ↔ ∀ y, KLe y (v x) := by
  simp only [topF, Formula.realize_iAlls, realize_leF, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h y => h fun _ => y, fun h ys => h (ys 0)⟩

@[simp] theorem realize_minEdgeF {i : α} :
    (minEdgeF i).Realize v ↔ MinPos KLe KEdge (v i) := by
  simp only [minEdgeF, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    realize_edgeF, realize_leF, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h => ⟨h.1, fun y hy => h.2 (fun _ => y) hy⟩, fun h => ⟨h.1, fun ys hy => h.2 _ hy⟩⟩
@[simp] theorem realize_maxEdgeF {i : α} :
    (maxEdgeF i).Realize v ↔ MaxPos KLe KEdge (v i) := by
  simp only [maxEdgeF, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    realize_edgeF, realize_leF, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h => ⟨h.1, fun y hy => h.2 (fun _ => y) hy⟩, fun h => ⟨h.1, fun ys hy => h.2 _ hy⟩⟩
@[simp] theorem realize_succEdgeF {i j : α} :
    (succEdgeF i j).Realize v ↔ SuccPos KLe KEdge (v i) (v j) := by
  simp only [succEdgeF, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
    Formula.realize_iAlls, Formula.realize_imp, realize_edgeF, realize_leF, realize_eqF,
    Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun y hy h1 h2 => h.2.2.2.2 (fun _ => y) hy h1 h2⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun ys hy h1 h2 => h.2.2.2.2 _ hy h1 h2⟩⟩
@[simp] theorem realize_minPosF {i : α} :
    (minPosF i).Realize v ↔ MinPos KLe KPos (v i) := by
  simp only [minPosF, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    realize_posF, realize_leF, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h => ⟨h.1, fun y hy => h.2 (fun _ => y) hy⟩, fun h => ⟨h.1, fun ys hy => h.2 _ hy⟩⟩
@[simp] theorem realize_maxPosF {i : α} :
    (maxPosF i).Realize v ↔ MaxPos KLe KPos (v i) := by
  simp only [maxPosF, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    realize_posF, realize_leF, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h => ⟨h.1, fun y hy => h.2 (fun _ => y) hy⟩, fun h => ⟨h.1, fun ys hy => h.2 _ hy⟩⟩
@[simp] theorem realize_succPosF {i j : α} :
    (succPosF i j).Realize v ↔ SuccPos KLe KPos (v i) (v j) := by
  simp only [succPosF, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
    Formula.realize_iAlls, Formula.realize_imp, realize_posF, realize_leF, realize_eqF,
    Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun y hy h1 h2 => h.2.2.2.2 (fun _ => y) hy h1 h2⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun ys hy h1 h2 => h.2.2.2.2 _ hy h1 h2⟩⟩
@[simp] theorem realize_succAllF {i j : α} :
    (succAllF i j).Realize v ↔ SuccPos KLe (fun _ => True) (v i) (v j) := by
  simp only [succAllF, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
    Formula.realize_iAlls, Formula.realize_imp, realize_leF, realize_eqF,
    Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h => ⟨trivial, trivial, h.1, h.2.1, fun y _ h1 h2 => h.2.2 (fun _ => y) h1 h2⟩,
    fun h => ⟨h.2.2.1, h.2.2.2.1, fun ys h1 h2 => h.2.2.2.2 _ trivial h1 h2⟩⟩


@[simp] theorem realize_wMinF {x p : α} :
    (wMinF x p).Realize v ↔ (∀ y, KLe (v x) y) ∧ MinPos KLe KPos (v p) := by
  simp [wMinF]
@[simp] theorem realize_wMaxF {x p : α} :
    (wMaxF x p).Realize v ↔ (∀ y, KLe y (v x)) ∧ MaxPos KLe KPos (v p) := by
  simp [wMaxF]
@[simp] theorem realize_wSuccF {x p y q : α} :
    (wSuccF x p y q).Realize v ↔ (v x = v y ∧ SuccPos KLe KPos (v p) (v q)) ∨
      (SuccPos KLe (fun _ => True) (v x) (v y) ∧ MaxPos KLe KPos (v p) ∧
        MinPos KLe KPos (v q)) := by
  simp only [wSuccF, Formula.realize_inf, Formula.realize_sup, realize_eqF, realize_succPosF,
    realize_succAllF, realize_maxPosF, realize_minPosF]
@[simp] theorem realize_wLeF {x p y q : α} :
    (wLeF x p y q).Realize v ↔ wideLe KLe (v x, v p) (v y, v q) := by
  simp only [wLeF, Formula.realize_inf, Formula.realize_sup, Formula.realize_not, realize_eqF,
    realize_leF, wideLe]
@[simp] theorem realize_addF {b : Bool} {w i x p : α} :
    (addF b w i x p).Realize v ↔ KSide b (v i) (v w) ∧ KFl (v i) (v x) (v p) := by
  simp [addF]
@[simp] theorem realize_capWF {e x p : α} :
    (capWF e x p).Realize v ↔ (∀ y, KLe (v x) y) ∧ KBit (v e) (v p) := by
  simp [capWF]
@[simp] theorem realize_xor3F {x y z : KL.Formula α} :
    (xor3F x y z).Realize v ↔ (x.Realize v ↔ (y.Realize v ↔ z.Realize v)) := by
  simp [xor3F]
@[simp] theorem realize_maj3F {x y z : KL.Formula α} :
    (maj3F x y z).Realize v ↔ maj (x.Realize v) (y.Realize v) (z.Realize v) := by
  simp only [maj3F, Formula.realize_inf, Formula.realize_sup, maj]

/-- Activity: an incoming and an outgoing edge with a bit set at a position. -/
def KAct (v : M) : Prop :=
  (∃ e x p, KHead e v ∧ KPos p ∧ KFl e x p) ∧ (∃ e x p, KTail e v ∧ KPos p ∧ KFl e x p)

@[simp] theorem realize_actF {x : α} : (actF x).Realize v ↔ KAct (v x) := by
  simp only [actF, Formula.realize_inf, Formula.realize_iExs, realize_headF, realize_tailF,
    realize_posF, realize_flF, Sum.elim_inl, Sum.elim_inr, KAct]
  constructor
  · rintro ⟨⟨ys, h⟩, ⟨zs, h'⟩⟩
    exact ⟨⟨_, _, _, h⟩, ⟨_, _, _, h'⟩⟩
  · rintro ⟨⟨e, x, p, h⟩, ⟨e', x', p', h'⟩⟩
    exact ⟨⟨![e, x, p], h⟩, ⟨![e', x', p'], h'⟩⟩

end RealizeBuilders

/-! ### The clauses -/

section Clauses

noncomputable def chAClause (b : Bool) : KL.Sentence :=
  fo% ∀ v i x p, minEdgeF⟨i⟩ ∧ posF⟨p⟩ → ((psF b)⟨v, i, x, p⟩ ↔ (addF b)⟨v, i, x, p⟩)
noncomputable def chBClause (b : Bool) : KL.Sentence :=
  fo% ∀ v i j x p, succEdgeF⟨i, j⟩ ∧ posF⟨p⟩ →
    ((psF b)⟨v, j, x, p⟩ ↔ xor3F⦃(psF b)⟨v, i, x, p⟩, (addF b)⟨v, j, x, p⟩, (cyF b)⟨v, j, x, p⟩⦄)
noncomputable def chCClause (b : Bool) : KL.Sentence :=
  fo% ∀ v i j x p y q, succEdgeF⟨i, j⟩ ∧ wSuccF⟨x, p, y, q⟩ →
    ((cyF b)⟨v, j, y, q⟩ ↔ maj3F⦃(psF b)⟨v, i, x, p⟩, (addF b)⟨v, j, x, p⟩, (cyF b)⟨v, j, x, p⟩⦄)
noncomputable def chDClause (b : Bool) : KL.Sentence :=
  fo% ∀ v i j x p, succEdgeF⟨i, j⟩ ∧ wMinF⟨x, p⟩ → ¬ (cyF b)⟨v, j, x, p⟩
noncomputable def chEClause (b : Bool) : KL.Sentence :=
  fo% ∀ v i j x p, succEdgeF⟨i, j⟩ ∧ wMaxF⟨x, p⟩ →
    ¬ maj3F⦃(psF b)⟨v, i, x, p⟩, (addF b)⟨v, j, x, p⟩, (cyF b)⟨v, j, x, p⟩⦄
noncomputable def consClause : KL.Sentence :=
  fo% ∀ v e x p, nodeF⟨v⟩ ∧ ¬ srcF⟨v⟩ ∧ ¬ snkF⟨v⟩ ∧ maxEdgeF⟨e⟩ ∧ posF⟨p⟩ →
    ((psF true)⟨v, e, x, p⟩ ↔ (psF false)⟨v, e, x, p⟩)
noncomputable def capClause : KL.Sentence :=
  fo% ∀ e, edgeF⟨e⟩ ∧ ¬ infF⟨e⟩ → ¬ ∃ x p, posF⟨p⟩ ∧ ¬ capWF⟨e, x, p⟩ ∧ flF⟨e, x, p⟩ ∧
    ∀ y q, posF⟨q⟩ → wLeF⟨x, p, y, q⟩ → ¬ (eqF⟨y, x⟩ ∧ eqF⟨q, p⟩) →
      (capWF⟨e, y, q⟩ ↔ flF⟨e, y, q⟩)
noncomputable def cutSrcClause : KL.Sentence := fo% ∀ x, srcF⟨x⟩ → cutF⟨x⟩
noncomputable def cutSnkClause : KL.Sentence := fo% ∀ x, snkF⟨x⟩ → ¬ cutF⟨x⟩
noncomputable def cutOutClause : KL.Sentence :=
  fo% ∀ e u w, tailF⟨e, u⟩ ∧ headF⟨e, w⟩ ∧ cutF⟨u⟩ ∧ ¬ cutF⟨w⟩ →
    ¬ infF⟨e⟩ ∧ ∀ x p, posF⟨p⟩ → (flF⟨e, x, p⟩ ↔ capWF⟨e, x, p⟩)
noncomputable def cutInClause : KL.Sentence :=
  fo% ∀ e u w, tailF⟨e, u⟩ ∧ headF⟨e, w⟩ ∧ ¬ cutF⟨u⟩ ∧ cutF⟨w⟩ →
    ∀ x p, posF⟨p⟩ → ¬ flF⟨e, x, p⟩
noncomputable def injExClause : KL.Sentence :=
  fo% ∀ v, nodeF⟨v⟩ ∧ actF⟨v⟩ → ∃ w, kappaF⟨w⟩ ∧ injF⟨v, w⟩
noncomputable def injInjClause : KL.Sentence :=
  fo% ∀ v v' w, actF⟨v⟩ ∧ actF⟨v'⟩ ∧ injF⟨v, w⟩ ∧ injF⟨v', w⟩ → eqF⟨v, v'⟩

noncomputable def chainClauses (b : Bool) : KL.Sentence :=
  chAClause b ⊓ (chBClause b ⊓ (chCClause b ⊓ (chDClause b ⊓ chEClause b)))

/-- The kernel of the certificate. -/
noncomputable def certKernel : KL.Sentence :=
  chainClauses true ⊓ (chainClauses false ⊓ (consClause ⊓ (capClause ⊓ (cutSrcClause ⊓
    (cutSnkClause ⊓ (cutOutClause ⊓ (cutInClause ⊓ (injExClause ⊓ injInjClause))))))))

end Clauses

/-! ### Realization of the clauses -/

section RealizeClauses

variable {M : Type} [KL.Structure M]

/-- The chain data of a vertex. -/
def KSv (b : Bool) (v : M) : M → Prop := fun e => KSide b e v
def KWt : M → M × M → Prop := fun e q => KFl e q.1 q.2
def KPSv (b : Bool) (v : M) : M → M × M → Prop := fun e q => KPS b v e q.1 q.2
def KCYv (b : Bool) (v : M) : M → M × M → Prop := fun e q => KCY b v e q.1 q.2

/-- The certificate, read in a kernel structure. -/
structure KCert (M : Type) [KL.Structure M] : Prop where
  chain : ∀ (b : Bool) (v : M), IsChain KLe KEdge (wideLe KLe) (WidePosn KPos) (KSv b v) KWt (KPSv b v)
    (KCYv b v)
  cons : ∀ v e x p : M, KNode v → ¬ KSrc v → ¬ KSnk v → MaxPos KLe KEdge e → KPos p →
    (KPS true v e x p ↔ KPS false v e x p)
  cap : ∀ e : M, KEdge e → ¬ KInf e →
    ¬ binNum (wideLe KLe) (WidePosn KPos) (fun q => (∀ y, KLe q.1 y) ∧ KBit e q.2) <
      binNum (wideLe KLe) (WidePosn KPos) (fun q => KFl e q.1 q.2)
  cut_src : ∀ x : M, KSrc x → KCut x
  cut_snk : ∀ x : M, KSnk x → ¬ KCut x
  cut_out : ∀ e u w : M, KTail e u → KHead e w → KCut u → ¬ KCut w →
    ¬ KInf e ∧ ∀ x p, KPos p → (KFl e x p ↔ (∀ y, KLe x y) ∧ KBit e p)
  cut_in : ∀ e u w : M, KTail e u → KHead e w → ¬ KCut u → KCut w → ∀ x p, KPos p → ¬ KFl e x p
  inj_ex : ∀ v : M, KNode v → KAct v → ∃ w, KKappa w ∧ KInj v w
  inj_inj : ∀ v v' w : M, KAct v → KAct v' → KInj v w → KInj v' w → v = v'

theorem realize_chAClause (b : Bool) : M ⊨ chAClause b ↔
    ∀ (v i : M) (q : M × M), MinPos KLe KEdge i → WidePosn KPos q →
      (KPSv b v i q ↔ ChainAdd (KSv b v) KWt i q) := by
  simp only [chAClause, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_iff, realize_minEdgeF, realize_posF, realize_psF,
    realize_addF, Sum.elim_inr]
  exact ⟨fun h v i q hi hq => h ![v, i, q.1, q.2] ⟨hi, hq⟩,
    fun h xs hx => h (xs 0) (xs 1) (xs 2, xs 3) hx.1 hx.2⟩

theorem realize_chBClause (b : Bool) : M ⊨ chBClause b ↔
    ∀ (v i j : M) (q : M × M), SuccPos KLe KEdge i j → WidePosn KPos q →
      (KPSv b v j q ↔ (KPSv b v i q ↔ (ChainAdd (KSv b v) KWt j q ↔ KCYv b v j q))) := by
  simp only [chBClause, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_iff, realize_succEdgeF, realize_posF, realize_psF,
    realize_addF, realize_cyF, realize_xor3F, Sum.elim_inr]
  exact ⟨fun h v i j q hi hq => h ![v, i, j, q.1, q.2] ⟨hi, hq⟩,
    fun h xs hx => h (xs 0) (xs 1) (xs 2) (xs 3, xs 4) hx.1 hx.2⟩

theorem realize_chCClause (hlin : IsLinOrd (KLe (M := M))) (b : Bool) : M ⊨ chCClause b ↔
    ∀ (v i j : M) (q q' : M × M), SuccPos KLe KEdge i j → SuccPos (wideLe KLe) (WidePosn KPos) q q' →
      (KCYv b v j q' ↔ maj (KPSv b v i q) (ChainAdd (KSv b v) KWt j q) (KCYv b v j q)) := by
  simp only [chCClause, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_iff, realize_succEdgeF, realize_wSuccF, realize_psF,
    realize_addF, realize_cyF, realize_maj3F, Sum.elim_inr]
  constructor
  · rintro h v i j ⟨x, p⟩ ⟨y, q⟩ hi hq
    exact h ![v, i, j, x, p, y, q] ⟨hi, (succPos_wide hlin).mp hq⟩
  · intro h xs hx
    exact h (xs 0) (xs 1) (xs 2) (xs 3, xs 4) (xs 5, xs 6) hx.1 ((succPos_wide hlin).mpr hx.2)

theorem realize_chDClause (hlin : IsLinOrd (KLe (M := M))) (b : Bool) : M ⊨ chDClause b ↔
    ∀ (v i j : M) (q : M × M), SuccPos KLe KEdge i j → MinPos (wideLe KLe) (WidePosn KPos) q →
      ¬ KCYv b v j q := by
  simp only [chDClause, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_not, realize_succEdgeF, realize_wMinF, realize_cyF,
    Sum.elim_inr]
  constructor
  · rintro h v i j ⟨x, p⟩ hi hq
    exact h ![v, i, j, x, p] ⟨hi, (minPos_wide hlin).mp hq⟩
  · intro h xs hx
    exact h (xs 0) (xs 1) (xs 2) (xs 3, xs 4) hx.1 ((minPos_wide hlin).mpr hx.2)

theorem realize_chEClause (hlin : IsLinOrd (KLe (M := M))) (b : Bool) : M ⊨ chEClause b ↔
    ∀ (v i j : M) (q : M × M), SuccPos KLe KEdge i j → MaxPos (wideLe KLe) (WidePosn KPos) q →
      ¬ maj (KPSv b v i q) (ChainAdd (KSv b v) KWt j q) (KCYv b v j q) := by
  simp only [chEClause, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_not, realize_succEdgeF, realize_wMaxF, realize_psF,
    realize_addF, realize_cyF, realize_maj3F, Sum.elim_inr]
  constructor
  · rintro h v i j ⟨x, p⟩ hi hq
    exact h ![v, i, j, x, p] ⟨hi, (maxPos_wide hlin).mp hq⟩
  · intro h xs hx
    exact h (xs 0) (xs 1) (xs 2) (xs 3, xs 4) hx.1 ((maxPos_wide hlin).mpr hx.2)

theorem realize_chainClauses (hlin : IsLinOrd (KLe (M := M))) (b : Bool) :
    M ⊨ chainClauses b ↔ ∀ v : M, IsChain KLe KEdge (wideLe KLe) (WidePosn KPos) (KSv b v) KWt
      (KPSv b v) (KCYv b v) := by
  simp only [chainClauses, Sentence.realize_inf, realize_chAClause, realize_chBClause,
    realize_chCClause hlin, realize_chDClause hlin, realize_chEClause hlin]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩ v
    exact ⟨h1 v, h2 v, h3 v, h4 v, h5 v⟩
  · intro h
    exact ⟨fun v => (h v).1, fun v => (h v).2.1, fun v => (h v).2.2.1, fun v => (h v).2.2.2.1,
      fun v => (h v).2.2.2.2⟩

theorem realize_consClause : M ⊨ consClause ↔
    ∀ v e x p : M, KNode v → ¬ KSrc v → ¬ KSnk v → MaxPos KLe KEdge e → KPos p →
      (KPS true v e x p ↔ KPS false v e x p) := by
  simp only [consClause, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_iff, Formula.realize_not, realize_nodeF, realize_srcF,
    realize_snkF, realize_maxEdgeF, realize_posF, realize_psF, Sum.elim_inr]
  exact ⟨fun h v e x p h1 h2 h3 h4 h5 => h ![v, e, x, p] ⟨h1, h2, h3, h4, h5⟩,
    fun h xs hx => h _ _ _ _ hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2⟩

theorem realize_capClause (hlin : IsLinOrd (KLe (M := M))) [Finite M] : M ⊨ capClause ↔
    ∀ e : M, KEdge e → ¬ KInf e →
      ¬ binNum (wideLe KLe) (WidePosn KPos) (fun q => (∀ y, KLe q.1 y) ∧ KBit e q.2) <
        binNum (wideLe KLe) (WidePosn KPos) (fun q => KFl e q.1 q.2) := by
  have hPlin := isLinOrd_wideLe' hlin
  simp only [capClause, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_inf, Formula.realize_iff, Formula.realize_not,
    realize_edgeF, realize_infF, realize_posF, realize_capWF, realize_flF, realize_wLeF,
    realize_eqF, Sum.elim_inr, Sum.elim_inl]
  have key : ∀ e : M, (binNum (wideLe KLe) (WidePosn KPos)
      (fun q => (∀ y, KLe q.1 y) ∧ KBit e q.2) <
        binNum (wideLe KLe) (WidePosn KPos) (fun q => KFl e q.1 q.2)) ↔
      ∃ x p : M, KPos p ∧ ¬ ((∀ y, KLe x y) ∧ KBit e p) ∧ KFl e x p ∧
        ∀ y q : M, KPos q → wideLe KLe (x, p) (y, q) → ¬ (y = x ∧ q = p) →
          (((∀ z, KLe y z) ∧ KBit e q) ↔ KFl e y q) := by
    intro e
    rw [binNum_lt_iff hPlin _ (WidePosn KPos) rfl]
    constructor
    · rintro ⟨⟨x, p⟩, hp, h1, h2, h3⟩
      refine ⟨x, p, hp, h1, h2, fun y q hq hle hne => h3 (y, q) hq hle ?_⟩
      intro heq
      exact hne ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    · rintro ⟨x, p, hp, h1, h2, h3⟩
      refine ⟨(x, p), hp, h1, h2, fun ⟨y, q⟩ hq hle hne => h3 y q hq hle ?_⟩
      rintro ⟨rfl, rfl⟩
      exact hne rfl
  simp only [key]
  constructor
  · intro h e he hinf ⟨x, p, h1, h2, h3, h4⟩
    exact h (fun _ => e) ⟨he, hinf⟩ ⟨![x, p], h1, h2, h3, fun ys hy hle hne =>
      h4 (ys 0) (ys 1) hy hle hne⟩
  · intro h es hes ⟨xs, h1, h2, h3, h4⟩
    exact h (es 0) hes.1 hes.2 ⟨xs 0, xs 1, h1, h2, h3, fun y q hq hle hne =>
      h4 ![y, q] hq hle hne⟩

theorem realize_cutSrcClause : M ⊨ cutSrcClause ↔ ∀ x : M, KSrc x → KCut x := by
  simp only [cutSrcClause, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    realize_srcF, realize_cutF, Sum.elim_inr]
  exact ⟨fun h x hx => h (fun _ => x) hx, fun h xs hx => h _ hx⟩

theorem realize_cutSnkClause : M ⊨ cutSnkClause ↔ ∀ x : M, KSnk x → ¬ KCut x := by
  simp only [cutSnkClause, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_not, realize_snkF, realize_cutF, Sum.elim_inr]
  exact ⟨fun h x hx => h (fun _ => x) hx, fun h xs hx => h _ hx⟩

theorem realize_cutOutClause : M ⊨ cutOutClause ↔
    ∀ e u w : M, KTail e u → KHead e w → KCut u → ¬ KCut w →
      ¬ KInf e ∧ ∀ x p, KPos p → (KFl e x p ↔ (∀ y, KLe x y) ∧ KBit e p) := by
  simp only [cutOutClause, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_iff, Formula.realize_not, realize_tailF, realize_headF,
    realize_cutF, realize_infF, realize_posF, realize_flF, realize_capWF, Sum.elim_inr,
    Sum.elim_inl]
  constructor
  · intro h e u w h1 h2 h3 h4
    obtain ⟨hi, hb⟩ := h ![e, u, w] ⟨h1, h2, h3, h4⟩
    exact ⟨hi, fun x p hp => hb ![x, p] hp⟩
  · intro h es hes
    obtain ⟨hi, hb⟩ := h _ _ _ hes.1 hes.2.1 hes.2.2.1 hes.2.2.2
    exact ⟨hi, fun xs hp => hb _ _ hp⟩

theorem realize_cutInClause : M ⊨ cutInClause ↔
    ∀ e u w : M, KTail e u → KHead e w → ¬ KCut u → KCut w → ∀ x p, KPos p → ¬ KFl e x p := by
  simp only [cutInClause, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_not, realize_tailF, realize_headF,
    realize_cutF, realize_posF, realize_flF, Sum.elim_inr, Sum.elim_inl]
  constructor
  · intro h e u w h1 h2 h3 h4 x p hp
    exact h ![e, u, w] ⟨h1, h2, h3, h4⟩ ![x, p] hp
  · intro h es hes xs hp
    exact h _ _ _ hes.1 hes.2.1 hes.2.2.1 hes.2.2.2 _ _ hp

theorem realize_injExClause : M ⊨ injExClause ↔
    ∀ v : M, KNode v → KAct v → ∃ w, KKappa w ∧ KInj v w := by
  simp only [injExClause, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_inf, realize_nodeF, realize_actF, realize_kappaF,
    realize_injF, Sum.elim_inr, Sum.elim_inl]
  constructor
  · intro h v h1 h2
    obtain ⟨ws, hw⟩ := h (fun _ => v) ⟨h1, h2⟩
    exact ⟨ws 0, hw⟩
  · intro h vs hv
    obtain ⟨w, hw⟩ := h _ hv.1 hv.2
    exact ⟨fun _ => w, hw⟩

theorem realize_injInjClause : M ⊨ injInjClause ↔
    ∀ v v' w : M, KAct v → KAct v' → KInj v w → KInj v' w → v = v' := by
  simp only [injInjClause, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, realize_actF, realize_injF, realize_eqF, Sum.elim_inr]
  exact ⟨fun h v v' w h1 h2 h3 h4 => h ![v, v', w] ⟨h1, h2, h3, h4⟩,
    fun h xs hx => h _ _ _ hx.1 hx.2.1 hx.2.2.1 hx.2.2.2⟩

theorem realize_certKernel (hlin : IsLinOrd (KLe (M := M))) [Finite M] :
    M ⊨ certKernel ↔ KCert M := by
  simp only [certKernel, Sentence.realize_inf, realize_chainClauses hlin, realize_consClause,
    realize_capClause hlin, realize_cutSrcClause, realize_cutSnkClause, realize_cutOutClause,
    realize_cutInClause, realize_injExClause, realize_injInjClause]
  constructor
  · rintro ⟨h1, h0, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨fun b v => by cases b; exact h0 v; exact h1 v, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨h1 true, h1 false, h2, h3, h4, h5, h6, h7, h8, h9⟩

end RealizeClauses

end MFProof
