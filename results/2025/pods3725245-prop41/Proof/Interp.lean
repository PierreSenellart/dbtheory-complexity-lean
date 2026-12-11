import Proof.Core
import DescriptiveComplexity.Problems.CliqueFamily
import DescriptiveComplexity.Relativized
import DescriptiveComplexity.OrderWalk

/-!
# The reduction from Vertex Cover to `RES_set(aa)` as a first-order interpretation

The database `Ξ` of the proof of Proposition 4.1 (see `Proof.Core`), built
from a marked graph `A` by a relativized ordered first-order interpretation of
dimension 2, together with the bookkeeping that the well-formedness condition
`Spec.wfSentence` demands:

* **nodes** `⟨node r, (a, b)⟩` for the five roles `r` (`S`, `T`: `a = b`, the
  facts `s_a → t_a`; `N1`, `N2`, `N3`: `(a, b)` an edge, the internal nodes
  `t_{e,1}, t_{e,2}, t_{e,3}` of the gadget of `e = (a, b)`);
* **positions** `⟨pos r, (a, b)⟩`, one per node, giving each node a one-hot
  identifier; they are ordered by role, then lexicographically by the order
  of the input;
* **tokens**: one per marked vertex, two per edge, so that the bound is
  `k + 2m`.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

/-- The source language: marked graphs with a linear order. -/
abbrev SL : Language := Language.markedGraph.sum Language.order

/-- The adjacency symbol over the ordered expansion. -/
abbrev adjSym : SL.Relations 2 := Sum.inl mgAdj

/-- The mark symbol over the ordered expansion. -/
abbrev markSym : SL.Relations 1 := Sum.inl mgMarked

/-- The roles of the nodes of the gadget database. -/
inductive Role
  | S
  | T
  | N1
  | N2
  | N3
  deriving DecidableEq

/-- The rank of a role, ordering the position blocks. -/
def Role.idx : Role → ℕ
  | .S => 0
  | .T => 1
  | .N1 => 2
  | .N2 => 3
  | .N3 => 4

theorem Role.idx_inj {r r' : Role} (h : r.idx = r'.idx) : r = r' := by
  cases r <;> cases r' <;> first | rfl | (simp [Role.idx] at h)

/-- The kinds of tokens. -/
inductive TokR
  | K
  | K1
  | K2
  deriving DecidableEq

/-- The tags of the interpretation. -/
inductive RTag
  | node (r : Role)
  | pos (r : Role)
  | tok (j : TokR)
  deriving DecidableEq

instance : Fintype Role := ⟨{.S, .T, .N1, .N2, .N3}, fun r => by cases r <;> decide⟩

instance : Fintype TokR := ⟨{.K, .K1, .K2}, fun r => by cases r <;> decide⟩

/-- `RTag` embeds in a finite sum. -/
def RTag.toSum : RTag → Role ⊕ (Role ⊕ TokR)
  | .node r => .inl r
  | .pos r => .inr (.inl r)
  | .tok j => .inr (.inr j)

instance : Finite RTag :=
  Finite.of_injective RTag.toSum (by
    rintro (r | r | j) (r' | r' | j') h <;> simp_all [RTag.toSum])

instance : Nonempty RTag := ⟨.tok .K⟩

/-- Is the tag a node tag? -/
def RTag.isNode : RTag → Bool
  | .node _ => true
  | _ => false

/-- Is the tag a position tag? -/
def RTag.isPos : RTag → Bool
  | .pos _ => true
  | _ => false

/-- Is the tag a token tag? -/
def RTag.isTok : RTag → Bool
  | .tok _ => true
  | _ => false

/-! ### The formulas -/

/-- The two coordinates are equal. -/
noncomputable def diagF : SL.Formula (Fin 2) := Term.equal (Term.var 0) (Term.var 1)

/-- The two coordinates form an edge: distinct and adjacent. -/
noncomputable def edgeDomF : SL.Formula (Fin 2) :=
  ∼(Term.equal (Term.var 0) (Term.var 1)) ⊓
    Relations.formula₂ adjSym (Term.var 0) (Term.var 1)

/-- The domain of a role. -/
noncomputable def roleDom : Role → SL.Formula (Fin 2)
  | .S => diagF
  | .T => diagF
  | _ => edgeDomF

/-- The domain formulas. -/
noncomputable def domF : RTag → SL.Formula (Fin 2)
  | .node r => roleDom r
  | .pos r => roleDom r
  | .tok .K => diagF ⊓ Relations.formula₁ markSym (Term.var 0)
  | .tok _ => edgeDomF

/-- A Boolean constant as a formula. -/
noncomputable def boolF {α : Type} (b : Bool) : SL.Formula α := if b then ⊤ else ⊥

/-- Coordinate `i` of the first argument equals coordinate `j` of the second. -/
noncomputable def eqF (i j : Fin 2) : SL.Formula (Fin 2 × Fin 2) :=
  Term.equal (Term.var (0, i)) (Term.var (1, j))

/-- The two arguments are equal tuples. -/
noncomputable def eqTupF : SL.Formula (Fin 2 × Fin 2) := eqF 0 0 ⊓ eqF 1 1

/-- The lexicographic order on the two arguments. -/
noncomputable def lexF : SL.Formula (Fin 2 × Fin 2) :=
  ltF (0, 0) (1, 0) ⊔ (eqF 0 0 ⊓ ltF (0, 1) (1, 1))

/-- The facts between nodes of the given roles. -/
noncomputable def edgeRoleF : Role → Role → SL.Formula (Fin 2 × Fin 2)
  | .S, .T => eqTupF
  | .T, .N1 => eqF 0 0
  | .T, .N2 => eqF 0 1
  | .N1, .N2 => eqTupF
  | .N2, .N3 => eqTupF
  | _, _ => ⊥

/-- The defining formula of `edge`. -/
noncomputable def edgeRF : RTag → RTag → SL.Formula (Fin 2 × Fin 2)
  | .node r, .node r' => edgeRoleF r r'
  | _, _ => ⊥

/-- The defining formula of `bit`: one-hot identifiers. -/
noncomputable def bitRF : RTag → RTag → SL.Formula (Fin 2 × Fin 2)
  | .node r, .pos r' => if r = r' then eqTupF else ⊥
  | _, _ => ⊥

/-- The defining formula of `lt`: by role, then lexicographically. -/
noncomputable def ltRF : RTag → RTag → SL.Formula (Fin 2 × Fin 2)
  | .pos r, .pos r' => if r.idx < r'.idx then ⊤ else if r = r' then lexF else ⊥
  | _, _ => ⊥

/-- **The interpretation** building the gadget database `Ξ`. -/
noncomputable def interp : RelFOInterpretation SL Spec.L RTag 2 where
  relFormula := fun {n} R =>
    match n, R with
    | _, .node => fun t => boolF (t 0).isNode
    | _, .pos => fun t => boolF (t 0).isPos
    | _, .tok => fun t => boolF (t 0).isTok
    | _, .edge => fun t => edgeRF (t 0) (t 1)
    | _, .bit => fun t => bitRF (t 0) (t 1)
    | _, .lt => fun t => ltRF (t 0) (t 1)
  domFormula := domF

/-! ### Semantics of the formulas -/

section Semantics

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A]

/-- The domain of a role, semantically. -/
def RoleDom : Role → (Fin 2 → A) → Prop
  | .S, w => w 0 = w 1
  | .T, w => w 0 = w 1
  | _, w => IsE MGAdj (w 0) (w 1)

/-- The domain, semantically. -/
def DomP : RTag → (Fin 2 → A) → Prop
  | .node r, w => RoleDom r w
  | .pos r, w => RoleDom r w
  | .tok .K, w => w 0 = w 1 ∧ MGMarked (w 0)
  | .tok _, w => IsE MGAdj (w 0) (w 1)

theorem realize_edgeDomF (w : Fin 2 → A) :
    edgeDomF.Realize w ↔ IsE MGAdj (w 0) (w 1) := by
  simp only [edgeDomF, Formula.realize_inf, Formula.realize_not, Formula.realize_equal,
    Formula.realize_rel₂, Term.realize_var, IsE]
  rfl

theorem realize_domF (t : RTag) (w : Fin 2 → A) : (domF t).Realize w ↔ DomP t w := by
  rcases t with (r | r | j)
  · cases r <;> simp [domF, roleDom, diagF, DomP, RoleDom, realize_edgeDomF]
  · cases r <;> simp [domF, roleDom, diagF, DomP, RoleDom, realize_edgeDomF]
  · cases j
    · simp only [domF, diagF, DomP, Formula.realize_inf, Formula.realize_equal,
        Formula.realize_rel₁, Term.realize_var]
      rfl
    · simp [domF, DomP, realize_edgeDomF]
    · simp [domF, DomP, realize_edgeDomF]

theorem realize_boolF {α : Type} (b : Bool) (v : α → A) : (boolF b).Realize v ↔ b = true := by
  cases b <;> simp [boolF]

/-- The facts between nodes of the given roles, semantically. -/
def ERole : Role → Role → (Fin 2 → A) → (Fin 2 → A) → Prop
  | .S, .T, w, w' => w 0 = w' 0 ∧ w 1 = w' 1
  | .T, .N1, w, w' => w 0 = w' 0
  | .T, .N2, w, w' => w 0 = w' 1
  | .N1, .N2, w, w' => w 0 = w' 0 ∧ w 1 = w' 1
  | .N2, .N3, w, w' => w 0 = w' 0 ∧ w 1 = w' 1
  | _, _, _, _ => False

/-- The facts, semantically. -/
def ERaw : RTag × (Fin 2 → A) → RTag × (Fin 2 → A) → Prop
  | (.node r, w), (.node r', w') => ERole r r' w w'
  | _, _ => False

/-- The lexicographic order on pairs. -/
def Lex2 (w w' : Fin 2 → A) : Prop := w 0 < w' 0 ∨ (w 0 = w' 0 ∧ w 1 < w' 1)

/-- The order of positions, semantically. -/
def PosLt : RTag × (Fin 2 → A) → RTag × (Fin 2 → A) → Prop
  | (.pos r, w), (.pos r', w') => r.idx < r'.idx ∨ (r = r' ∧ Lex2 w w')
  | _, _ => False

/-- The bits, semantically. -/
def BitP : RTag × (Fin 2 → A) → RTag × (Fin 2 → A) → Prop
  | (.node r, w), (.pos r', w') => r = r' ∧ w 0 = w' 0 ∧ w 1 = w' 1
  | _, _ => False

/-- The structure built by the interpretation. -/
abbrev M (A : Type) [Language.markedGraph.Structure A] [LinearOrder A] : Type :=
  interp.MapRel A

theorem node_iff (x : M A) : Spec.RSNode x ↔ x.1.1.isNode = true := by
  change RelMap (M := M A) Spec.rsNode ![x] ↔ _
  rw [RelFOInterpretation.relMap_mapRel]
  exact realize_boolF _ _

theorem pos_iff (x : M A) : Spec.RSPos x ↔ x.1.1.isPos = true := by
  change RelMap (M := M A) Spec.rsPos ![x] ↔ _
  rw [RelFOInterpretation.relMap_mapRel]
  exact realize_boolF _ _

theorem tok_iff (x : M A) : Spec.RSTok x ↔ x.1.1.isTok = true := by
  change RelMap (M := M A) Spec.rsTok ![x] ↔ _
  rw [RelFOInterpretation.relMap_mapRel]
  exact realize_boolF _ _

theorem edge_iff (x y : M A) : Spec.RSEdge x y ↔ ERaw x.1 y.1 := by
  obtain ⟨⟨t, w⟩, hx⟩ := x
  obtain ⟨⟨t', w'⟩, hy⟩ := y
  change RelMap (M := M A) Spec.rsEdge ![⟨(t, w), hx⟩, ⟨(t', w'), hy⟩] ↔ _
  rw [RelFOInterpretation.relMap_mapRel]
  rcases t with (r | r | j) <;> rcases t' with (r' | r' | j') <;>
    simp only [ERaw] <;> simp [interp, edgeRF]
  cases r <;> cases r' <;> simp [ERole, edgeRoleF, eqTupF, eqF]

theorem bit_iff (x y : M A) : Spec.RSBit x y ↔ BitP x.1 y.1 := by
  obtain ⟨⟨t, w⟩, hx⟩ := x
  obtain ⟨⟨t', w'⟩, hy⟩ := y
  change RelMap (M := M A) Spec.rsBit ![⟨(t, w), hx⟩, ⟨(t', w'), hy⟩] ↔ _
  rw [RelFOInterpretation.relMap_mapRel]
  rcases t with (r | r | j) <;> rcases t' with (r' | r' | j') <;>
    simp only [BitP] <;> simp [interp, bitRF]
  by_cases h : r = r' <;> simp [h, eqTupF, eqF]

theorem lt_iff (x y : M A) : Spec.RSLt x y ↔ PosLt x.1 y.1 := by
  obtain ⟨⟨t, w⟩, hx⟩ := x
  obtain ⟨⟨t', w'⟩, hy⟩ := y
  change RelMap (M := M A) Spec.rsLt ![⟨(t, w), hx⟩, ⟨(t', w'), hy⟩] ↔ _
  rw [RelFOInterpretation.relMap_mapRel]
  rcases t with (r | r | j) <;> rcases t' with (r' | r' | j') <;>
    simp only [PosLt] <;> simp [interp, ltRF]
  by_cases h1 : r.idx < r'.idx
  · simp [h1]
  · by_cases h2 : r = r'
    · subst h2
      simp [lexF, eqF, Lex2]
    · simp [h1, h2]

end Semantics

end Proof
