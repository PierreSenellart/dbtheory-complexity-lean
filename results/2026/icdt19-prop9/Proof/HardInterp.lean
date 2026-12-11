import Proof.Cert
import DescriptiveComplexity.Problems.CliqueFamily
import DescriptiveComplexity.OrderedComposition

/-!
# The reduction from Vertex Cover: the interpretation

Following Appendix B of the paper: from a graph `Γ`, build the network with a node per
vertex `u`, a node `uv` per (ordered, loop-free) adjacent pair, a source `σ` and a sink
`τ`, unit edges `σ → uv`, infinite edges `uv → u`, `uv → v`, and infinite edges `u → τ`.
The bound is the number of pairs plus the number of marked vertices.

The interpretation is two-dimensional with nine tags. Junk tuples are isolated vertices.
-/

namespace MFProof

open Spec DescriptiveComplexity FirstOrder Language Structure

set_option linter.unusedSectionVars false

/-- The tags of the interpretation. -/
inductive VT : Type
  | vtx | enode | sigma | tau | pos | eS | eL | eR | eT
  deriving DecidableEq

instance : Fintype VT :=
  ⟨{.vtx, .enode, .sigma, .tau, .pos, .eS, .eL, .eR, .eT}, fun t => by cases t <;> decide⟩

instance : Nonempty VT := ⟨.vtx⟩

noncomputable instance : LinearOrder VT := finiteLinearOrder VT

/-- The ordered vocabulary of marked graphs. -/
abbrev OL : Language := Language.markedGraph.sum Language.order

abbrev oAdj : OL.Relations 2 := Sum.inl mgAdj
abbrev oMarked : OL.Relations 1 := Sum.inl mgMarked

section Builders

variable {α : Type}

def oAdjF (x y : α) : OL.Formula α := Relations.formula₂ oAdj (Term.var x) (Term.var y)
def oMarkedF (x : α) : OL.Formula α := Relations.formula₁ oMarked (Term.var x)
def oLeF' (x y : α) : OL.Formula α :=
  Relations.formula₂ (Sum.inr Language.leSymb) (Term.var x) (Term.var y)
def oEqF' (x y : α) : OL.Formula α := Term.equal (Term.var x) (Term.var y)
noncomputable def oBotF (x : α) : OL.Formula α := fo%[x] ∀ y, oLeF'⟨x, y⟩
noncomputable def oRealF (x y : α) : OL.Formula α := oAdjF x y ⊓ ∼(oEqF' x y)

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A] {v : α → A}

@[simp] theorem realize_oAdjF {x y : α} : (oAdjF x y).Realize v ↔ MGAdj (v x) (v y) := by
  simp [oAdjF, MGAdj]
@[simp] theorem realize_oMarkedF {x : α} : (oMarkedF x).Realize v ↔ MGMarked (v x) := by
  simp [oMarkedF, MGMarked]
@[simp] theorem realize_oLeF' {x y : α} : (oLeF' x y).Realize v ↔ v x ≤ v y := by
  simp only [oLeF', Formula.realize_rel₂, Term.realize_var]
  exact Iff.rfl
@[simp] theorem realize_oEqF' {x y : α} : (oEqF' x y).Realize v ↔ v x = v y := by
  simp [oEqF']
@[simp] theorem realize_oBotF {x : α} : (oBotF x).Realize v ↔ ∀ y, v x ≤ y := by
  simp only [oBotF, Formula.realize_iAlls, realize_oLeF', Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h y => h fun _ => y, fun h ys => h (ys 0)⟩
@[simp] theorem realize_oRealF {x y : α} :
    (oRealF x y).Realize v ↔ MGAdj (v x) (v y) ∧ ¬ v x = v y := by
  simp [oRealF]

end Builders

/-- **The interpretation.** -/
noncomputable def mfInterp : FOInterpretation OL Spec.L VT 2 where
  relFormula {n} R :=
    match n, R with
    | _, .node => fun t =>
      match t 0 with
      | .vtx => ⊤
      | .enode => ⊤
      | .sigma => ⊤
      | .tau => ⊤
      | .pos => ⊥
      | .eS => fo%⟨u⟩ ¬ oRealF⟨u, u[1]⟩
      | .eL => fo%⟨u⟩ ¬ oRealF⟨u, u[1]⟩
      | .eR => fo%⟨u⟩ ¬ oRealF⟨u, u[1]⟩
      | .eT => fo%⟨u⟩ ¬ oEqF'⟨u, u[1]⟩
    | _, .edge => fun t =>
      match t 0 with
      | .eS => fo%⟨u⟩ oRealF⟨u, u[1]⟩
      | .eL => fo%⟨u⟩ oRealF⟨u, u[1]⟩
      | .eR => fo%⟨u⟩ oRealF⟨u, u[1]⟩
      | .eT => fo%⟨u⟩ oEqF'⟨u, u[1]⟩
      | _ => ⊥
    | _, .pos => fun t =>
      match t 0 with
      | .pos => ⊤
      | _ => ⊥
    | _, .tail => fun t =>
      match t 0, t 1 with
      | .eS, .sigma => fo%⟨u, v⟩ oRealF⟨u, u[1]⟩ ∧ oBotF⟨v⟩ ∧ oBotF⟨v[1]⟩
      | .eL, .enode => fo%⟨u, v⟩ oRealF⟨u, u[1]⟩ ∧ oEqF'⟨v, u⟩ ∧ oEqF'⟨v[1], u[1]⟩
      | .eR, .enode => fo%⟨u, v⟩ oRealF⟨u, u[1]⟩ ∧ oEqF'⟨v, u⟩ ∧ oEqF'⟨v[1], u[1]⟩
      | .eT, .vtx => fo%⟨u, v⟩ oEqF'⟨u, u[1]⟩ ∧ oEqF'⟨v, u⟩ ∧ oEqF'⟨v[1], u⟩
      | _, _ => ⊥
    | _, .head => fun t =>
      match t 0, t 1 with
      | .eS, .enode => fo%⟨u, v⟩ oRealF⟨u, u[1]⟩ ∧ oEqF'⟨v, u⟩ ∧ oEqF'⟨v[1], u[1]⟩
      | .eL, .vtx => fo%⟨u, v⟩ oRealF⟨u, u[1]⟩ ∧ oEqF'⟨v, u⟩ ∧ oEqF'⟨v[1], u⟩
      | .eR, .vtx => fo%⟨u, v⟩ oRealF⟨u, u[1]⟩ ∧ oEqF'⟨v, u[1]⟩ ∧ oEqF'⟨v[1], u[1]⟩
      | .eT, .tau => fo%⟨u, v⟩ oEqF'⟨u, u[1]⟩ ∧ oBotF⟨v⟩ ∧ oBotF⟨v[1]⟩
      | _, _ => ⊥
    | _, .src => fun t =>
      match t 0 with
      | .sigma => fo%⟨u⟩ oBotF⟨u⟩ ∧ oBotF⟨u[1]⟩
      | _ => ⊥
    | _, .snk => fun t =>
      match t 0 with
      | .tau => fo%⟨u⟩ oBotF⟨u⟩ ∧ oBotF⟨u[1]⟩
      | _ => ⊥
    | _, .inf => fun t =>
      match t 0 with
      | .eL => fo%⟨u⟩ oRealF⟨u, u[1]⟩
      | .eR => fo%⟨u⟩ oRealF⟨u, u[1]⟩
      | .eT => fo%⟨u⟩ oEqF'⟨u, u[1]⟩
      | _ => ⊥
    | _, .bit => fun t =>
      match t 0, t 1 with
      | .eS, .pos => fo%⟨u, v⟩ oRealF⟨u, u[1]⟩ ∧ oBotF⟨v⟩ ∧ oBotF⟨v[1]⟩
      | _, _ => ⊥
    | _, .le => fun t => lexLeF Language.markedGraph 2 (t 0) (t 1)
    | _, .kappa => fun t =>
      match t 0 with
      | .enode => fo%⟨u⟩ oRealF⟨u, u[1]⟩
      | .vtx => fo%⟨u⟩ oEqF'⟨u, u[1]⟩ ∧ oMarkedF⟨u⟩
      | _ => ⊥

/-! ### What the interpreted relations say -/

section Semantics

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A]

/-- A pair giving rise to an edge node: adjacent and distinct. -/
def realP (w : Fin 2 → A) : Prop := MGAdj (w 0) (w 1) ∧ ¬ w 0 = w 1

/-- Both coordinates minimal. -/
def isMinW (w : Fin 2 → A) : Prop := (∀ y, w 0 ≤ y) ∧ (∀ y, w 1 ≤ y)

def nodeP : VT → (Fin 2 → A) → Prop
  | .vtx, _ => True
  | .enode, _ => True
  | .sigma, _ => True
  | .tau, _ => True
  | .pos, _ => False
  | .eS, w => ¬ realP w
  | .eL, w => ¬ realP w
  | .eR, w => ¬ realP w
  | .eT, w => ¬ w 0 = w 1

def edgeP : VT → (Fin 2 → A) → Prop
  | .eS, w => realP w
  | .eL, w => realP w
  | .eR, w => realP w
  | .eT, w => w 0 = w 1
  | _, _ => False

def tailP : VT → (Fin 2 → A) → VT → (Fin 2 → A) → Prop
  | .eS, w, .sigma, v => realP w ∧ isMinW v
  | .eL, w, .enode, v => realP w ∧ v 0 = w 0 ∧ v 1 = w 1
  | .eR, w, .enode, v => realP w ∧ v 0 = w 0 ∧ v 1 = w 1
  | .eT, w, .vtx, v => w 0 = w 1 ∧ v 0 = w 0 ∧ v 1 = w 0
  | _, _, _, _ => False

def headP : VT → (Fin 2 → A) → VT → (Fin 2 → A) → Prop
  | .eS, w, .enode, v => realP w ∧ v 0 = w 0 ∧ v 1 = w 1
  | .eL, w, .vtx, v => realP w ∧ v 0 = w 0 ∧ v 1 = w 0
  | .eR, w, .vtx, v => realP w ∧ v 0 = w 1 ∧ v 1 = w 1
  | .eT, w, .tau, v => w 0 = w 1 ∧ isMinW v
  | _, _, _, _ => False

def srcP : VT → (Fin 2 → A) → Prop
  | .sigma, w => isMinW w
  | _, _ => False

def snkP : VT → (Fin 2 → A) → Prop
  | .tau, w => isMinW w
  | _, _ => False

def infP : VT → (Fin 2 → A) → Prop
  | .eL, w => realP w
  | .eR, w => realP w
  | .eT, w => w 0 = w 1
  | _, _ => False

def bitP : VT → (Fin 2 → A) → VT → (Fin 2 → A) → Prop
  | .eS, w, .pos, v => realP w ∧ isMinW v
  | _, _, _, _ => False

def kapP : VT → (Fin 2 → A) → Prop
  | .enode, w => realP w
  | .vtx, w => w 0 = w 1 ∧ MGMarked (w 0)
  | _, _ => False

/-- The interpreted network. -/
abbrev U (A : Type) := mfInterp.Map A

theorem i_node (t : VT) (w : Fin 2 → A) : MFNode (A := U A) (t, w) ↔ nodeP t w := by
  change RelMap (M := U A) mfNode ![(t, w)] ↔ _
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [mfInterp, nodeP, realP]

theorem i_edge (t : VT) (w : Fin 2 → A) : MFEdge (A := U A) (t, w) ↔ edgeP t w := by
  change RelMap (M := U A) mfEdge ![(t, w)] ↔ _
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [mfInterp, edgeP, realP]

theorem i_pos (t : VT) (w : Fin 2 → A) : MFPos (A := U A) (t, w) ↔ t = .pos := by
  change RelMap (M := U A) mfPos ![(t, w)] ↔ _
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [mfInterp]

theorem i_tail (t : VT) (w : Fin 2 → A) (t' : VT) (w' : Fin 2 → A) :
    MFTail (A := U A) (t, w) (t', w') ↔ tailP t w t' w' := by
  change RelMap (M := U A) mfTail ![(t, w), (t', w')] ↔ _
  rw [FOInterpretation.relMap_map]
  cases t <;> cases t' <;> simp [mfInterp, tailP, realP, isMinW]

theorem i_head (t : VT) (w : Fin 2 → A) (t' : VT) (w' : Fin 2 → A) :
    MFHead (A := U A) (t, w) (t', w') ↔ headP t w t' w' := by
  change RelMap (M := U A) mfHead ![(t, w), (t', w')] ↔ _
  rw [FOInterpretation.relMap_map]
  cases t <;> cases t' <;> simp [mfInterp, headP, realP, isMinW]

theorem i_src (t : VT) (w : Fin 2 → A) : MFSrc (A := U A) (t, w) ↔ srcP t w := by
  change RelMap (M := U A) mfSrc ![(t, w)] ↔ _
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [mfInterp, srcP, isMinW]

theorem i_snk (t : VT) (w : Fin 2 → A) : MFSnk (A := U A) (t, w) ↔ snkP t w := by
  change RelMap (M := U A) mfSnk ![(t, w)] ↔ _
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [mfInterp, snkP, isMinW]

theorem i_inf (t : VT) (w : Fin 2 → A) : MFInf (A := U A) (t, w) ↔ infP t w := by
  change RelMap (M := U A) mfInf ![(t, w)] ↔ _
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [mfInterp, infP, realP]

theorem i_bit (t : VT) (w : Fin 2 → A) (t' : VT) (w' : Fin 2 → A) :
    MFBit (A := U A) (t, w) (t', w') ↔ bitP t w t' w' := by
  change RelMap (M := U A) mfBit ![(t, w), (t', w')] ↔ _
  rw [FOInterpretation.relMap_map]
  cases t <;> cases t' <;> simp [mfInterp, bitP, realP, isMinW]

theorem i_kappa (t : VT) (w : Fin 2 → A) : MFKappa (A := U A) (t, w) ↔ kapP t w := by
  change RelMap (M := U A) mfKappa ![(t, w)] ↔ _
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [mfInterp, kapP, realP, MGMarked]

theorem i_le (x y : U A) : MFLe x y ↔ tagTupleLe x y := by
  change RelMap (M := U A) mfLe ![x, y] ↔ _
  rw [FOInterpretation.relMap_map]
  exact realize_lexLeF

end Semantics

end MFProof
