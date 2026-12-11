import Proof.Gadget
import DescriptiveComplexity.Relativized
import DescriptiveComplexity.Problems.ThreeColorability

/-!
# NP-hardness, by a reduction from 3-colorability

A relativized ordered first-order interpretation of dimension 2 maps a graph `(V, E)` to a
structure isomorphic to the gadget `NE V E`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open FirstOrder Language Structure Spec Problem DescriptiveComplexity

namespace Proof

/-- The tags of the interpretation. -/
inductive HTag where
  | triL (i : Fin 6)
  | edge
  | triR (i : Fin 6)
  | va (l : Fin 3)
  | vx
  | rel
  | pa (p : Fin 2)
  | px
  | unit (i : Fin 7)
  deriving DecidableEq, Fintype

/-- The input vocabulary: graphs with a linear order. -/
abbrev L0 : Language := Language.graph.sum Language.order

section Formulas

variable {α : Type}

/-- The adjacency symbol of the input vocabulary. -/
def adjSym : L0.Relations 2 := Sum.inl adj

/-- `adj(x, y)`. -/
def adjF (x y : α) : L0.Formula α := Relations.formula₂ adjSym (Term.var x) (Term.var y)
/-- `x ≤ y`. -/
def leF (x y : α) : L0.Formula α := Relations.formula₂ leSymb (Term.var x) (Term.var y)
/-- `x = y`. -/
def eqF (x y : α) : L0.Formula α := Term.equal (Term.var x) (Term.var y)
/-- `x < y`. -/
def ltF (x y : α) : L0.Formula α := leF x y ⊓ ∼(eqF x y)
/-- `x` is the least element. -/
noncomputable def minF (x : α) : L0.Formula α := fo%[x] ∀ z, leF⟨x, z⟩

end Formulas

open HTag

/-- The domain formulas. -/
noncomputable def domF : HTag → L0.Formula (Fin 2)
  | edge => adjF 0 1
  | vx => eqF 0 1
  | px => eqF 0 1
  | _ => eqF 0 1 ⊓ minF 0

/-- A sort, as a formula. -/
def sortF (P : HTag → Prop) [DecidablePred P] (t : HTag) : L0.Formula (Fin 1 × Fin 2) :=
  if P t then ⊤ else ⊥

/-- The tags of atoms of `q`. -/
def isAtomLT : HTag → Bool
  | triL _ => true
  | edge => true
  | _ => false
/-- The tags of atoms of `q'`. -/
def isAtomRT : HTag → Bool
  | triR _ => true
  | _ => false
/-- The tags of variables. -/
def isVarT : HTag → Bool
  | va _ => true
  | vx => true
  | _ => false
/-- The tags of relation symbols. -/
def isRelT : HTag → Bool
  | rel => true
  | _ => false
/-- The tags of positions. -/
def isPosT : HTag → Bool
  | pa _ => true
  | px => true
  | _ => false
/-- The tags of units. -/
def isUnitT : HTag → Bool
  | unit _ => true
  | _ => false

/-- The order. -/
def ltForm : HTag → HTag → L0.Formula (Fin 2 × Fin 2)
  | pa i, pa j => if i < j then ⊤ else ⊥
  | pa _, px => ⊤
  | px, px => ltF (0, 0) (1, 0)
  | _, _ => ⊥

/-- The binary digits. -/
def bitForm : HTag → HTag → L0.Formula (Fin 2 × Fin 2)
  | va l, pa p => if bitTab l p then ⊤ else ⊥
  | vx, px => eqF (0, 0) (1, 0)
  | _, _ => ⊥

/-- The relation symbol of atoms. -/
def atomRelForm : HTag → HTag → L0.Formula (Fin 2 × Fin 2)
  | triL _, rel => ⊤
  | edge, rel => ⊤
  | triR _, rel => ⊤
  | _, _ => ⊥

/-- The arguments. -/
def argForm : HTag → HTag → HTag → L0.Formula (Fin 3 × Fin 2)
  | triL i, pa p, va l => if tri i p = l then ⊤ else ⊥
  | triR i, pa p, va l => if tri i p = l then ⊤ else ⊥
  | edge, pa p, vx => if p = 0 then eqF (2, 0) (0, 0) else eqF (2, 0) (0, 1)
  | _, _, _ => ⊥

/-- The interpretation. -/
noncomputable def interp : RelFOInterpretation L0 Spec.L HTag 2 where
  relFormula := fun {n} R ts => match n, R with
    | _, .atomL => if isAtomLT (ts 0) then ⊤ else ⊥
    | _, .atomR => if isAtomRT (ts 0) then ⊤ else ⊥
    | _, .var => if isVarT (ts 0) then ⊤ else ⊥
    | _, .rel => if isRelT (ts 0) then ⊤ else ⊥
    | _, .pos => if isPosT (ts 0) then ⊤ else ⊥
    | _, .unit => if isUnitT (ts 0) then ⊤ else ⊥
    | _, .lt => ltForm (ts 0) (ts 1)
    | _, .bit => bitForm (ts 0) (ts 1)
    | _, .headL => ⊥
    | _, .headR => ⊥
    | _, .atomRel => atomRelForm (ts 0) (ts 1)
    | _, .arg => argForm (ts 0) (ts 1) (ts 2)
  domFormula := domF

section Map

variable {A : Type} [Language.graph.Structure A] [LinearOrder A]

/-- The adjacency of the input graph. -/
def adjA (u v : A) : Prop := RelMap adj ![u, v]

@[simp] theorem realize_ite_top_bot {L : Language} {M : Type} [L.Structure M] {β : Type}
    (c : Prop) [Decidable c] (w : β → M) :
    (if c then (⊤ : L.Formula β) else ⊥).Realize w ↔ c := by
  split_ifs with h <;> simp [h]

@[simp] theorem realize_adjF {β : Type} (x y : β) (w : β → A) :
    (adjF x y).Realize w ↔ adjA (w x) (w y) := by
  unfold adjF adjA
  rw [Formula.realize_rel₂]
  exact Iff.rfl

@[simp] theorem realize_leF {β : Type} (x y : β) (w : β → A) :
    (leF x y).Realize w ↔ w x ≤ w y := by
  simp [leF]

@[simp] theorem realize_eqF {β : Type} (x y : β) (w : β → A) :
    (eqF x y).Realize w ↔ w x = w y := by
  simp [eqF]

@[simp] theorem realize_ltF {β : Type} (x y : β) (w : β → A) :
    (ltF x y).Realize w ↔ w x < w y := by
  simp [ltF, lt_iff_le_and_ne]

@[simp] theorem realize_minF {β : Type} (x : β) (w : β → A) :
    (minF x).Realize w ↔ ∀ z, w x ≤ z := by
  simp only [minF, Formula.realize_iAlls, realize_leF, Sum.elim_inl, Sum.elim_inr,
    forall_fin1_fun]

/-- The element of the gadget an element of the interpreted structure stands for. -/
def toNE : interp.MapRel A → NE A adjA
  | ⟨(triL i, _), _⟩ => .triL i
  | ⟨(edge, w), h⟩ => .edge (w 0) (w 1) (by simpa [interp, domF] using h)
  | ⟨(triR i, _), _⟩ => .triR i
  | ⟨(va l, _), _⟩ => .va l
  | ⟨(vx, w), _⟩ => .vx (w 0)
  | ⟨(rel, _), _⟩ => .rel
  | ⟨(pa p, _), _⟩ => .pa p
  | ⟨(px, w), _⟩ => .px (w 0)
  | ⟨(unit i, _), _⟩ => .unit i

theorem relMap_lt (xs : Fin 2 → interp.MapRel A) :
    RelMap sdLt xs ↔ NE.lt (toNE (xs 0)) (toNE (xs 1)) := by
  rw [RelFOInterpretation.relMap_mapRel]
  rcases hx : xs 0 with ⟨⟨t0, w0⟩, h0⟩
  rcases hy : xs 1 with ⟨⟨t1, w1⟩, h1⟩
  change (ltForm (xs 0).1.1 (xs 1).1.1).Realize _ ↔ _
  cases t0 <;> cases t1 <;> simp [ltForm, toNE, NE.lt, hx, hy]

theorem relMap_bit (xs : Fin 2 → interp.MapRel A) :
    RelMap sdBit xs ↔ NE.bit (toNE (xs 0)) (toNE (xs 1)) := by
  rw [RelFOInterpretation.relMap_mapRel]
  rcases hx : xs 0 with ⟨⟨t0, w0⟩, h0⟩
  rcases hy : xs 1 with ⟨⟨t1, w1⟩, h1⟩
  change (bitForm (xs 0).1.1 (xs 1).1.1).Realize _ ↔ _
  cases t0 <;> cases t1 <;> simp [bitForm, toNE, NE.bit, hx, hy, eq_comm]

theorem relMap_atomRel (xs : Fin 2 → interp.MapRel A) :
    RelMap sdAtomRel xs ↔ NE.atomRel (toNE (xs 0)) (toNE (xs 1)) := by
  rw [RelFOInterpretation.relMap_mapRel]
  rcases hx : xs 0 with ⟨⟨t0, w0⟩, h0⟩
  rcases hy : xs 1 with ⟨⟨t1, w1⟩, h1⟩
  change (atomRelForm (xs 0).1.1 (xs 1).1.1).Realize _ ↔ _
  cases t0 <;> cases t1 <;> simp [atomRelForm, toNE, NE.atomRel, hx, hy]

theorem relMap_arg (xs : Fin 3 → interp.MapRel A) :
    RelMap sdArg xs ↔ NE.arg (toNE (xs 0)) (toNE (xs 1)) (toNE (xs 2)) := by
  rw [RelFOInterpretation.relMap_mapRel]
  rcases hx : xs 0 with ⟨⟨t0, w0⟩, h0⟩
  rcases hy : xs 1 with ⟨⟨t1, w1⟩, h1⟩
  rcases hz : xs 2 with ⟨⟨t2, w2⟩, h2⟩
  change (argForm (xs 0).1.1 (xs 1).1.1 (xs 2).1.1).Realize _ ↔ _
  cases t0 <;> cases t1 <;> cases t2 <;> simp [argForm, toNE, NE.arg, hx, hy, hz]
  split_ifs <;> simp_all

theorem relMap_unary (R : Spec.L.Relations 1) (P : HTag → Bool) (Q : NE A adjA → Prop)
    (hR : ∀ ts, interp.relFormula R ts = if P (ts 0) then ⊤ else ⊥)
    (hPQ : ∀ x : interp.MapRel A, P x.1.1 = true ↔ Q (toNE x))
    (xs : Fin 1 → interp.MapRel A) : RelMap R xs ↔ Q (toNE (xs 0)) := by
  rw [RelFOInterpretation.relMap_mapRel, hR, realize_ite_top_bot]
  exact hPQ (xs 0)

theorem fin2_ext {w w' : Fin 2 → A} (h0 : w 0 = w' 0) (h1 : w 1 = w' 1) : w = w' := by
  funext j; fin_cases j <;> assumption

theorem toNE_injective : Function.Injective (toNE (A := A)) := by
  rintro ⟨⟨t0, w0⟩, h0⟩ ⟨⟨t1, w1⟩, h1⟩ h
  have single : ∀ {w w' : Fin 2 → A}, (w 0 = w 1 ∧ ∀ z, w 0 ≤ z) →
      (w' 0 = w' 1 ∧ ∀ z, w' 0 ≤ z) → w = w' := by
    intro w w' ⟨e, m⟩ ⟨e', m'⟩
    have : w 0 = w' 0 := le_antisymm (m _) (m' _)
    exact fin2_ext this (by rw [← e, ← e', this])
  have diag : ∀ {w w' : Fin 2 → A}, w 0 = w 1 → w' 0 = w' 1 → w 0 = w' 0 → w = w' := by
    intro w w' e e' h
    exact fin2_ext h (by rw [← e, ← e', h])
  cases t0 <;> cases t1 <;> simp [toNE] at h <;>
    simp only [interp, domF, Formula.realize_inf, realize_eqF, realize_minF, realize_adjF] at h0 h1
  all_goals first
    | exact Subtype.ext (Prod.ext (by simp [h]) (single h0 h1))
    | exact Subtype.ext (Prod.ext rfl (diag h0 h1 h))
    | exact Subtype.ext (Prod.ext rfl (fin2_ext h.1 h.2))

theorem toNE_surjective [Finite A] [Nonempty A] : Function.Surjective (toNE (A := A)) := by
  obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
  have hs : ∀ t : HTag, t ≠ edge → t ≠ vx → t ≠ px →
      (interp.domFormula t).Realize (fun _ : Fin 2 => m) := by
    intro t h1 h2 h3
    cases t <;> simp_all [interp, domF]
  intro y
  cases y with
  | triL i => exact ⟨⟨(triL i, fun _ => m), hs _ (by simp) (by simp) (by simp)⟩, rfl⟩
  | edge u v h =>
    refine ⟨⟨(edge, ![u, v]), by simpa [interp, domF] using h⟩, rfl⟩
  | triR i => exact ⟨⟨(triR i, fun _ => m), hs _ (by simp) (by simp) (by simp)⟩, rfl⟩
  | va l => exact ⟨⟨(va l, fun _ => m), hs _ (by simp) (by simp) (by simp)⟩, rfl⟩
  | vx u => exact ⟨⟨(vx, fun _ => u), by simp [interp, domF]⟩, rfl⟩
  | rel => exact ⟨⟨(rel, fun _ => m), hs _ (by simp) (by simp) (by simp)⟩, rfl⟩
  | pa p => exact ⟨⟨(pa p, fun _ => m), hs _ (by simp) (by simp) (by simp)⟩, rfl⟩
  | px u => exact ⟨⟨(px, fun _ => u), by simp [interp, domF]⟩, rfl⟩
  | unit i => exact ⟨⟨(unit i, fun _ => m), hs _ (by simp) (by simp) (by simp)⟩, rfl⟩

/-- The interpreted structure is isomorphic to the gadget. -/
noncomputable def eqv [Finite A] [Nonempty A] : interp.MapRel A ≃[Spec.L] NE A adjA where
  toEquiv := Equiv.ofBijective toNE ⟨toNE_injective, toNE_surjective⟩
  map_fun' f := isEmptyElim f
  map_rel' := fun {n} R xs => by
    cases R with
    | atomL => exact (relMap_unary _ isAtomLT NE.atomL (fun _ => rfl)
        (fun x => by rcases x with ⟨⟨t, w⟩, h⟩; cases t <;> simp [isAtomLT, toNE, NE.atomL]) xs).symm
    | atomR => exact (relMap_unary _ isAtomRT NE.atomR (fun _ => rfl)
        (fun x => by rcases x with ⟨⟨t, w⟩, h⟩; cases t <;> simp [isAtomRT, toNE, NE.atomR]) xs).symm
    | var => exact (relMap_unary _ isVarT NE.isVar (fun _ => rfl)
        (fun x => by rcases x with ⟨⟨t, w⟩, h⟩; cases t <;> simp [isVarT, toNE, NE.isVar]) xs).symm
    | rel => exact (relMap_unary _ isRelT NE.isRel (fun _ => rfl)
        (fun x => by rcases x with ⟨⟨t, w⟩, h⟩; cases t <;> simp [isRelT, toNE, NE.isRel]) xs).symm
    | pos => exact (relMap_unary _ isPosT NE.isPos (fun _ => rfl)
        (fun x => by rcases x with ⟨⟨t, w⟩, h⟩; cases t <;> simp [isPosT, toNE, NE.isPos]) xs).symm
    | unit => exact (relMap_unary _ isUnitT NE.isUnit (fun _ => rfl)
        (fun x => by rcases x with ⟨⟨t, w⟩, h⟩; cases t <;> simp [isUnitT, toNE, NE.isUnit]) xs).symm
    | lt => exact (relMap_lt xs).symm
    | bit => exact (relMap_bit xs).symm
    | headL => exact ⟨fun h => h.elim, fun h => (Formula.realize_bot.1 h).elim⟩
    | headR => exact ⟨fun h => h.elim, fun h => (Formula.realize_bot.1 h).elim⟩
    | atomRel => exact (relMap_atomRel xs).symm
    | arg => exact (relMap_arg xs).symm

end Map

/-- **The reduction from 3-colorability.** -/
noncomputable def threeCol_reduction : ThreeCol ≤ʳᶠᵒ[≤] (wellFormed ⊓ problem) where
  Tag := HTag
  dim := 2
  toRelInterpretation := interp
  dom_nonempty := fun A _ _ _ _ => by
    obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
    exact ⟨rel, fun _ => m, by simp_all [interp, domF]⟩
  correct := fun A _ _ _ _ => by
    have := interp.mapRel_finite A
    rw [(wellFormed ⊓ problem).iso_invariant (eqv (A := A))]
    have : Finite (NE A adjA) := Finite.of_equiv _ (eqv (A := A)).toEquiv
    rw [DecisionProblem.min_holds, ne_problem_iff]
    change ThreeColorable A ↔ NE A adjA ⊨ wfSentence ∧ _
    rw [realize_wfSentence]
    exact ⟨fun h => ⟨ne_wf, h⟩, fun h => h.2⟩

/-- **NP-hardness.** -/
theorem np_hard : NP.Hard (wellFormed ⊓ problem) :=
  NP.hard_of_relOrderedReduction threeCol_reduction threeCol_NP_hard

end Proof
