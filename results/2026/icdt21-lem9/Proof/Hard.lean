import Proof.Canon
import DescriptiveComplexity.Problems.ThreeColorability
import DescriptiveComplexity.Relativized
import DescriptiveComplexity.RelComposition

/-!
# coNP-hardness: from 3-colorability to unsatisfiability

A graph `G` (with a linear order on its vertices) is mapped to the encoded query over the
schema `{E/2}` with
* `Φ₁ = ⋀_{i ≠ j} E(cᵢ, cⱼ)` for three distinct constants `c₀, c₁, c₂` (a triangle),
* one negated conjunction, with an atom per pair `(u, v)` of vertices: `E(z_u, z_v)` if
  `(u, v)` is an edge, and `E(c₀, c₁)` otherwise.

The query is satisfiable iff `G` has no homomorphism to the triangle, i.e. iff `G` is not
3-colorable.
-/

set_option linter.unusedSectionVars false

namespace CcqProof

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

/-- The tags of the reduction. -/
inductive HTag where
  | p0 | p1 | pv | sch | pa (i j : Fin 3) | blk | na
  deriving DecidableEq, Fintype

namespace HTag

/-- Positions. -/
def isPos : HTag → Bool
  | p0 | p1 | pv => true
  | _ => false

/-- Atoms of `Φ₁`. -/
def isPA : HTag → Bool
  | pa _ _ => true
  | _ => false

/-- The order between position tags (apart from the vertex positions among themselves). -/
def lePre : HTag → HTag → Bool
  | p0, p0 | p0, p1 | p0, pv | p1, p1 | p1, pv => true
  | _, _ => false

/-- Bits of the constants of the atoms of `Φ₁`: `E(cᵢ, cⱼ)` has `cᵢ` in slot `p0` and
`cⱼ` in slot `p1`, and the bit of `c` at position `p0` (`p1`) is bit `0` (`1`) of `c`. -/
def paBit : HTag → HTag → HTag → Bool
  | pa i _, p0, p0 => i.val.testBit 0
  | pa i _, p0, p1 => i.val.testBit 1
  | pa _ j, p1, p0 => j.val.testBit 0
  | pa _ j, p1, p1 => j.val.testBit 1
  | _, _, _ => false

/-- Tags whose elements are unique (pinned to the least vertex). -/
def isMin : HTag → Bool
  | pv | na => false
  | _ => true

end HTag

/-- The ordered graph vocabulary. -/
abbrev GOL : Language := Language.graph.sum Language.order

section Formulas

variable {β : Type}

/-- The adjacency symbol of the ordered graph vocabulary. -/
abbrev adjSym : GOL.Relations 2 := Sum.inl adj

def gAdj (a b : β) : GOL.Formula β := Relations.formula₂ adjSym (Term.var a) (Term.var b)
def gLe (a b : β) : GOL.Formula β := Relations.formula₂ leSymb (Term.var a) (Term.var b)
def gEq (a b : β) : GOL.Formula β := Term.equal (Term.var a) (Term.var b)
def boolF (b : Bool) : GOL.Formula β := if b then ⊤ else ⊥
noncomputable def gMin (a : β) : GOL.Formula β := Formula.iAlls (Fin 1) (gLe (Sum.inl a) (Sum.inr 0))

/-- The domain formulas. -/
noncomputable def hDom : HTag → GOL.Formula (Fin 2)
  | .pv => gEq 0 1
  | .na => ⊤
  | .pa i j => boolF (decide (i ≠ j)) ⊓ (gEq 0 1 ⊓ gMin 0)
  | _ => gEq 0 1 ⊓ gMin 0

open HTag in
/-- The relation formulas. -/
noncomputable def hRel : ∀ {n : ℕ}, Language.ccqSat.Relations n → (Fin n → HTag) →
    GOL.Formula (Fin n × Fin 2)
  | _, .posn => fun t => boolF (t 0).isPos
  | _, .le => fun t => boolF (lePre (t 0) (t 1)) ⊔
      (boolF (t 0 == pv && t 1 == pv) ⊓ gLe (0, 0) (1, 0))
  | _, .sch => fun t => boolF (t 0 == sch)
  | _, .ans => fun _ => ⊥
  | _, .patom => fun t => boolF (t 0).isPA
  | _, .inBlk => fun t => boolF (t 0 == na && t 1 == blk)
  | _, .blk => fun t => boolF (t 0 == blk)
  | _, .eqp => fun _ => ⊥
  | _, .neqp => fun _ => ⊥
  | _, .bit => fun _ => ⊥
  | _, .abit => fun t => boolF (t 0 == sch && t 1 == p1)
  | _, .hasArg => fun t => boolF (((t 0).isPA || t 0 == na) && (t 1 == p0 || t 1 == p1))
  | _, .argVar => fun t => boolF (t 0 == na && (t 1 == p0 || t 1 == p1)) ⊓ gAdj (0, 0) (0, 1)
  | _, .argBit => fun t =>
      boolF (paBit (t 0) (t 1) (t 2)) ⊔
      (boolF (t 0 == na && t 1 == p0 && t 2 == pv) ⊓ (gAdj (0, 0) (0, 1) ⊓ gEq (2, 0) (0, 0))) ⊔
      (boolF (t 0 == na && t 1 == p1 && t 2 == pv) ⊓ (gAdj (0, 0) (0, 1) ⊓ gEq (2, 0) (0, 1))) ⊔
      (boolF (t 0 == na && t 1 == p1 && t 2 == p0) ⊓ ∼(gAdj (0, 0) (0, 1)))

end Formulas

/-- The relativized interpretation. -/
noncomputable def hInterp : RelFOInterpretation GOL Language.ccqSat HTag 2 where
  relFormula := hRel
  domFormula := hDom

section Realize

variable {A : Type} [Language.graph.Structure A] [LinearOrder A] {β : Type} {v : β → A}

/-- Adjacency. -/
def GAdj (u w : A) : Prop := RelMap (adj : Language.graph.Relations 2) ![u, w]

@[simp] theorem realize_gAdj (a b : β) : (gAdj a b).Realize v ↔ GAdj (v a) (v b) := by
  unfold gAdj
  rw [Formula.realize_rel₂]
  exact DescriptiveComplexity.relMap_sumInl (L := Language.graph) adj _

@[simp] theorem realize_gLe (a b : β) : (gLe a b).Realize v ↔ v a ≤ v b := by
  simp only [gLe, Formula.realize_rel₂, Term.realize_var, relMap_leSymb]
  rfl

@[simp] theorem realize_gEq (a b : β) : (gEq a b).Realize v ↔ v a = v b := by
  simp [gEq]

@[simp] theorem realize_boolF (b : Bool) : (boolF (β := β) b).Realize v ↔ b = true := by
  cases b <;> simp [boolF]

@[simp] theorem realize_gMin (a : β) : (gMin a).Realize v ↔ ∀ y, v a ≤ y := by
  simp only [gMin, Formula.realize_iAlls, realize_gLe, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h y => h fun _ => y, fun h i => h (i 0)⟩

/-- The domain, in Lean terms. -/
def HDom : HTag → A → A → Prop
  | .pv, a, b => a = b
  | .na, _, _ => True
  | .pa i j, a, b => i ≠ j ∧ a = b ∧ ∀ y, a ≤ y
  | _, a, b => a = b ∧ ∀ y, a ≤ y

theorem realize_hDom (t : HTag) (w : Fin 2 → A) : (hDom t).Realize w ↔ HDom t (w 0) (w 1) := by
  cases t <;> simp [hDom, HDom]

end Realize

/-! ### The interpreted structure -/

section Interp

variable {A : Type} [Language.graph.Structure A] [LinearOrder A]

/-- The interpreted universe. -/
abbrev HM (A : Type) [Language.graph.Structure A] [LinearOrder A] : Type := hInterp.MapRel A

/-- The tag of an element. -/
def tg (x : HM A) : HTag := x.1.1
/-- Its first coordinate. -/
def c0 (x : HM A) : A := x.1.2 0
/-- Its second coordinate. -/
def c1 (x : HM A) : A := x.1.2 1

theorem dom_of (x : HM A) : HDom (tg x) (c0 x) (c1 x) := (realize_hDom _ _).mp x.2

theorem relMap_HM {n : ℕ} (R : Language.ccqSat.Relations n) (xs : Fin n → HM A) :
    RelMap R xs ↔ (hRel R fun i => tg (xs i)).Realize fun p => (xs p.1).1.2 p.2 :=
  RelFOInterpretation.relMap_mapRel _ _ R xs

open HTag

theorem posn_iff (x : HM A) : Posn x ↔ (tg x).isPos = true := by
  simp [Posn, relMap_HM, hRel]

theorem le_iff (x y : HM A) :
    Le x y ↔ lePre (tg x) (tg y) = true ∨ (tg x = pv ∧ tg y = pv ∧ c0 x ≤ c0 y) := by
  simp [Le, relMap_HM, hRel, c0, and_assoc]

theorem sch_iff (x : HM A) : Sch x ↔ tg x = sch := by
  simp [Sch, relMap_HM, hRel]

theorem ans_iff (x : HM A) : ¬ Ans x := by
  simp [Ans, relMap_HM, hRel]

theorem patom_iff (x : HM A) : PAtom x ↔ (tg x).isPA = true := by
  simp [PAtom, relMap_HM, hRel]

theorem inBlk_iff (x b : HM A) : InBlk x b ↔ tg x = na ∧ tg b = blk := by
  simp [InBlk, relMap_HM, hRel]

theorem blk_iff (x : HM A) : Blk x ↔ tg x = blk := by
  simp [Blk, relMap_HM, hRel]

theorem eqp_iff (x : HM A) : ¬ Eqp x := by
  simp [Eqp, relMap_HM, hRel]

theorem neqp_iff (x : HM A) : ¬ Neqp x := by
  simp [Neqp, relMap_HM, hRel]

theorem bit_iff (x p : HM A) : ¬ Bit x p := by
  simp [Bit, relMap_HM, hRel]

theorem abit_iff (x p : HM A) : ABit x p ↔ tg x = sch ∧ tg p = p1 := by
  simp [ABit, relMap_HM, hRel]

theorem hasArg_iff (x s : HM A) :
    HasArg x s ↔ ((tg x).isPA = true ∨ tg x = na) ∧ (tg s = p0 ∨ tg s = p1) := by
  simp [HasArg, relMap_HM, hRel]

theorem argVar_iff (x s : HM A) :
    ArgVar x s ↔ tg x = na ∧ (tg s = p0 ∨ tg s = p1) ∧ GAdj (c0 x) (c1 x) := by
  simp [ArgVar, relMap_HM, hRel, c0, c1, and_assoc]

theorem argBit_iff (x s p : HM A) :
    ArgBit x s p ↔ paBit (tg x) (tg s) (tg p) = true ∨
      (tg x = na ∧ tg s = p0 ∧ tg p = pv ∧ GAdj (c0 x) (c1 x) ∧ c0 p = c0 x) ∨
      (tg x = na ∧ tg s = p1 ∧ tg p = pv ∧ GAdj (c0 x) (c1 x) ∧ c0 p = c1 x) ∨
      (tg x = na ∧ tg s = p1 ∧ tg p = p0 ∧ ¬ GAdj (c0 x) (c1 x)) := by
  simp [ArgBit, relMap_HM, hRel, c0, c1, and_assoc, or_assoc]

end Interp

/-! ### Well-formedness of the interpreted structure -/

namespace HTag

theorem lePre_pos {a b : HTag} (h : lePre a b = true) : a.isPos = true ∧ b.isPos = true := by
  cases a <;> cases b <;> simp_all [lePre, isPos]

theorem lePre_trans {a b c : HTag} (h1 : lePre a b = true) (h2 : lePre b c = true) :
    lePre a c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [lePre]

theorem lePre_antisymm {a b : HTag} (h1 : lePre a b = true) (h2 : lePre b a = true) :
    a = b ∧ a.isMin = true := by
  cases a <;> cases b <;> simp_all [lePre, isMin]

theorem lePre_pv {a : HTag} : lePre pv a = false := by cases a <;> rfl

theorem paBit_spec {a b c : HTag} (h : paBit a b c = true) :
    a.isPA = true ∧ (b = p0 ∨ b = p1) ∧ (c = p0 ∨ c = p1) := by
  cases a <;> cases b <;> cases c <;> simp_all [paBit, isPA]

theorem lePre_slot {a b : HTag} (hb : b = p0 ∨ b = p1) (h : lePre a b = true) :
    a = p0 ∨ a = p1 := by
  rcases hb with rfl | rfl <;> cases a <;> simp_all [lePre]

theorem isMin_pa (i j : Fin 3) : (pa i j).isMin = true := rfl

end HTag

section WFH

variable {A : Type} [Language.graph.Structure A] [LinearOrder A]

open HTag

theorem hm_ext {x y : HM A} (h1 : tg x = tg y) (h2 : c0 x = c0 y) (h3 : c1 x = c1 y) : x = y :=
  Subtype.ext (Prod.ext h1 (funext fun i => by fin_cases i; exact h2; exact h3))

theorem minDom (x : HM A) (hm : (tg x).isMin = true) : c0 x = c1 x ∧ ∀ z, c0 x ≤ z := by
  have h := dom_of x
  cases ht : tg x <;> rw [ht] at h hm <;> simp only [HDom, isMin] at h hm
  all_goals first | exact ⟨h.1, h.2⟩ | exact h.2 | exact absurd hm (by simp)

theorem pvDom (x : HM A) (hp : tg x = pv) : c0 x = c1 x := by
  have h := dom_of x
  rw [hp] at h
  exact h

theorem eq_of_isMin {x y : HM A} (ht : tg x = tg y) (hm : (tg x).isMin = true) : x = y := by
  obtain ⟨hx1, hx2⟩ := minDom x hm
  obtain ⟨hy1, hy2⟩ := minDom y (ht ▸ hm)
  have h0 : c0 x = c0 y := le_antisymm (hx2 _) (hy2 _)
  exact hm_ext ht h0 (by rw [← hx1, ← hy1, h0])

theorem eq_of_pv {x y : HM A} (hx : tg x = pv) (hy : tg y = pv) (h : c0 x = c0 y) : x = y :=
  hm_ext (hx.trans hy.symm) h (by rw [← pvDom x hx, ← pvDom y hy, h])

/-- An element, from a tag and coordinates in its domain. -/
def mkH (t : HTag) (a b : A) (h : HDom t a b) : HM A :=
  ⟨(t, ![a, b]), (realize_hDom _ _).mpr h⟩

@[simp] theorem tg_mkH (t : HTag) (a b : A) (h : HDom t a b) : tg (mkH t a b h) = t := rfl
@[simp] theorem c0_mkH (t : HTag) (a b : A) (h : HDom t a b) : c0 (mkH t a b h) = a := rfl
@[simp] theorem c1_mkH (t : HTag) (a b : A) (h : HDom t a b) : c1 (mkH t a b h) = b := rfl

theorem exists_tag {m : A} (hm : ∀ z, m ≤ z) (t : HTag) (ht : t.isMin = true)
    (hpa : ∀ i j, t = pa i j → i ≠ j) : ∃ x : HM A, tg x = t := by
  cases t with
  | pa i j => exact ⟨mkH (pa i j) m m ⟨hpa i j rfl, rfl, hm⟩, rfl⟩
  | pv => simp [isMin] at ht
  | na => simp [isMin] at ht
  | p0 => exact ⟨mkH p0 m m ⟨rfl, hm⟩, rfl⟩
  | p1 => exact ⟨mkH p1 m m ⟨rfl, hm⟩, rfl⟩
  | sch => exact ⟨mkH sch m m ⟨rfl, hm⟩, rfl⟩
  | blk => exact ⟨mkH blk m m ⟨rfl, hm⟩, rfl⟩

theorem exists_blk {m : A} (hm : ∀ z, m ≤ z) : ∃ x : HM A, tg x = blk :=
  exists_tag hm blk rfl (by simp)

/-- **The interpreted structure is well-formed.** -/
theorem wf_HM [Finite A] [Nonempty A] : WF (HM A) := by
  obtain ⟨m, hm⟩ : ∃ m : A, ∀ z, m ≤ z := by
    obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
    exact ⟨m, hm⟩
  obtain ⟨eb, heb⟩ := exists_blk hm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hb : ∀ t, tg x = t → t = na → ∃ b, InBlk x b := fun t h1 h2 =>
      ⟨eb, (inBlk_iff _ _).mpr ⟨h1.trans h2, heb⟩⟩
    cases ht : tg x with
    | p0 =>
      refine ⟨0, (posn_iff x).mpr (by rw [ht]; rfl), fun j => ?_⟩
      fin_cases j <;> simp [Kind, posn_iff, sch_iff, ans_iff, patom_iff, inBlk_iff, blk_iff,
        eqp_iff, neqp_iff, ht, isPA]
    | p1 =>
      refine ⟨0, (posn_iff x).mpr (by rw [ht]; rfl), fun j => ?_⟩
      fin_cases j <;> simp [Kind, posn_iff, sch_iff, ans_iff, patom_iff, inBlk_iff, blk_iff,
        eqp_iff, neqp_iff, ht, isPA]
    | pv =>
      refine ⟨0, (posn_iff x).mpr (by rw [ht]; rfl), fun j => ?_⟩
      fin_cases j <;> simp [Kind, posn_iff, sch_iff, ans_iff, patom_iff, inBlk_iff, blk_iff,
        eqp_iff, neqp_iff, ht, isPA]
    | sch =>
      refine ⟨1, (sch_iff x).mpr ht, fun j => ?_⟩
      fin_cases j <;> simp [Kind, posn_iff, sch_iff, ans_iff, patom_iff, inBlk_iff, blk_iff,
        eqp_iff, neqp_iff, ht, isPA, isPos]
    | pa i j =>
      refine ⟨3, (patom_iff x).mpr (by rw [ht]; rfl), fun k => ?_⟩
      fin_cases k <;> simp [Kind, posn_iff, sch_iff, ans_iff, patom_iff, inBlk_iff, blk_iff,
        eqp_iff, neqp_iff, ht, isPA, isPos]
    | blk =>
      refine ⟨5, (blk_iff x).mpr ht, fun j => ?_⟩
      fin_cases j <;> simp [Kind, posn_iff, sch_iff, ans_iff, patom_iff, inBlk_iff, blk_iff,
        eqp_iff, neqp_iff, ht, isPA, isPos]
    | na =>
      refine ⟨4, hb na ht rfl, fun j => ?_⟩
      fin_cases j <;> simp [Kind, posn_iff, sch_iff, ans_iff, patom_iff, inBlk_iff, blk_iff,
        eqp_iff, neqp_iff, ht, isPA, isPos]
  · intro p q h
    rcases (le_iff p q).mp h with h | ⟨h1, h2, -⟩
    · exact ⟨(posn_iff p).mpr (lePre_pos h).1, (posn_iff q).mpr (lePre_pos h).2⟩
    · exact ⟨(posn_iff p).mpr (by rw [h1]; rfl), (posn_iff q).mpr (by rw [h2]; rfl)⟩
  · intro p hp
    rw [le_iff]
    rw [posn_iff] at hp
    cases ht : tg p <;> rw [ht] at hp <;> simp_all [isPos, lePre]
  · intro p q r h1 h2
    rw [le_iff] at h1 h2 ⊢
    rcases h1 with h1 | ⟨h1, h1', h1''⟩ <;> rcases h2 with h2 | ⟨h2, h2', h2''⟩
    · exact Or.inl (lePre_trans h1 h2)
    · exact Or.inl (by rw [h2']; rw [h2] at h1; exact h1)
    · rw [h1', lePre_pv] at h2; exact absurd h2 (by simp)
    · exact Or.inr ⟨h1, h2', le_trans h1'' h2''⟩
  · intro p q h1 h2
    rw [le_iff] at h1 h2
    rcases h1 with h1 | ⟨h1, h1', h1''⟩ <;> rcases h2 with h2 | ⟨h2, h2', h2''⟩
    · obtain ⟨he, hmin⟩ := lePre_antisymm h1 h2
      exact eq_of_isMin he hmin
    · rw [h2, h2', lePre_pv] at h1; exact absurd h1 (by simp)
    · rw [h1', lePre_pv] at h2; exact absurd h2 (by simp)
    · exact eq_of_pv h1 h1' (le_antisymm h1'' h2'')
  · intro p q hp hq
    rw [le_iff, le_iff]
    rw [posn_iff] at hp hq
    cases ht : tg p <;> cases ht' : tg q <;> rw [ht] at hp <;> rw [ht'] at hq <;>
      simp_all [isPos, lePre, le_total]
  · intro x p h
    exact absurd h (bit_iff x p)
  · intro x p h
    obtain ⟨h1, h2⟩ := (abit_iff x p).mp h
    exact ⟨(sch_iff x).mpr h1, (posn_iff p).mpr (by rw [h2]; rfl)⟩
  · intro x b h
    obtain ⟨h1, h2⟩ := (inBlk_iff x b).mp h
    refine ⟨(blk_iff b).mpr h2, fun c hc => ?_⟩
    obtain ⟨-, h3⟩ := (inBlk_iff x c).mp hc
    exact eq_of_isMin (h3.trans h2.symm) (by rw [h3]; rfl)
  · intro x s h
    obtain ⟨h1, h2⟩ := (hasArg_iff x s).mp h
    refine ⟨?_, (posn_iff s).mpr (by rcases h2 with h2 | h2 <;> rw [h2] <;> rfl)⟩
    rcases h1 with h1 | h1
    · exact Or.inl ((patom_iff x).mpr h1)
    · exact Or.inr (Or.inl ⟨eb, (inBlk_iff _ _).mpr ⟨h1, heb⟩⟩)
  · intro x s h
    obtain ⟨h1, h2, -⟩ := (argVar_iff x s).mp h
    exact (hasArg_iff x s).mpr ⟨Or.inr h1, h2⟩
  · intro x s p h
    rcases (argBit_iff x s p).mp h with h | h | h | h
    · obtain ⟨h1, h2, h3⟩ := paBit_spec h
      exact ⟨(hasArg_iff x s).mpr ⟨Or.inl h1, h2⟩,
        (posn_iff p).mpr (by rcases h3 with h3 | h3 <;> rw [h3] <;> rfl)⟩
    · exact ⟨(hasArg_iff x s).mpr ⟨Or.inr h.1, Or.inl h.2.1⟩,
        (posn_iff p).mpr (by rw [h.2.2.1]; rfl)⟩
    · exact ⟨(hasArg_iff x s).mpr ⟨Or.inr h.1, Or.inr h.2.1⟩,
        (posn_iff p).mpr (by rw [h.2.2.1]; rfl)⟩
    · exact ⟨(hasArg_iff x s).mpr ⟨Or.inr h.1, Or.inr h.2.1⟩,
        (posn_iff p).mpr (by rw [h.2.2.1]; rfl)⟩
  · intro x s t h1 h2
    obtain ⟨hx, hs⟩ := (hasArg_iff x s).mp h1
    refine (hasArg_iff x t).mpr ⟨hx, ?_⟩
    rcases (le_iff t s).mp h2 with h | ⟨-, h', -⟩
    · exact lePre_slot hs h
    · rcases hs with hs | hs <;> rw [hs] at h' <;> cases h'
  · intro x hx
    rcases hx with hx | hx
    · exact absurd hx (eqp_iff x)
    · exact absurd hx (neqp_iff x)

end WFH

/-! ### The query read off the interpreted structure -/

section ReadH

variable {A : Type} [Language.graph.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

open HTag

variable (A) in
/-- The least vertex. -/
noncomputable def hmin : A := (Finite.exists_min (id : A → A)).choose

theorem hmin_le (z : A) : hmin A ≤ z := (Finite.exists_min (id : A → A)).choose_spec z

variable (A) in
noncomputable def e0 : HM A := mkH p0 (hmin A) (hmin A) ⟨rfl, hmin_le⟩
variable (A) in
noncomputable def e1 : HM A := mkH p1 (hmin A) (hmin A) ⟨rfl, hmin_le⟩
variable (A) in
noncomputable def esch : HM A := mkH sch (hmin A) (hmin A) ⟨rfl, hmin_le⟩
noncomputable def epa (i j : Fin 3) (h : i ≠ j) : HM A :=
  mkH (pa i j) (hmin A) (hmin A) ⟨h, rfl, hmin_le⟩
noncomputable def epv (a : A) : HM A := mkH pv a a rfl
noncomputable def ena (u w : A) : HM A := mkH na u w trivial

instance : Finite (HM A) := RelFOInterpretation.mapRel_finite _ _

@[simp] theorem tg_e0 : tg (e0 A) = p0 := rfl
@[simp] theorem tg_e1 : tg (e1 A) = p1 := rfl
@[simp] theorem tg_esch : tg (esch A) = sch := rfl
@[simp] theorem tg_epa (i j : Fin 3) (h : i ≠ j) : tg (epa (A := A) i j h) = pa i j := rfl
@[simp] theorem tg_epv (a : A) : tg (epv a) = pv := rfl
@[simp] theorem c0_epv (a : A) : c0 (epv a) = a := rfl
@[simp] theorem tg_ena (u w : A) : tg (ena u w) = na := rfl
@[simp] theorem c0_ena (u w : A) : c0 (ena u w) = u := rfl
@[simp] theorem c1_ena (u w : A) : c1 (ena u w) = w := rfl

theorem e0_ne_e1 : e0 A ≠ e1 A := fun h => by
  have := congrArg tg h
  simp at this

theorem eq_e0 {x : HM A} (h : tg x = p0) : x = e0 A := eq_of_isMin (by rw [h]; rfl) (by rw [h]; rfl)
theorem eq_e1 {x : HM A} (h : tg x = p1) : x = e1 A := eq_of_isMin (by rw [h]; rfl) (by rw [h]; rfl)

theorem le_e0 {q : HM A} (h : Le q (e0 A)) : q = e0 A := by
  rcases (le_iff q _).mp h with h | ⟨-, h', -⟩
  · apply eq_e0
    have := lePre_slot (Or.inl rfl) h
    rcases this with h1 | h1
    · exact h1
    · rw [h1, tg_e0] at h; simp [lePre] at h
  · simp at h'

theorem rank_e0 : rank (e0 A) = 0 := by
  unfold rank bitRank
  rw [Set.ncard_eq_zero]
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun _ hq hne => hne (le_e0 hq)

theorem rank_e1 : rank (e1 A) = 1 := by
  unfold rank bitRank
  have : {q : HM A | Posn q ∧ Le q (e1 A) ∧ q ≠ e1 A} = {e0 A} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, hq, hne⟩
      rcases (le_iff q _).mp hq with h | ⟨-, h', -⟩
      · rw [tg_e1] at h
        rcases lePre_slot (Or.inr rfl) h with h1 | h1
        · exact eq_e0 h1
        · exact absurd (eq_e1 h1) hne
      · simp at h'
    · rintro rfl
      exact ⟨(posn_iff _).mpr rfl, (le_iff _ _).mpr (Or.inl rfl), e0_ne_e1⟩
  rw [this, Set.ncard_singleton]

theorem two_le_NP : 2 ≤ NP (HM A) := by
  have hw := wf_HM (A := A)
  obtain ⟨k, hk⟩ := (posn_iff_penum hw (e1 A)).mp ((posn_iff _).mpr rfl)
  have := rank_penum hw k
  rw [← hk, rank_e1] at this
  omega

theorem penum0 : penum wf_HM ⟨0, by have := two_le_NP (A := A); omega⟩ = e0 A := by
  have hw := wf_HM (A := A)
  obtain ⟨k, hk⟩ := (posn_iff_penum hw (e0 A)).mp ((posn_iff _).mpr rfl)
  have := rank_penum hw k
  rw [← hk, rank_e0] at this
  rw [hk]
  congr 1
  exact Fin.ext (by simp [this])

theorem penum1 : penum wf_HM ⟨1, by have := two_le_NP (A := A); omega⟩ = e1 A := by
  have hw := wf_HM (A := A)
  obtain ⟨k, hk⟩ := (posn_iff_penum hw (e1 A)).mp ((posn_iff _).mpr rfl)
  have := rank_penum hw k
  rw [← hk, rank_e1] at this
  rw [hk]
  congr 1
  exact Fin.ext (by simp [this])

theorem name_H (x : HM A) : name x = 0 := by
  unfold name numOf
  rw [binNum_congr (b' := fun _ => False) (fun p => iff_false_intro (bit_iff x p)), binNum_bot]

/-- The constants of the triangle. -/
noncomputable def cst (i : Fin 3) : ℕ :=
  numOf (fun p : HM A => (tg p = p0 ∧ i.val.testBit 0 = true) ∨ (tg p = p1 ∧ i.val.testBit 1 = true))

theorem cst_inj {i j : Fin 3} (h : cst (A := A) i = cst (A := A) j) : i = j := by
  have hw := wf_HM (A := A)
  have h' := (numOf_eq_iff hw _ _).mp h
  have h0 := h' (e0 A) ((posn_iff _).mpr rfl)
  have h1 := h' (e1 A) ((posn_iff _).mpr rfl)
  have h0' : i.val.testBit 0 = j.val.testBit 0 := by simpa using h0
  have h1' : i.val.testBit 1 = j.val.testBit 1 := by simpa using h1
  revert h0' h1'
  fin_cases i <;> fin_cases j <;> decide

/-- The variable of a vertex. -/
noncomputable def vn (u : A) : ℕ := numOf (fun p : HM A => tg p = pv ∧ c0 p = u)

theorem vn_inj {u w : A} (h : vn u = vn w) : u = w := by
  have hw := wf_HM (A := A)
  have h' := (numOf_eq_iff hw _ _).mp h (epv u) ((posn_iff _).mpr rfl)
  simp at h'
  exact h'

theorem testBit_two (n : ℕ) : Nat.testBit 2 n = true ↔ n = 1 := by
  rcases n with _ | _ | n <;> simp [Nat.testBit_add_one, Nat.testBit_zero]

theorem arity_H {x : HM A} (hx : tg x = sch) : arity x = 2 := by
  have hw := wf_HM (A := A)
  unfold arity
  refine numOf_eq_of_testBit hw _ _ ?_ fun k => ?_
  · calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ NP (HM A) := Nat.pow_le_pow_right (by norm_num) two_le_NP
  · rw [abit_iff, testBit_two]
    simp only [hx, true_and]
    constructor
    · intro hk
      have := congrArg Fin.val (penum_injective hw ((eq_e1 hk).trans penum1.symm))
      simp at this
      omega
    · intro hk
      have : k = ⟨1, by have := two_le_NP (A := A); omega⟩ := Fin.ext (by simp [hk])
      rw [this, penum1]
      rfl

theorem hasArg_atom {x : HM A} (hx : (tg x).isPA = true ∨ tg x = na) (s : HM A) :
    HasArg x s ↔ s = e0 A ∨ s = e1 A := by
  rw [hasArg_iff]
  constructor
  · rintro ⟨-, h | h⟩
    · exact Or.inl (eq_e0 h)
    · exact Or.inr (eq_e1 h)
  · rintro (rfl | rfl)
    · exact ⟨hx, Or.inl rfl⟩
    · exact ⟨hx, Or.inr rfl⟩

theorem atomAt_H {x : HM A} (hx : (tg x).isPA = true ∨ tg x = na) :
    atomAt x = ⟨0, [occTerm x (e0 A), occTerm x (e1 A)]⟩ := by
  have hw := wf_HM (A := A)
  have hn : nargs x = 2 := by
    unfold nargs
    have : {s : HM A | Posn s ∧ HasArg x s} = {e0 A, e1 A} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [hasArg_atom hx]
      constructor
      · exact fun h => h.2
      · rintro (rfl | rfl)
        · exact ⟨(posn_iff _).mpr rfl, Or.inl rfl⟩
        · exact ⟨(posn_iff _).mpr rfl, Or.inr rfl⟩
    rw [this, Set.ncard_pair e0_ne_e1]
  have h2 := two_le_NP (A := A)
  have ht0 : termAt x 0 = occTerm x (e0 A) := by
    rw [← penum0 (A := A)]
    exact termAt_penum hw x ⟨0, by omega⟩
  have ht1 : termAt x 1 = occTerm x (e1 A) := by
    rw [← penum1 (A := A)]
    exact termAt_penum hw x ⟨1, by omega⟩
  simp only [atomAt, hn, name_H]
  simp [List.range_succ, ht0, ht1]

/-- The atoms `E(cᵢ, cⱼ)`. -/
noncomputable def KAt (i j : Fin 3) : Problem.Atom :=
  ⟨0, [.const (cst (A := A) i), .const (cst (A := A) j)]⟩

/-- The atom of the pair `(u, w)`. -/
noncomputable def edgeAtom (u w : A) : Problem.Atom :=
  open Classical in
  if GAdj u w then ⟨0, [.var (vn u), .var (vn w)]⟩ else KAt (A := A) 0 1

theorem atomAt_pa {x : HM A} {i j : Fin 3} (hx : tg x = pa i j) : atomAt x = KAt (A := A) i j := by
  rw [atomAt_H (Or.inl (by rw [hx]; rfl)), KAt]
  have hv : ∀ s, ¬ ArgVar x s := fun s h => by
    have := ((argVar_iff x s).mp h).1
    rw [hx] at this
    cases this
  rw [(occTerm_eq_const _ _ _).mpr ⟨hv _, rfl⟩, (occTerm_eq_const _ _ _).mpr ⟨hv _, rfl⟩]
  have h0 : numOf (ArgBit x (e0 A)) = cst (A := A) i := by
    unfold cst
    refine binNum_congr fun p => ?_
    rw [argBit_iff, hx]
    cases hp : tg p <;> simp [paBit]
  have h1 : numOf (ArgBit x (e1 A)) = cst (A := A) j := by
    unfold cst
    refine binNum_congr fun p => ?_
    rw [argBit_iff, hx]
    cases hp : tg p <;> simp [paBit]
  rw [h0, h1]

theorem atomAt_na {x : HM A} (hx : tg x = na) : atomAt x = edgeAtom (c0 x) (c1 x) := by
  classical
  rw [atomAt_H (Or.inr hx), edgeAtom]
  by_cases hadj : GAdj (c0 x) (c1 x)
  · simp only [hadj, ite_true]
    have hv0 : ArgVar x (e0 A) := (argVar_iff _ _).mpr ⟨hx, Or.inl rfl, hadj⟩
    have hv1 : ArgVar x (e1 A) := (argVar_iff _ _).mpr ⟨hx, Or.inr rfl, hadj⟩
    rw [(occTerm_eq_var _ _ _).mpr ⟨hv0, rfl⟩, (occTerm_eq_var _ _ _).mpr ⟨hv1, rfl⟩]
    have h0 : numOf (ArgBit x (e0 A)) = vn (c0 x) := by
      unfold vn
      refine binNum_congr fun p => ?_
      rw [argBit_iff, hx]
      simp [paBit, hadj, and_comm]
    have h1 : numOf (ArgBit x (e1 A)) = vn (c1 x) := by
      unfold vn
      refine binNum_congr fun p => ?_
      rw [argBit_iff, hx]
      simp [paBit, hadj, and_comm]
    rw [h0, h1]
  · simp only [hadj, ite_false, KAt]
    have hv : ∀ s, ¬ ArgVar x s := fun s h => hadj ((argVar_iff x s).mp h).2.2
    rw [(occTerm_eq_const _ _ _).mpr ⟨hv _, rfl⟩, (occTerm_eq_const _ _ _).mpr ⟨hv _, rfl⟩]
    have h0 : numOf (ArgBit x (e0 A)) = cst (A := A) 0 := by
      unfold cst
      refine binNum_congr fun p => ?_
      rw [argBit_iff, hx]
      simp [paBit, hadj]
    have h1 : numOf (ArgBit x (e1 A)) = cst (A := A) 1 := by
      unfold cst
      refine binNum_congr fun p => ?_
      rw [argBit_iff, hx]
      cases hp : tg p <;> simp [paBit, hadj, Nat.testBit_add_one]
    rw [h0, h1]

end ReadH

/-! ### Satisfiable iff not 3-colorable -/

section Correct

variable {A : Type} [Language.graph.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

open HTag

theorem schema_H (p : ℕ × ℕ) : p ∈ (Spec.read (HM A)).schema ↔ p = (0, 2) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [name_H, arity_H ((sch_iff x).mp hx)]
  · rintro rfl
    exact ⟨esch A, (sch_iff _).mpr rfl, by rw [name_H, arity_H rfl]⟩

theorem posAtoms_H (a : Problem.Atom) :
    a ∈ (Spec.read (HM A)).posAtoms ↔ ∃ i j, i ≠ j ∧ a = KAt (A := A) i j := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hpa := (patom_iff x).mp hx
    have hd := dom_of x
    cases ht : tg x with
    | pa i j =>
      rw [ht] at hd
      exact ⟨i, j, hd.1, atomAt_pa ht⟩
    | _ => rw [ht] at hpa; simp [isPA] at hpa
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨epa i j hij, (patom_iff _).mpr rfl, (atomAt_pa rfl).symm⟩

/-- The negated conjunction. -/
def EB (A : Type) [Language.graph.Structure A] [LinearOrder A] [Finite A] [Nonempty A] :
    Set Problem.Atom := {a | ∃ u w : A, a = edgeAtom u w}

theorem negConj_H (B : Set Problem.Atom) : B ∈ (Spec.read (HM A)).negConj ↔ B = EB A := by
  have hB : ∀ b : HM A, Blk b → blkAtoms b = EB A := by
    intro b hb
    ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨c0 x, c1 x, atomAt_na ((inBlk_iff x b).mp hx).1⟩
    · rintro ⟨u, w, rfl⟩
      exact ⟨ena u w, (inBlk_iff _ _).mpr ⟨rfl, (blk_iff b).mp hb⟩, (atomAt_na (x := ena u w) rfl).symm⟩
  rw [read_negConj]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact hB b hb
  · rintro rfl
    obtain ⟨b, hb⟩ := exists_blk (A := A) (hmin_le)
    exact ⟨b, (blk_iff b).mpr hb, (hB b ((blk_iff b).mpr hb)).symm⟩

theorem not_posVar_H (v : ℕ) : ¬ (Spec.read (HM A)).PosVar v := by
  rintro (⟨a, ha, hv⟩ | ⟨e, ⟨x, hx, -⟩, -⟩)
  · obtain ⟨i, j, -, rfl⟩ := (posAtoms_H a).mp ha
    simp [KAt] at hv
  · exact eqp_iff x hx

theorem edgeAtom_args (u w : A) : (edgeAtom u w).pred = 0 ∧ (edgeAtom u w).args.length = 2 := by
  classical
  unfold edgeAtom
  split_ifs <;> simp [KAt]

theorem wellFormed_H : (Spec.read (HM A)).WellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [(schema_H p).mp hp]
    norm_num
  · intro p hp p' hp' _
    rw [(schema_H p).mp hp, (schema_H p').mp hp']
  · intro a ha
    obtain ⟨i, j, -, rfl⟩ := (posAtoms_H a).mp ha
    exact (schema_H _).mpr (by simp [KAt])
  · intro B hB a ha
    rw [(negConj_H B).mp hB] at ha
    obtain ⟨u, w, rfl⟩ := ha
    obtain ⟨h1, h2⟩ := edgeAtom_args u w
    exact (schema_H _).mpr (by rw [h1, h2])
  · exact ⟨_, (posAtoms_H _).mpr ⟨0, 1, by decide, rfl⟩⟩
  · rintro v ⟨x, hx, -⟩
    exact absurd hx (ans_iff x)
  · rintro e ⟨x, hx, -⟩
    exact absurd hx (neqp_iff x)
  · intro B hB
    rw [(negConj_H B).mp hB]
    exact ⟨_, hmin A, hmin A, rfl⟩

/-- The facts `E(cᵢ, cⱼ)`. -/
noncomputable def KF (i j : Fin 3) : Problem.Fact := ⟨0, [cst (A := A) i, cst (A := A) j]⟩

theorem eval_KAt (h : ℕ → ℕ) (i j : Fin 3) : (KAt (A := A) i j).eval h = KF (A := A) i j := by
  simp [KAt, KF, Problem.Atom.eval, Problem.Term.eval]

/-- **The reduction is correct.** -/
theorem isYes_H_iff : (Spec.read (HM A)).IsYes ↔ ¬ ThreeColorable A := by
  classical
  constructor
  · rintro ⟨-, D, -, h, h1, -, -, h4⟩ ⟨col, hcol⟩
    apply h4 (EB A) ((negConj_H _).mpr rfl)
    let g : ℕ → ℕ := fun z => if hz : ∃ u : A, vn u = z then cst (A := A) (col hz.choose) else 0
    have hg : ∀ u, g (vn u) = cst (A := A) (col u) := by
      intro u
      have hz : ∃ u' : A, vn u' = vn u := ⟨u, rfl⟩
      simp only [g, dif_T hz]
      rw [vn_inj hz.choose_spec]
    refine ⟨g, fun v hv => absurd hv (not_posVar_H v), ?_⟩
    rintro a ⟨u, w, rfl⟩
    unfold edgeAtom
    split_ifs with hadj
    · have hm := h1 _ ((posAtoms_H _).mpr ⟨col u, col w, hcol u w hadj, rfl⟩)
      rw [eval_KAt] at hm
      convert hm using 1
      simp [Problem.Atom.eval, Problem.Term.eval, KF, hg]
    · have hm := h1 _ ((posAtoms_H _).mpr ⟨0, 1, by decide, rfl⟩)
      rw [eval_KAt] at hm
      rw [eval_KAt]
      exact hm
  · intro hcol
    let D : Finset Problem.Fact :=
      (Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1 ≠ p.2)).image
        (fun p => KF (A := A) p.1 p.2)
    have hD : ∀ f, f ∈ D ↔ ∃ i j, i ≠ j ∧ f = KF (A := A) i j := by
      intro f
      simp only [D, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
      constructor
      · rintro ⟨i, j, hij, rfl⟩
        exact ⟨i, j, hij, rfl⟩
      · rintro ⟨i, j, hij, rfl⟩
        exact ⟨i, j, hij, rfl⟩
    refine ⟨wellFormed_H, D, ⟨⟨KF 0 1, (hD _).mpr ⟨0, 1, by decide, rfl⟩⟩, ?_⟩, fun _ => 0,
      ?_, ?_, ?_, ?_⟩
    · intro f hf
      obtain ⟨i, j, -, rfl⟩ := (hD f).mp hf
      exact (schema_H _).mpr (by simp [KF])
    · intro a ha
      obtain ⟨i, j, hij, rfl⟩ := (posAtoms_H a).mp ha
      rw [eval_KAt]
      exact (hD _).mpr ⟨i, j, hij, rfl⟩
    · rintro e ⟨x, hx, -⟩
      exact absurd hx (eqp_iff x)
    · rintro e ⟨x, hx, -⟩
      exact absurd hx (neqp_iff x)
    · intro B hB
      rw [(negConj_H B).mp hB]
      rintro ⟨g, -, hg⟩
      apply hcol
      let col : A → Fin 3 := fun u =>
        if g (vn u) = cst (A := A) 1 then 1 else if g (vn u) = cst (A := A) 2 then 2 else 0
      have hcolv : ∀ u (i : Fin 3), g (vn u) = cst (A := A) i → col u = i := by
        intro u i hi
        simp only [col, hi]
        fin_cases i
        · have h1 : cst (A := A) 0 ≠ cst (A := A) 1 := fun h => by
            have := cst_inj h; simp at this
          have h2 : cst (A := A) 0 ≠ cst (A := A) 2 := fun h => by
            have := cst_inj h; simp at this
          simp [h1, h2]
        · simp
        · have h1 : cst (A := A) 2 ≠ cst (A := A) 1 := fun h => by
            have := cst_inj h; simp at this
          simp [h1]
      refine ⟨col, fun u w hadj => ?_⟩
      have hm := hg (edgeAtom u w) ⟨u, w, rfl⟩
      have hadj' : GAdj u w := hadj
      unfold edgeAtom at hm
      simp only [hadj', ite_true] at hm
      obtain ⟨i, j, hij, he⟩ := (hD _).mp hm
      simp only [Problem.Atom.eval, Problem.Term.eval, KF, List.map_cons, List.map_nil,
        Problem.Fact.mk.injEq, List.cons.injEq, and_true, true_and] at he
      rw [hcolv u i he.1, hcolv w j he.2]
      exact hij

end Correct

end CcqProof
