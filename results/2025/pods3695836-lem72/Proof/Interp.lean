import Spec
import DescriptiveComplexity.OrderWalk
import DescriptiveComplexity.Problems.Reachability

/-!
# The first-order interpretation of the reduction

From a (linearly ordered) graph `A` with marked sources and targets, we build the encoded
database of Appendix J for the bipartite graph `Proof.Mr` (left side `{σ} ∪ A`, right side
`A ∪ {τ}`). The universe is `GT K × A²`:

* constants: `lc` at `(x, x)` is the left copy of `x`, `rc` at `(x, x)` its right copy; `sig`,
  `tau`, `ba`, `bb` at `(m, m)` (`m` the least element) are `σ`, `τ`, `⊥A`, `⊥B`;
* `R`-tuples: `fe` at `(x, y)` (edge or `x = y`), `fs` at `(x, x)` (`x` a source), `ft` at
  `(x, x)` (`x` a target), `fb` at `(m, m)` (the fact `R(⊥A, ⊥B, s)`);
* target entries: `xv` at `(x, x)` and `xs` at `(m, m)` carry `t`, `xb` at `(m, m)` carries `s`;
* positions: `pos i` at `(m, m)`, for `i < K`.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec

/-- The tags of the interpretation. -/
inductive GT (K : ℕ)
  | lc | rc | sig | tau | ba | bb | fe | fs | ft | fb | xv | xs | xb
  | pos (i : Fin K)
  deriving DecidableEq, Fintype

instance (K : ℕ) : Nonempty (GT K) := ⟨GT.lc⟩

/-- The input vocabulary, with the order. -/
abbrev Lo : Language := Language.stGraph.sum Language.order

section Builders

variable {α β : Type}

/-- Equality of two variables. -/
noncomputable def eqB (x y : α) : Lo.Formula α := Term.equal (Term.var x) (Term.var y)

/-- An edge. -/
noncomputable def edgeB (x y : α) : Lo.Formula α :=
  Relations.formula₂ sgEdgeO (Term.var x) (Term.var y)

/-- A source. -/
noncomputable def srcB (x : α) : Lo.Formula α := Relations.formula₁ sgSourceO (Term.var x)

/-- A target. -/
noncomputable def tgB (x : α) : Lo.Formula α := Relations.formula₁ sgTargetO (Term.var x)

/-- Both coordinates of argument `i` are the least element. -/
noncomputable def lowB (i : β) : Lo.Formula (β × Fin 2) :=
  minF (L := Language.stGraph) (i, 0) ⊓ minF (L := Language.stGraph) (i, 1)

/-- Both coordinates of argument `i` are equal to the variable `y`. -/
noncomputable def onB (i : β) (y : β × Fin 2) : Lo.Formula (β × Fin 2) :=
  eqB (i, 0) y ⊓ eqB (i, 1) y

/-- A guarded formula. -/
noncomputable def gd (c : Prop) [Decidable c] (φ : Lo.Formula α) : Lo.Formula α :=
  if c then φ else ⊥

variable (K : ℕ)

/-- Defining formula of `rtup` at argument `i`. -/
noncomputable def rtupF (g : GT K) (i : β) : Lo.Formula (β × Fin 2) :=
  gd (g = .fe) (edgeB (i, 0) (i, 1) ⊔ eqB (i, 0) (i, 1)) ⊔
    (gd (g = .fs) (eqB (i, 0) (i, 1) ⊓ srcB (i, 0)) ⊔
    (gd (g = .ft) (eqB (i, 0) (i, 1) ⊓ tgB (i, 0)) ⊔
    gd (g = .fb) (lowB i)))

/-- Defining formula of `tgt` at argument `i`. -/
noncomputable def tgtF (g : GT K) (i : β) : Lo.Formula (β × Fin 2) :=
  gd (g = .xv) (eqB (i, 0) (i, 1)) ⊔ (gd (g = .xs) (lowB i) ⊔ gd (g = .xb) (lowB i))

open Classical in
/-- Defining formula of `posn` at argument `i`. -/
noncomputable def posnF (g : GT K) (i : β) : Lo.Formula (β × Fin 2) :=
  gd (∃ j, g = .pos j) (lowB i)

/-- The order of the position tags. -/
def TagLe (g g' : GT K) : Prop := ∃ i j, g = .pos i ∧ g' = .pos j ∧ i ≤ j

open Classical in
/-- Defining formula of `le`. -/
noncomputable def leFm (g g' : GT K) : Lo.Formula (Fin 2 × Fin 2) :=
  gd (TagLe K g g') (lowB 0 ⊓ lowB 1)

/-- Defining formula of `rfact`. -/
noncomputable def rfactF (g0 g1 g2 : GT K) : Lo.Formula (Fin 3 × Fin 2) :=
  gd (g0 = .fe ∧ g1 = .lc ∧ g2 = .rc)
      ((edgeB (0, 0) (0, 1) ⊔ eqB (0, 0) (0, 1)) ⊓ onB 1 (0, 0) ⊓ onB 2 (0, 1)) ⊔
    (gd (g0 = .fs ∧ g1 = .sig ∧ g2 = .rc)
      (eqB (0, 0) (0, 1) ⊓ srcB (0, 0) ⊓ lowB 1 ⊓ onB 2 (0, 0)) ⊔
    (gd (g0 = .ft ∧ g1 = .lc ∧ g2 = .tau)
      (eqB (0, 0) (0, 1) ⊓ tgB (0, 0) ⊓ onB 1 (0, 0) ⊓ lowB 2) ⊔
    gd (g0 = .fb ∧ g1 = .ba ∧ g2 = .bb) (lowB 0 ⊓ lowB 1 ⊓ lowB 2)))

/-- Defining formula of `s1` and `s2` (arguments: `b`, then `a`). -/
noncomputable def sF (gb ga : GT K) : Lo.Formula (Fin 2 × Fin 2) :=
  gd (ga = .lc ∧ gb = .rc)
      (eqB (1, 0) (1, 1) ⊓ eqB (0, 0) (0, 1) ⊓ (edgeB (1, 0) (0, 0) ⊔ eqB (1, 0) (0, 0))) ⊔
    (gd (ga = .sig ∧ gb = .rc) (lowB 1 ⊓ eqB (0, 0) (0, 1) ⊓ srcB (0, 0)) ⊔
    (gd (ga = .lc ∧ gb = .tau) (eqB (1, 0) (1, 1) ⊓ lowB 0 ⊓ tgB (1, 0)) ⊔
    gd (ga = .ba ∧ gb = .bb) (lowB 1 ⊓ lowB 0)))

/-- Defining formula of `num`/`den`, for the digits `val`. -/
noncomputable def numF (val : GT K → ℕ) (g0 g1 : GT K) : Lo.Formula (Fin 2 × Fin 2) :=
  match g1 with
  | .pos i => gd ((val g0).testBit i) (lowB 1 ⊓ (rtupF K g0 (0 : Fin 2) ⊔ tgtF K g0 (0 : Fin 2)))
  | _ => ⊥

end Builders

/-- The value carried by an element of tag `g`. -/
def valR {K : ℕ} (s t : ℚ≥0) (g : GT K) : ℚ≥0 := if g = .fb ∨ g = .xb then s else t

/-- The interpretation. -/
noncomputable def interp (K : ℕ) (s t : ℚ≥0) :
    FOInterpretation Lo Language.glbCqa (GT K) 2 where
  relFormula {n} R :=
    match n, R with
    | _, .rfact => fun g => rfactF K (g 0) (g 1) (g 2)
    | _, .s1 => fun g => sF K (g 0) (g 1)
    | _, .s2 => fun g => sF K (g 0) (g 1)
    | _, .rtup => fun g => rtupF K (g 0) (0 : Fin 1)
    | _, .tgt => fun g => tgtF K (g 0) (0 : Fin 1)
    | _, .posn => fun g => posnF K (g 0) (0 : Fin 1)
    | _, .le => fun g => leFm K (g 0) (g 1)
    | _, .num => fun g => numF K (fun g => (valR s t g).num) (g 0) (g 1)
    | _, .den => fun g => numF K (fun g => (valR s t g).den) (g 0) (g 1)

/-! ## Semantics -/

section Sem

variable {A : Type} [Language.stGraph.Structure A] [LinearOrder A] {K : ℕ}

/-- Both coordinates are the least element. -/
def Low (w : Fin 2 → A) : Prop := (∀ a, w 0 ≤ a) ∧ ∀ a, w 1 ≤ a

/-- Both coordinates are `x`. -/
def On (w : Fin 2 → A) (x : A) : Prop := w 0 = x ∧ w 1 = x

def RtupS (g : GT K) (w : Fin 2 → A) : Prop :=
  (g = .fe ∧ (SGEdge (w 0) (w 1) ∨ w 0 = w 1)) ∨ ((g = .fs ∧ w 0 = w 1 ∧ SGSource (w 0)) ∨
    ((g = .ft ∧ w 0 = w 1 ∧ SGTarget (w 0)) ∨ (g = .fb ∧ Low w)))

def TgtS (g : GT K) (w : Fin 2 → A) : Prop :=
  (g = .xv ∧ w 0 = w 1) ∨ ((g = .xs ∧ Low w) ∨ (g = .xb ∧ Low w))

def PosnS (g : GT K) (w : Fin 2 → A) : Prop := (∃ j, g = .pos j) ∧ Low w

def RfactS (g0 : GT K) (w0 : Fin 2 → A) (g1 : GT K) (w1 : Fin 2 → A) (g2 : GT K)
    (w2 : Fin 2 → A) : Prop :=
  ((g0 = .fe ∧ g1 = .lc ∧ g2 = .rc) ∧
      (((SGEdge (w0 0) (w0 1) ∨ w0 0 = w0 1) ∧ On w1 (w0 0)) ∧ On w2 (w0 1))) ∨
    (((g0 = .fs ∧ g1 = .sig ∧ g2 = .rc) ∧
      (((w0 0 = w0 1 ∧ SGSource (w0 0)) ∧ Low w1) ∧ On w2 (w0 0))) ∨
    (((g0 = .ft ∧ g1 = .lc ∧ g2 = .tau) ∧
      (((w0 0 = w0 1 ∧ SGTarget (w0 0)) ∧ On w1 (w0 0)) ∧ Low w2)) ∨
    ((g0 = .fb ∧ g1 = .ba ∧ g2 = .bb) ∧ ((Low w0 ∧ Low w1) ∧ Low w2))))

def SS (gb : GT K) (wb : Fin 2 → A) (ga : GT K) (wa : Fin 2 → A) : Prop :=
  ((ga = .lc ∧ gb = .rc) ∧
      ((wa 0 = wa 1 ∧ wb 0 = wb 1) ∧ (SGEdge (wa 0) (wb 0) ∨ wa 0 = wb 0))) ∨
    (((ga = .sig ∧ gb = .rc) ∧ ((Low wa ∧ wb 0 = wb 1) ∧ SGSource (wb 0))) ∨
    (((ga = .lc ∧ gb = .tau) ∧ ((wa 0 = wa 1 ∧ Low wb) ∧ SGTarget (wa 0))) ∨
    ((ga = .ba ∧ gb = .bb) ∧ (Low wa ∧ Low wb))))

def NumS (val : GT K → ℕ) (g0 : GT K) (w0 : Fin 2 → A) (g1 : GT K) (w1 : Fin 2 → A) : Prop :=
  ∃ i, g1 = .pos i ∧ (val g0).testBit i ∧ Low w1 ∧ (RtupS g0 w0 ∨ TgtS g0 w0)

variable {α β : Type} {v : α → A}

@[simp] theorem realize_gd {c : Prop} [Decidable c] {φ : Lo.Formula α} :
    (gd c φ).Realize v ↔ c ∧ φ.Realize v := by
  unfold gd; split_ifs with h <;> simp [h]

@[simp] theorem realize_eqB (x y : α) : (eqB x y).Realize v ↔ v x = v y := by
  simp [eqB]

@[simp] theorem realize_edgeB (x y : α) : (edgeB x y).Realize v ↔ SGEdge (v x) (v y) := by
  rw [edgeB, Formula.realize_rel₂]; exact Iff.rfl

@[simp] theorem realize_srcB (x : α) : (srcB x).Realize v ↔ SGSource (v x) := by
  rw [srcB, Formula.realize_rel₁]; exact Iff.rfl

@[simp] theorem realize_tgB (x : α) : (tgB x).Realize v ↔ SGTarget (v x) := by
  rw [tgB, Formula.realize_rel₁]; exact Iff.rfl

@[simp] theorem realize_lowB {u : β × Fin 2 → A} (i : β) :
    (lowB i).Realize u ↔ Low fun j => u (i, j) := by
  simp [lowB, Low]

@[simp] theorem realize_onB {u : β × Fin 2 → A} (i : β) (y : β × Fin 2) :
    (onB i y).Realize u ↔ On (fun j => u (i, j)) (u y) := by
  simp [onB, On]

theorem realize_rtupF {u : β × Fin 2 → A} (g : GT K) (i : β) :
    (rtupF K g i).Realize u ↔ RtupS g fun j => u (i, j) := by
  simp only [rtupF, RtupS, Formula.realize_sup, Formula.realize_inf, realize_gd, realize_eqB,
    realize_edgeB, realize_srcB, realize_tgB, realize_lowB]

theorem realize_tgtF {u : β × Fin 2 → A} (g : GT K) (i : β) :
    (tgtF K g i).Realize u ↔ TgtS g fun j => u (i, j) := by
  simp only [tgtF, TgtS, Formula.realize_sup, realize_gd, realize_eqB, realize_lowB]

theorem realize_posnF {u : β × Fin 2 → A} (g : GT K) (i : β) :
    (posnF K g i).Realize u ↔ PosnS g fun j => u (i, j) := by
  simp only [posnF, PosnS, realize_gd, realize_lowB]

theorem realize_leFm {u : Fin 2 × Fin 2 → A} (g g' : GT K) :
    (leFm K g g').Realize u ↔ TagLe K g g' ∧ Low (fun j => u (0, j)) ∧ Low fun j => u (1, j) := by
  simp only [leFm, realize_gd, Formula.realize_inf, realize_lowB]

theorem realize_rfactF {u : Fin 3 × Fin 2 → A} (g0 g1 g2 : GT K) :
    (rfactF K g0 g1 g2).Realize u ↔
      RfactS g0 (fun j => u (0, j)) g1 (fun j => u (1, j)) g2 (fun j => u (2, j)) := by
  simp only [rfactF, RfactS, Formula.realize_sup, Formula.realize_inf, realize_gd, realize_eqB,
    realize_edgeB, realize_srcB, realize_tgB, realize_lowB, realize_onB]

theorem realize_sF {u : Fin 2 × Fin 2 → A} (gb ga : GT K) :
    (sF K gb ga).Realize u ↔ SS gb (fun j => u (0, j)) ga (fun j => u (1, j)) := by
  simp only [sF, SS, Formula.realize_sup, Formula.realize_inf, realize_gd, realize_eqB,
    realize_edgeB, realize_srcB, realize_tgB, realize_lowB]

theorem realize_numF {u : Fin 2 × Fin 2 → A} (val : GT K → ℕ) (g0 g1 : GT K) :
    (numF K val g0 g1).Realize u ↔ NumS val g0 (fun j => u (0, j)) g1 (fun j => u (1, j)) := by
  cases g1 with
  | pos i =>
    simp only [numF, NumS, realize_gd, Formula.realize_inf, Formula.realize_sup, realize_lowB,
      realize_rtupF, realize_tgtF]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨i, rfl, h1, h2, h3⟩
    · rintro ⟨j, hj, h1, h2, h3⟩
      cases hj
      exact ⟨h1, h2, h3⟩
  | _ => simp [numF, NumS]

end Sem

/-! ## The relations of the interpreted structure -/

section Map

variable {A : Type} [Language.stGraph.Structure A] [LinearOrder A] {K : ℕ} {s t : ℚ≥0}

/-- The interpreted universe. -/
abbrev MA (K : ℕ) (s t : ℚ≥0) (A : Type) : Type := (interp K s t).Map A

variable (x y z : MA K s t A)

theorem rfact_iff : GQRfact x y z ↔ RfactS x.1 x.2 y.1 y.2 z.1 z.2 :=
  realize_rfactF (K := K) _ _ _

theorem s1_iff : GQS1 x y ↔ SS x.1 x.2 y.1 y.2 := realize_sF (K := K) _ _

theorem s2_iff : GQS2 x y ↔ SS x.1 x.2 y.1 y.2 := realize_sF (K := K) _ _

theorem rtup_iff : GQRtup x ↔ RtupS x.1 x.2 := realize_rtupF (K := K) _ _

theorem tgt_iff : GQTgt x ↔ TgtS x.1 x.2 := realize_tgtF (K := K) _ _

theorem posn_iff : GQPosn x ↔ PosnS x.1 x.2 := realize_posnF (K := K) _ _

theorem le_iff : GQLe x y ↔ TagLe K x.1 y.1 ∧ Low x.2 ∧ Low y.2 := realize_leFm (K := K) _ _

theorem num_iff : GQNum x y ↔ NumS (fun g => (valR s t g).num) x.1 x.2 y.1 y.2 :=
  realize_numF (K := K) (fun g => (valR s t g).num) x.1 y.1

theorem den_iff : GQDen x y ↔ NumS (fun g => (valR s t g).den) x.1 x.2 y.1 y.2 :=
  realize_numF (K := K) (fun g => (valR s t g).den) x.1 y.1

end Map

end Proof
