import Proof.StructMore
import DescriptiveComplexity.Exponential.Classes
import DescriptiveComplexity.Syntax

/-!
# Membership: the expansion and its vocabulary

The complement of the problem is NP read over an exponential expansion. The points of the
expansion are binary relations on the instance, of three kinds (`Proof.XT`):

* `s`: a singleton `{(u, u)}`, standing for the element `u`;
* `v`: a function from the factor blocks (query and positive blocks) to elements – an element
  of the direct product, through the values the chosen elements carry;
* `c`: a function from the factor blocks to atoms of those blocks with one name and one arity –
  a fact of the direct product.

The guessed relation maps product elements to singletons: a homomorphism to a negative block.
-/

set_option linter.unusedSectionVars false

namespace Proof

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

/-- The block of the expansion: one binary relation variable. -/
def xBlock : SOBlock where
  ι := Unit
  arity := fun _ => 2

/-- Its symbol. -/
def xSym : xBlock.lang.Relations 2 := ⟨(), rfl⟩

/-- The kinds of points. -/
inductive XT | s | v | c
  deriving DecidableEq

instance : Fintype XT := ⟨{.s, .v, .c}, by intro x; cases x <;> simp⟩

/-- The relation symbols of the expanded vocabulary. -/
inductive XRel : ℕ → Type
  | bad : XRel 1 | isC : XRel 1 | argOf : XRel 3 | tupOf : XRel 2 | eqv : XRel 2
  | nb : XRel 1 | fact : XRel 3 | argAt : XRel 3 | tupAt : XRel 3 | samev : XRel 2

/-- The expanded vocabulary. -/
protected def XL : FirstOrder.Language := ⟨fun _ => Empty, XRel⟩
  deriving IsRelational

/-! ### Formulas over the base vocabulary with block copies -/

/-- The ordered base vocabulary with a further vocabulary. -/
abbrev BL (K : FirstOrder.Language.{0, 0}) := (Spec.L.sum FirstOrder.Language.order).sum K

section Builders

variable {K : FirstOrder.Language.{0, 0}} {γ : Type}

/-- A unary symbol of the base. -/
abbrev bs1 (r : Spec.L.Relations 1) : (BL K).Relations 1 := Sum.inl (Sum.inl r)

/-- A binary symbol of the base. -/
abbrev bs2 (r : Spec.L.Relations 2) : (BL K).Relations 2 := Sum.inl (Sum.inl r)

/-- A unary atom of the base. -/
noncomputable def g1 (r : Spec.L.Relations 1) (x : γ) : (BL K).Formula γ :=
  Relations.formula₁ (bs1 r) (Term.var x)

/-- A binary atom of the base. -/
noncomputable def g2 (r : Spec.L.Relations 2) (x y : γ) : (BL K).Formula γ :=
  Relations.formula₂ (bs2 r) (Term.var x) (Term.var y)

/-- A binary symbol of the further vocabulary. -/
abbrev ks2 (s : K.Relations 2) : (BL K).Relations 2 := Sum.inr s

/-- An atom of the further vocabulary. -/
noncomputable def kR (s : K.Relations 2) (x y : γ) : (BL K).Formula γ :=
  Relations.formula₂ (ks2 s) (Term.var x) (Term.var y)

/-- Equality. -/
noncomputable def geq (x y : γ) : (BL K).Formula γ := Term.equal (Term.var x) (Term.var y)

/-- A factor block. -/
noncomputable def factorF (b : γ) : (BL K).Formula γ := g1 cgQry b ⊔ g1 cgPex b

/-- A block of any kind. -/
noncomputable def kindF (b : γ) : (BL K).Formula γ := g1 cgQry b ⊔ (g1 cgPex b ⊔ g1 cgNex b)

/-- Two elements carry the same number. -/
noncomputable def sameValF (x y : γ) : (BL K).Formula γ :=
  fo%[x, y] ∀ p, (g1 cgPt)⟨p⟩ → ((g2 cgBit)⟨x, p⟩ ↔ (g2 cgBit)⟨y, p⟩)

/-- The position `p` of the `r`-list of `a` is occupied. -/
noncomputable def occF (r : Spec.L.Relations 2) (a p : γ) : (BL K).Formula γ :=
  fo%[a, p] ∃ o, (g2 r)⟨o, a⟩ ∧ (g2 cgIdx)⟨o, p⟩

/-- The `r`-lists of `a` and `a'` have the same length. -/
noncomputable def sameLenF (r : Spec.L.Relations 2) (a a' : γ) : (BL K).Formula γ :=
  fo%[a, a'] ∀ p, (g1 cgPt)⟨p⟩ → ((occF r)⟨a, p⟩ ↔ (occF r)⟨a', p⟩)

/-- The base sentence `φ`, lifted. -/
noncomputable def liftS (φ : Spec.L.Sentence) : (BL K).Sentence :=
  (LHom.sumInl : Spec.L.sum FirstOrder.Language.order →ᴸ BL K).onSentence
    (LHom.sumInl.onSentence φ)

end Builders

section BuildersRealize

theorem forall_fin_one'' {A : Type} (P : (Fin 1 → A) → Prop) :
    (∀ f, P f) ↔ ∀ a, P fun _ => a := by
  refine ⟨fun h a => h _, fun h f => ?_⟩
  have hf : f = fun _ => f 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
  rw [hf]; exact h _

theorem exists_fin_one'' {A : Type} (P : (Fin 1 → A) → Prop) :
    (∃ f, P f) ↔ ∃ a, P fun _ => a := by
  refine ⟨fun ⟨f, hf⟩ => ⟨f 0, ?_⟩, fun ⟨a, h⟩ => ⟨_, h⟩⟩
  have e : f = fun _ => f 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
  rw [← e]; exact hf

variable {K : FirstOrder.Language.{0, 0}} {γ : Type} {A : Type} [Spec.L.Structure A]
  [LinearOrder A] [K.Structure A] {v : γ → A}

@[simp] theorem realize_g1 (r : Spec.L.Relations 1) (x : γ) :
    (g1 (K := K) r x).Realize v ↔ RelMap r ![v x] := by
  rw [g1, Formula.realize_rel₁, Term.realize_var]; rfl

@[simp] theorem realize_g2 (r : Spec.L.Relations 2) (x y : γ) :
    (g2 (K := K) r x y).Realize v ↔ RelMap r ![v x, v y] := by
  rw [g2, Formula.realize_rel₂, Term.realize_var, Term.realize_var]; rfl

@[simp] theorem realize_kR (s : K.Relations 2) (x y : γ) :
    (kR (K := K) s x y).Realize v ↔ RelMap s ![v x, v y] := by
  rw [kR, Formula.realize_rel₂, Term.realize_var, Term.realize_var]; rfl

@[simp] theorem realize_geq (x y : γ) : (geq (K := K) x y).Realize v ↔ v x = v y := by
  simp [geq]

@[simp] theorem realize_factorF (b : γ) :
    (factorF (K := K) b).Realize v ↔ (Qry (v b) ∨ Pex (v b)) := by
  simp only [factorF, Formula.realize_sup, realize_g1]; rfl

@[simp] theorem realize_kindF (b : γ) :
    (kindF (K := K) b).Realize v ↔ (Qry (v b) ∨ Pex (v b) ∨ Nex (v b)) := by
  simp only [kindF, Formula.realize_sup, realize_g1]; rfl

@[simp] theorem realize_sameValF (x y : γ) :
    (sameValF (K := K) x y).Realize v ↔ ∀ p, Pt p → (Bit (v x) p ↔ Bit (v y) p) := by
  simp only [sameValF, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iff,
    realize_g1, realize_g2, forall_fin_one'', Sum.elim_inl, Sum.elim_inr]
  rfl

@[simp] theorem realize_occF (r : Spec.L.Relations 2) (a p : γ) :
    (occF (K := K) r a p).Realize v ↔ Occ r (v a) (v p) := by
  simp only [occF, Formula.realize_iExs, Formula.realize_inf, realize_g2, exists_fin_one'',
    Sum.elim_inl, Sum.elim_inr]
  rfl

@[simp] theorem realize_sameLenF (r : Spec.L.Relations 2) (a a' : γ) :
    (sameLenF (K := K) r a a').Realize v ↔ ∀ p, Pt p → (Occ r (v a) p ↔ Occ r (v a') p) := by
  simp only [sameLenF, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iff,
    realize_g1, realize_occF, forall_fin_one'', Sum.elim_inl, Sum.elim_inr]
  rfl

@[simp] theorem realize_liftS (φ : Spec.L.Sentence) :
    (liftS (K := K) φ).Realize A ↔ φ.Realize A := by
  rw [liftS, LHom.realize_onSentence, LHom.realize_onSentence]

end BuildersRealize

end Proof
