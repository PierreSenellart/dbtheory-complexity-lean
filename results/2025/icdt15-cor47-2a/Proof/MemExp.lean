import Proof.MemBase

/-!
# Membership, part 2: the expansion

Points are the elements of the instance (tag `elt`, as diagonal singletons) and all binary
relations on it (tag `asg`). The relations of the expanded vocabulary say, of points, what
`SY.SYes` needs, except for the homomorphism from the product, which the kernel guesses.
-/

namespace Member

open FirstOrder Language Structure DescriptiveComplexity Spec SY

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-- The two tags. -/
inductive MTag
  | elt
  | asg
  deriving DecidableEq

instance : Finite MTag := by
  refine Finite.of_surjective (fun b : Bool => if b then MTag.elt else MTag.asg) ?_
  intro t; cases t
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

/-- The relation symbols of the expanded vocabulary. -/
inductive mRel : ℕ → Type
  | isElt : mRel 1
  | good : mRel 1
  | ex : mRel 1
  | catom : mRel 1
  | hasQHead : mRel 1
  | contOK : mRel 1
  | isPF : mRel 1
  | chead : mRel 2
  | sameRA : mRel 2
  | fitOK : mRel 2
  | faa : mRel 2
  | hasQArg : mRel 2
  | headV : mRel 2
  | arg : mRel 3
  | argV : mRel 3

/-- The expanded vocabulary. -/
def mLang : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, mRel⟩

instance : IsRelational mLang := fun _ => ⟨fun f => Empty.elim f⟩

/-! ### One copy, for the domain sentences -/

/-- The ordered base vocabulary with one copy of the block. -/
abbrev L1 : FirstOrder.Language.{0, 0} := LO.sum bb.lang

/-- The relation variable of the block. -/
def bsym : bb.lang.Relations 2 := ⟨(), rfl⟩

/-- The relation variable, in `L1`. -/
abbrev c1S : L1.Relations 2 := Sum.inr bsym

/-- The relation variable, in `L1`, applied. -/
noncomputable def c1F {γ : Type} (x y : γ) : L1.Formula γ :=
  Relations.formula₂ c1S (Term.var x) (Term.var y)

@[simp]
theorem realize_c1F {γ A : Type} [Spec.L.Structure A] [LinearOrder A] (ρ : bb.Assignment A)
    {v : γ → A} (x y : γ) :
    (@Formula.Realize L1 A (bb.structure₁ (L := LO) ρ) _ (c1F x y) v ↔ ρ () ![v x, v y]) := by
  let := bb.structure₁ (L := LO) ρ
  rw [c1F, Formula.realize_rel₂]
  rfl

/-- The domain sentence of the elements: a diagonal singleton. -/
noncomputable def diagS : L1.Sentence :=
  fo% ∃ x, ∀ y z, c1F⟨y, z⟩ ↔ y ≐ x ∧ z ≐ x

/-- The domain sentences. -/
noncomputable def domT : MTag → L1.Sentence
  | .elt => diagS
  | .asg => ⊤

theorem realize_diagS {A : Type} [Spec.L.Structure A] [LinearOrder A] (ρ : bb.Assignment A) :
    @Sentence.Realize L1 A (bb.structure₁ (L := LO) ρ) diagS ↔
      ∃ x, ∀ y z, ρ () ![y, z] ↔ (y = x ∧ z = x) := by
  let := bb.structure₁ (L := LO) ρ
  simp only [diagS, Sentence.Realize, Formula.realize_iExs, Formula.realize_iAlls,
    Formula.realize_iff, Formula.realize_inf, realize_c1F, Formula.realize_equal,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one]

/-! ### The defining sentences -/

open Classical in
/-- A static guard on the tags. -/
noncomputable def gd {n : ℕ} (b : Prop) (φ : (Ln n).Sentence) : (Ln n).Sentence :=
  if b then φ else ⊥

theorem realize_gd {n : ℕ} {A : Type} [Spec.L.Structure A] [LinearOrder A]
    (ρs : Fin n → bb.Assignment A) (b : Prop) (φ : (Ln n).Sentence) :
    @Sentence.Realize (Ln n) A (strN ρs) (gd b φ) ↔
      b ∧ @Sentence.Realize (Ln n) A (strN ρs) φ := by
  let := strN ρs
  unfold gd
  split_ifs with h
  · exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · simp only [h, false_and, iff_false]
    all_goals exact fun h' => h'

/-- The base sentence lifted to `n` copies. -/
noncomputable def liftS {n : ℕ} (φ : Spec.L.Sentence) : (Ln n).Sentence :=
  LHom.sumInl.onSentence (LHom.sumInl.onSentence φ)

theorem realize_liftS {n : ℕ} {A : Type} [Spec.L.Structure A] [LinearOrder A]
    (ρs : Fin n → bb.Assignment A) (φ : Spec.L.Sentence) :
    @Sentence.Realize (Ln n) A (strN ρs) (liftS φ) ↔ A ⊨ φ := by
  let := strN ρs
  unfold liftS
  rw [LHom.realize_onSentence, LHom.realize_onSentence]

noncomputable def exS : (Ln 1).Sentence := fo% ∃ x, (cpF 0)⟨x, x⟩ ∧ (b1 cgEx)⟨x⟩
noncomputable def catomS : (Ln 1).Sentence := fo% ∃ x, (cpF 0)⟨x, x⟩ ∧ (b1 cgCatom)⟨x⟩
noncomputable def hasQHeadS : (Ln 1).Sentence :=
  fo% ∃ i, (cpF 0)⟨i, i⟩ ∧ ∃ n, (b2 cgQhead)⟨i, n⟩

noncomputable def contOKS : (Ln 1).Sentence :=
  fo% (∀ n, (b1 cgNum)⟨n⟩ → ∃ m, (cpF 0)⟨n, m⟩) ∧
    (∀ n m m', (cpF 0)⟨n, m⟩ → (cpF 0)⟨n, m'⟩ → m ≐ m') ∧
    (∀ c, (b1 cgCatom)⟨c⟩ → ∃ a, (b1 cgQatom)⟨a⟩ ∧
      (∀ r, (b2 cgRel)⟨c, r⟩ ↔ (b2 cgRel)⟨a, r⟩) ∧
      (∀ i, (∃ n, (b3 cgArg)⟨c, i, n⟩) ↔ (∃ n, (b3 cgArg)⟨a, i, n⟩)) ∧
      ∀ i n m, (b3 cgArg)⟨c, i, n⟩ → (cpF 0)⟨n, m⟩ → (b3 cgArg)⟨a, i, m⟩) ∧
    ∀ i n m, (b2 cgChead)⟨i, n⟩ → (cpF 0)⟨n, m⟩ → (b2 cgQhead)⟨i, m⟩

noncomputable def isPFS : (Ln 1).Sentence :=
  fo% (∀ k f, (cpF 0)⟨k, f⟩ → ((b1 cgEx)⟨k⟩ ∧ (b2 cgFactOf)⟨f, k⟩) ∨ ((b1 cgQatom)⟨k⟩ ∧ k ≐ f)) ∧
    (∀ e, (b1 cgEx)⟨e⟩ → ∃ f, (cpF 0)⟨e, f⟩) ∧
    (∀ k f f', (cpF 0)⟨k, f⟩ → (cpF 0)⟨k, f'⟩ → f ≐ f') ∧
    (∃ a, (b1 cgQatom)⟨a⟩ ∧ (cpF 0)⟨a, a⟩) ∧
    (∀ a a', (b1 cgQatom)⟨a⟩ → (b1 cgQatom)⟨a'⟩ → (cpF 0)⟨a, a⟩ → (cpF 0)⟨a', a'⟩ → a ≐ a') ∧
    ∀ k f k' f', (cpF 0)⟨k, f⟩ → (cpF 0)⟨k', f'⟩ → ∀ r, (b2 cgRel)⟨f, r⟩ ↔ (b2 cgRel)⟨f', r⟩

noncomputable def cheadS : (Ln 2).Sentence :=
  fo% ∃ x y, (cpF 0)⟨x, x⟩ ∧ (cpF 1)⟨y, y⟩ ∧ (b2 cgChead)⟨x, y⟩

noncomputable def sameRAS : (Ln 2).Sentence :=
  fo% ∃ x y, (cpF 0)⟨x, x⟩ ∧ (cpF 1)⟨y, y⟩ ∧ (∀ r, (b2 cgRel)⟨x, r⟩ ↔ (b2 cgRel)⟨y, r⟩) ∧
    ∀ i, (∃ n, (b3 cgArg)⟨x, i, n⟩) ↔ (∃ n, (b3 cgArg)⟨y, i, n⟩)

noncomputable def fitOKS : (Ln 2).Sentence :=
  fo% ∃ e, (cpF 0)⟨e, e⟩ ∧ (b1 cgEx)⟨e⟩ ∧
    (∀ n, (b1 cgNum)⟨n⟩ → ∃ m, (cpF 1)⟨n, m⟩) ∧
    (∀ n m m', (cpF 1)⟨n, m⟩ → (cpF 1)⟨n, m'⟩ → m ≐ m') ∧
    (∀ c, (b1 cgCatom)⟨c⟩ → ∃ f, (b2 cgFactOf)⟨f, e⟩ ∧
      (∀ r, (b2 cgRel)⟨c, r⟩ ↔ (b2 cgRel)⟨f, r⟩) ∧
      (∀ i, (∃ n, (b3 cgArg)⟨c, i, n⟩) ↔ (∃ n, (b3 cgArg)⟨f, i, n⟩)) ∧
      ∀ i n m, (b3 cgArg)⟨c, i, n⟩ → (cpF 1)⟨n, m⟩ → (b3 cgArg)⟨f, i, m⟩) ∧
    ∀ i n m, (b2 cgChead)⟨i, n⟩ → (cpF 1)⟨n, m⟩ → (b3 cgTup)⟨e, i, m⟩

noncomputable def faaS : (Ln 2).Sentence :=
  fo% ∃ a, (cpF 1)⟨a, a⟩ ∧ (b1 cgQatom)⟨a⟩ ∧ (cpF 0)⟨a, a⟩

noncomputable def hasQArgS : (Ln 2).Sentence :=
  fo% ∃ i, (cpF 1)⟨i, i⟩ ∧ ∃ a n, (b1 cgQatom)⟨a⟩ ∧ (cpF 0)⟨a, a⟩ ∧ (b3 cgArg)⟨a, i, n⟩

noncomputable def headVS : (Ln 2).Sentence :=
  fo% ∃ i, (cpF 0)⟨i, i⟩ ∧ ∀ k n, (cpF 1)⟨k, n⟩ ↔
    (((b1 cgEx)⟨k⟩ ∧ (b3 cgTup)⟨k, i, n⟩) ∨ ((b1 cgNum)⟨k⟩ ∧ k ≐ n ∧ (b2 cgQhead)⟨i, n⟩))

noncomputable def argS : (Ln 3).Sentence :=
  fo% ∃ x y z, (cpF 0)⟨x, x⟩ ∧ (cpF 1)⟨y, y⟩ ∧ (cpF 2)⟨z, z⟩ ∧ (b3 cgArg)⟨x, y, z⟩

noncomputable def argVS : (Ln 3).Sentence :=
  fo% ∃ i, (cpF 1)⟨i, i⟩ ∧ ∀ k n, (cpF 2)⟨k, n⟩ ↔
    (((b1 cgEx)⟨k⟩ ∧ ∃ f, (cpF 0)⟨k, f⟩ ∧ (b3 cgArg)⟨f, i, n⟩) ∨
      ((b1 cgNum)⟨k⟩ ∧ k ≐ n ∧ ∃ a, (b1 cgQatom)⟨a⟩ ∧ (cpF 0)⟨a, a⟩ ∧ (b3 cgArg)⟨a, i, n⟩))

/-- **The expansion.** -/
noncomputable def X : ExpExpansion Spec.L where
  Tag := MTag
  B := bb
  E := mLang
  dom := domT
  relSentence {n} r τ :=
    match n, r with
    | _, .isElt => gd (τ 0 = MTag.elt) ⊤
    | _, .good => liftS goodS
    | _, .ex => gd (τ 0 = MTag.elt) exS
    | _, .catom => gd (τ 0 = MTag.elt) catomS
    | _, .hasQHead => gd (τ 0 = MTag.elt) hasQHeadS
    | _, .contOK => contOKS
    | _, .isPF => isPFS
    | _, .chead => gd (τ 0 = MTag.elt ∧ τ 1 = MTag.elt) cheadS
    | _, .sameRA => gd (τ 0 = MTag.elt ∧ τ 1 = MTag.elt) sameRAS
    | _, .fitOK => gd (τ 0 = MTag.elt) fitOKS
    | _, .faa => gd (τ 1 = MTag.elt) faaS
    | _, .hasQArg => gd (τ 1 = MTag.elt) hasQArgS
    | _, .headV => gd (τ 0 = MTag.elt) headVS
    | _, .arg => gd (τ 0 = MTag.elt ∧ τ 1 = MTag.elt ∧ τ 2 = MTag.elt) argS
    | _, .argV => gd (τ 1 = MTag.elt) argVS
  dom_nonempty := by
    intro A _ _ _ _
    refine ⟨MTag.asg, fun _ _ => True, ?_⟩
    let := bb.structure₁ (L := LO) (fun _ _ => True : bb.Assignment A)
    exact Formula.realize_top.mpr trivial

end Member
