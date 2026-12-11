import Proof.MemSent

/-!
# Membership: the exponential expansion
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Proof
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity Spec

/-- The base vocabulary with one copy of the block. -/
abbrev Ld : Language := (Spec.L.sum Language.order).sum bB.lang

/-- The relation variable, in the domain sentences. -/
abbrev dR : Ld.Relations 2 := Sum.inr bR

/-- A symbol of the instance, in the domain sentences. -/
abbrev dS {k : ℕ} (R : Spec.L.Relations k) : Ld.Relations k := Sum.inl (Sum.inl R)

/-- The domain of the element points. -/
noncomputable def domElS : Ld.Sentence := fo% ∃ a, ∀ x y, (dR)(x, y) ↔ (x ≐ a ∧ y ≐ a)

/-- The domain of the function points. -/
noncomputable def domFnS : Ld.Sentence :=
  fo% (∀ x y, (dR)(x, y) → (dS rpIsPos)(x)) ∧ (∀ x, (dS rpIsPos)(x) → ∃ y, (dR)(x, y)) ∧
    (∀ x y y', (dR)(x, y) → (dR)(x, y') → y ≐ y')

/-- The domain of the selection points. -/
noncomputable def domSelS : Ld.Sentence :=
  fo% (∀ x, ∃ y, (dR)(x, y)) ∧ (∀ x y y', (dR)(x, y) → (dR)(x, y') → y ≐ y')

/-- The domain sentences. -/
noncomputable def domS : MT → Ld.Sentence
  | .el => domElS
  | .fn => domFnS
  | .sel => domSelS

section DomRealize

variable {A : Type} [Spec.L.Structure A] [LinearOrder A] (ρ : bB.Assignment A)

theorem realize_domS (t : MT) :
    @Sentence.Realize Ld A (bB.structure₁ (L := Spec.L.sum Language.order) ρ) (domS t) ↔
      DomA t ρ := by
  letI := bB.structure₁ (L := Spec.L.sum Language.order) ρ
  cases t <;>
  simp only [domS, domElS, domFnS, domSelS, Sentence.Realize, Formula.realize_inf,
    Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp, Formula.realize_rel₂,
    Formula.realize_rel₁, Formula.realize_equal, Formula.realize_iff, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one,
    Fin.cons_succ] <;> exact Iff.rfl

end DomRealize

/-- The defining sentences of the expanded symbols. -/
noncomputable def relS : {n : ℕ} → Proof.ME.Relations n → (Fin n → MT) → (Lc n).Sentence
  | _, .isEl => fun τ => if τ 0 = .el then ⊤ else ⊥
  | _, .isFn => fun τ => if τ 0 = .fn then ⊤ else ⊥
  | _, .isSel => fun τ => if τ 0 = .sel then ⊤ else ⊥
  | _, .bad => fun _ => ∼wfS ⊔ ∼swfS
  | _, .neg => fun τ => if τ 0 = .el then negS else ⊥
  | _, .headPos => fun τ => if τ 0 = .el then headPosS else ⊥
  | _, .hasEnt => fun τ => if τ 0 = .el ∧ τ 1 = .el then hasEntS else ⊥
  | _, .pf => fun τ => if τ 0 = .el ∧ τ 1 = .fn then pfS else ⊥
  | _, .argOf => fun τ => if τ 0 = .fn ∧ τ 1 = .el ∧ τ 2 = .fn then argOfS else ⊥
  | _, .app => fun τ => if τ 0 = .sel ∧ τ 1 = .el ∧ τ 2 = .el then appS else ⊥
  | _, .argTup => fun τ => if τ 0 = .fn ∧ τ 1 = .el ∧ τ 2 = .el then argTupS else ⊥
  | _, .vc2 => fun τ => if τ 0 = .el ∧ τ 1 = .fn ∧ τ 2 = .el ∧ τ 3 = .sel ∧ τ 4 = .el then vc2S
      else ⊥
  | _, .conc => fun τ => if τ 0 = .el ∧ τ 1 = .el ∧ τ 2 = .sel then concS else ⊥

/-- **The expansion.** -/
@[reducible] noncomputable def memX : ExpExpansion Spec.L where
  Tag := MT
  B := bB
  E := Proof.ME
  dom := domS
  relSentence := relS
  dom_nonempty := fun A _ _ _ _ => by
    obtain ⟨a⟩ := ‹Nonempty A›
    exact ⟨.el, elA a, (realize_domS (elA a) .el).mpr ((isElA_iff _).mpr ⟨a, rfl⟩)⟩

section Pts

variable {A : Type} [Spec.L.Structure A] [LinearOrder A]

noncomputable instance : Proof.ME.Structure (memX.Map A) := memX.mapStructure A

theorem domHolds_iff (p : memX.Point A) : ExpExpansion.DomHolds p ↔ DomA p.1 p.2 :=
  realize_domS p.2 p.1

/-- The point of an element. -/
def elP (a : A) : memX.Map A :=
  ⟨(.el, elA a), (domHolds_iff _).mpr ((isElA_iff _).mpr ⟨a, rfl⟩)⟩

/-- The point of a function on the positive examples. -/
def fnP (f : PosT A → A) : memX.Map A :=
  ⟨(.fn, fnA f), (domHolds_iff _).mpr ((isFnA_iff _).mpr ⟨f, rfl⟩)⟩

/-- The point of a function on the instance. -/
def selP (s : A → A) : memX.Map A :=
  ⟨(.sel, selA s), (domHolds_iff _).mpr ((isSelA_iff _).mpr ⟨s, rfl⟩)⟩

@[simp] theorem elP_tag (a : A) : (elP a).1.1 = MT.el := rfl
@[simp] theorem fnP_tag (f : PosT A → A) : (fnP f).1.1 = MT.fn := rfl
@[simp] theorem selP_tag (s : A → A) : (selP s).1.1 = MT.sel := rfl
@[simp] theorem elP_asg (a : A) : (elP a).1.2 = elA a := rfl
@[simp] theorem fnP_asg (f : PosT A → A) : (fnP f).1.2 = fnA f := rfl
@[simp] theorem selP_asg (s : A → A) : (selP s).1.2 = selA s := rfl

theorem pt_el {p : memX.Map A} (h : p.1.1 = .el) : ∃ a, p = elP a := by
  obtain ⟨⟨t, ρ⟩, hd⟩ := p
  simp only at h
  subst h
  obtain ⟨a, rfl⟩ := (isElA_iff ρ).mp ((domHolds_iff _).mp hd)
  exact ⟨a, rfl⟩

theorem pt_fn {p : memX.Map A} (h : p.1.1 = .fn) : ∃ f, p = fnP f := by
  obtain ⟨⟨t, ρ⟩, hd⟩ := p
  simp only at h
  subst h
  obtain ⟨f, rfl⟩ := (isFnA_iff ρ).mp ((domHolds_iff _).mp hd)
  exact ⟨f, rfl⟩

theorem pt_sel {p : memX.Map A} (h : p.1.1 = .sel) : ∃ s, p = selP s := by
  obtain ⟨⟨t, ρ⟩, hd⟩ := p
  simp only at h
  subst h
  obtain ⟨s, rfl⟩ := (isSelA_iff ρ).mp ((domHolds_iff _).mp hd)
  exact ⟨s, rfl⟩

theorem elP_inj {a b : A} (h : elP a = elP b) : a = b :=
  elA_inj (congrArg (fun p : memX.Map A => p.1.2) h)

theorem fnP_inj {f g : PosT A → A} (h : fnP f = fnP g) : f = g :=
  fnA_inj (congrArg (fun p : memX.Map A => p.1.2) h)

theorem selP_inj {s t : A → A} (h : selP s = selP t) : s = t :=
  selA_inj (congrArg (fun p : memX.Map A => p.1.2) h)

end Pts

end Proof
