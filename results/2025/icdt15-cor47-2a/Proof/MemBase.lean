import Proof.Char

/-!
# Membership, part 1: vocabularies, formula builders, and the first-order conditions

The input conditions `SWF` and `SLang` as first-order sentences, and the formula builders
over the base vocabulary expanded by copies of a block with one binary relation variable.
-/

namespace Member

open FirstOrder Language Structure DescriptiveComplexity Spec SY

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- The block of the expansion: one binary relation variable. -/
@[reducible]
def bb : SOBlock where
  ι := Unit
  arity := fun _ => 2

/-- The ordered base vocabulary. -/
abbrev LO : FirstOrder.Language.{0, 0} := Spec.L.sum Language.order

/-- The ordered base vocabulary with `n` copies of the block. -/
abbrev Ln (n : ℕ) : FirstOrder.Language.{0, 0} := LO.sum (bb.replicate n).lang

/-- The relation variable of copy `k`. -/
abbrev cpS {n : ℕ} (k : Fin n) : (Ln n).Relations 2 := Sum.inr ⟨(k, ()), rfl⟩

/-- A symbol of the base vocabulary. -/
abbrev bS {n m : ℕ} (r : Spec.L.Relations m) : (Ln n).Relations m := Sum.inl (Sum.inl r)

section Builders

variable {γ : Type} {n : ℕ}

/-- Copy `k` of the relation variable, applied. -/
noncomputable def cpF (k : Fin n) (x y : γ) : (Ln n).Formula γ :=
  Relations.formula₂ (cpS k) (Term.var x) (Term.var y)

/-- A unary base symbol, applied. -/
noncomputable def b1 (r : Spec.L.Relations 1) (x : γ) : (Ln n).Formula γ :=
  Relations.formula₁ (bS r) (Term.var x)

/-- A binary base symbol, applied. -/
noncomputable def b2 (r : Spec.L.Relations 2) (x y : γ) : (Ln n).Formula γ :=
  Relations.formula₂ (bS r) (Term.var x) (Term.var y)

/-- A ternary base symbol, applied. -/
noncomputable def b3 (r : Spec.L.Relations 3) (x y z : γ) : (Ln n).Formula γ :=
  Relations.formula (bS r) ![Term.var x, Term.var y, Term.var z]

variable {A : Type} [Spec.L.Structure A] [LinearOrder A] (ρs : Fin n → bb.Assignment A)
  {v : γ → A}

/-- The structure of `n` copies. -/
@[reducible]
def strN : (Ln n).Structure A := (bb.replicate n).structure₁ (L := LO) (bb.replicateAssign ρs)

@[simp]
theorem realize_cpF (k : Fin n) (x y : γ) :
    (@Formula.Realize (Ln n) A (strN ρs) _ (cpF k x y) v ↔ ρs k () ![v x, v y]) := by
  let := strN ρs
  simp only [cpF, Formula.realize_rel₂]
  rfl

@[simp]
theorem realize_b1 (r : Spec.L.Relations 1) (x : γ) :
    (@Formula.Realize (Ln n) A (strN ρs) _ (b1 r x) v ↔ RelMap r ![v x]) := by
  let := strN ρs
  simp only [b1, Formula.realize_rel₁]
  rfl

@[simp]
theorem realize_b2 (r : Spec.L.Relations 2) (x y : γ) :
    (@Formula.Realize (Ln n) A (strN ρs) _ (b2 r x y) v ↔ RelMap r ![v x, v y]) := by
  let := strN ρs
  simp only [b2, Formula.realize_rel₂]
  rfl

@[simp]
theorem realize_b3 (r : Spec.L.Relations 3) (x y z : γ) :
    (@Formula.Realize (Ln n) A (strN ρs) _ (b3 r x y z) v ↔ RelMap r ![v x, v y, v z]) := by
  let := strN ρs
  simp only [b3, realize_rel₃]
  rfl

@[simp]
theorem realize_eq' (x y : γ) :
    (@Formula.Realize (Ln n) A (strN ρs) _ (Term.equal (Term.var x) (Term.var y)) v ↔
      v x = v y) := by
  let := strN ρs
  simp

end Builders

@[simp] theorem cons_two' {A : Type} {n : ℕ} (a b c : A) (f : Fin n → A) :
    (Fin.cons a (Fin.cons b (Fin.cons c f)) : Fin (n + 3) → A) 2 = c := rfl
@[simp] theorem cons_three' {A : Type} {n : ℕ} (a b c d : A) (f : Fin n → A) :
    (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d f))) : Fin (n + 4) → A) 3 = d := rfl

/-! ### The input conditions as sentences -/

/-- `SWF` as a sentence. -/
noncomputable def swfS : Spec.L.Sentence :=
  (fo% ∀ i n, cgQhead(i, n) → ∃ a j, cgQatom(a) ∧ cgArg(a, j, n)) ⊓
  ((fo% ∀ i n, cgChead(i, n) → ∃ a j, cgCatom(a) ∧ cgArg(a, j, n)) ⊓
  ((fo% ∀ i, (∃ n, cgChead(i, n)) ↔ (∃ n, cgQhead(i, n))) ⊓
  ((fo% ∀ e, cgEx(e) → ∀ i, (∃ n, cgTup(e, i, n)) ↔ (∃ n, cgQhead(i, n))) ⊓
  (fo% ∀ a b, (cgQatom(a) ∨ cgCatom(a) ∨ cgFact(a)) → (cgQatom(b) ∨ cgCatom(b) ∨ cgFact(b)) →
    (∀ n, cgRel(a, n) ↔ cgRel(b, n)) → ∀ i, (∃ n, cgArg(a, i, n)) ↔ (∃ n, cgArg(b, i, n))))))

/-- `SLang` as a sentence. -/
noncomputable def slangS : Spec.L.Sentence :=
  fo% ∀ c, cgCatom(c) → ∃ b, (cgQatom(b) ∨ cgFact(b)) ∧ (∀ n, cgRel(b, n) ↔ cgRel(c, n)) ∧
    ∀ i, (∃ n, cgArg(b, i, n)) ↔ (∃ n, cgArg(c, i, n))

/-- The first-order part of the yes-instances. -/
noncomputable def goodS : Spec.L.Sentence := wfSentence ⊓ (swfS ⊓ slangS)

section Realize

variable (A : Type) [Spec.L.Structure A]

theorem realize_swfS : A ⊨ swfS ↔ SWF (A := A) := by
  simp only [swfS, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_sup, Formula.realize_not,
    Formula.realize_iff, Formula.realize_rel₁, Formula.realize_rel₂, realize_rel₃,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, cons_two', cons_three']
  exact Iff.rfl

theorem realize_slangS : A ⊨ slangS ↔ SLang (A := A) := by
  simp only [slangS, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_sup, Formula.realize_not,
    Formula.realize_iff, Formula.realize_rel₁, Formula.realize_rel₂, realize_rel₃,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, cons_two', cons_three']
  exact Iff.rfl

theorem realize_goodS : A ⊨ goodS ↔ WFProp A ∧ SWF (A := A) ∧ SLang (A := A) := by
  simp only [goodS, Sentence.Realize, Formula.realize_inf]
  exact and_congr (realize_wfSentence A) (and_congr (realize_swfS A) (realize_slangS A))

end Realize

end Member
