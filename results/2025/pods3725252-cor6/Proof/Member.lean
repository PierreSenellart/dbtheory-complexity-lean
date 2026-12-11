import Proof.MemberSem
import DescriptiveComplexity.Counting.Restrict
import DescriptiveComplexity.Syntax

/-!
# MCS Counting is in `#P`

The kernel `MCSProof.kernel` is a first-order sentence over the vocabulary of
words, expanded by one unary relation variable `P` and two binary ones `F`, `G`.
It says `KSemF` (`MCSProof.realize_kernel`), so its witnesses on a well-formed
structure are in bijection with the maximal common subsequences
(`MCSProof.ksem_imp`, `MCSProof.mcs_imp`).
-/

namespace MCSProof

open FirstOrder Language Structure DescriptiveComplexity

/-- The arities of the relation variables: `P` (`none`) is unary, `F` (`some true`)
and `G` (`some false`) binary. -/
@[reducible] def kbAr : Option Bool → ℕ
  | none => 1
  | some _ => 2

/-- The block of relation variables. -/
abbrev KB : SOBlock where
  ι := Option Bool
  arity := kbAr

/-- The vocabulary of the kernel. -/
abbrev KL : Language := (Spec.L.sum Language.order).sum KB.lang

/-- The order symbol. -/
abbrev symLe : KL.Relations 2 := Sum.inl (Sum.inl Spec.mcsLe)
/-- The delimiter symbol. -/
abbrev symDl : KL.Relations 1 := Sum.inl (Sum.inl Spec.mcsDelim)
/-- The letter symbol. -/
abbrev symOne : KL.Relations 1 := Sum.inl (Sum.inl Spec.mcsOne)
/-- The variable `P`. -/
abbrev symP : KL.Relations 1 := Sum.inr (⟨none, rfl⟩ : KB.lang.Relations 1)
/-- The variable `F`. -/
abbrev symF : KL.Relations 2 := Sum.inr (⟨some true, rfl⟩ : KB.lang.Relations 2)
/-- The variable `G`. -/
abbrev symG : KL.Relations 2 := Sum.inr (⟨some false, rfl⟩ : KB.lang.Relations 2)

section Builders

variable {α : Type}

/-- `x ≤ y`. -/
noncomputable def kLe (x y : α) : KL.Formula α := Relations.formula₂ symLe (Term.var x) (Term.var y)
/-- `x` is a delimiter. -/
noncomputable def kDl (x : α) : KL.Formula α := Relations.formula₁ symDl (Term.var x)
/-- `x` carries `1`. -/
noncomputable def kOne (x : α) : KL.Formula α := Relations.formula₁ symOne (Term.var x)
/-- `P x`. -/
noncomputable def kP (x : α) : KL.Formula α := Relations.formula₁ symP (Term.var x)
/-- `F x y`. -/
noncomputable def kF (x y : α) : KL.Formula α := Relations.formula₂ symF (Term.var x) (Term.var y)
/-- `G x y`. -/
noncomputable def kG (x y : α) : KL.Formula α := Relations.formula₂ symG (Term.var x) (Term.var y)
/-- `x < y`. -/
noncomputable def kLt (x y : α) : KL.Formula α := fo%[x, y] kLe⟨x, y⟩ ∧ ¬ x ≐ y
/-- `x < y`, or `y < x`. -/
noncomputable def kLtO (o : Bool) (x y : α) : KL.Formula α := if o then kLt x y else kLt y x
/-- `F`, or `G`. -/
noncomputable def kFO (o : Bool) (x y : α) : KL.Formula α := if o then kF x y else kG x y
/-- Same letter. -/
noncomputable def kSame (x y : α) : KL.Formula α := fo%[x, y] kOne⟨x⟩ ↔ kOne⟨y⟩
/-- The letter `c`. -/
noncomputable def kLetter (c : Bool) (x : α) : KL.Formula α := if c then kOne x else ∼(kOne x)
/-- `p` is in the string of `s`. -/
noncomputable def kIB (s p : α) : KL.Formula α :=
  fo%[s, p] kDl⟨s⟩ ∧ kLt⟨s, p⟩ ∧ ∀ q, kLt⟨s, q⟩ → kLe⟨q, p⟩ → ¬ kDl⟨q⟩
/-- `s` is the first delimiter. -/
noncomputable def kFirstDl (s : α) : KL.Formula α := fo%[s] kDl⟨s⟩ ∧ ∀ t, kDl⟨t⟩ → kLe⟨s, t⟩
/-- `p'` is the predecessor of `p` in `P`, for `LtO o`. -/
noncomputable def kPred (o : Bool) (p' p : α) : KL.Formula α :=
  fo%[p', p] kP⟨p'⟩ ∧ (kLtO o)⟨p', p⟩ ∧ ∀ r, kP⟨r⟩ → (kLtO o)⟨p', r⟩ → ¬ (kLtO o)⟨r, p⟩
/-- `p'` is the predecessor of `p` in `P`. -/
noncomputable def kPredL (p' p : α) : KL.Formula α :=
  fo%[p', p] kP⟨p'⟩ ∧ kLt⟨p', p⟩ ∧ ∀ r, kP⟨r⟩ → kLt⟨p', r⟩ → ¬ kLt⟨r, p⟩
/-- `p` is the first element of `P`, for `LtO o`. -/
noncomputable def kFirst (o : Bool) (p : α) : KL.Formula α :=
  fo%[p] ∀ r, kP⟨r⟩ → ¬ (kLtO o)⟨r, p⟩
/-- `p` is the last element of `P`. -/
noncomputable def kLast (p : α) : KL.Formula α := fo%[p] kP⟨p⟩ ∧ ∀ r, kP⟨r⟩ → ¬ kLt⟨p, r⟩

end Builders

/-- The greedy relations, as a sentence. -/
noncomputable def kGreedy (o : Bool) : KL.Sentence :=
  fo% (∀ p, ∀ q, (kFO o)⟨p, q⟩ → kP⟨p⟩ ∧ kSame⟨q, p⟩ ∧ ∃ s, kIB⟨s, q⟩) ∧
    (∀ p, ∀ s, kP⟨p⟩ → kDl⟨s⟩ → ∃ q, kIB⟨s, q⟩ ∧ (kFO o)⟨p, q⟩) ∧
    (∀ p, ∀ s, ∀ q, ∀ q', kIB⟨s, q⟩ → kIB⟨s, q'⟩ → (kFO o)⟨p, q⟩ → (kFO o)⟨p, q'⟩ → q ≐ q') ∧
    (∀ p, ∀ s, ∀ q, kP⟨p⟩ → kIB⟨s, q⟩ → (kFO o)⟨p, q⟩ →
      ((kFirst o)⟨p⟩ → ∀ r, kIB⟨s, r⟩ → (kLtO o)⟨r, q⟩ → ¬ kSame⟨r, p⟩) ∧
      (∀ p', ∀ q', (kPred o)⟨p', p⟩ → kIB⟨s, q'⟩ → (kFO o)⟨p', q'⟩ →
        (kLtO o)⟨q', q⟩ ∧ ∀ r, kIB⟨s, r⟩ → (kLtO o)⟨q', r⟩ → (kLtO o)⟨r, q⟩ → ¬ kSame⟨r, p⟩))

/-- No insertion of `c` is common, as a sentence. -/
noncomputable def kMax (c : Bool) : KL.Sentence :=
  fo% (∀ p, kP⟨p⟩ → ∃ s, kDl⟨s⟩ ∧ ∀ r, kIB⟨s, r⟩ → (kLetter c)⟨r⟩ → ∀ q, kIB⟨s, q⟩ →
      kG⟨p, q⟩ → kLt⟨r, q⟩ → ∃ p', ∃ q', kPredL⟨p', p⟩ ∧ kIB⟨s, q'⟩ ∧ kF⟨p', q'⟩ ∧ ¬ kLt⟨q', r⟩) ∧
    (∃ s, kDl⟨s⟩ ∧ ∀ r, kIB⟨s, r⟩ → (kLetter c)⟨r⟩ →
      ∃ p', ∃ q', kLast⟨p'⟩ ∧ kIB⟨s, q'⟩ ∧ kF⟨p', q'⟩ ∧ ¬ kLt⟨q', r⟩)

/-- **The kernel.** -/
noncomputable def kernel : KL.Sentence :=
  (fo% ∀ p, kP⟨p⟩ → ∃ s, kFirstDl⟨s⟩ ∧ kIB⟨s, p⟩) ⊓ ((fo% ∀ p, kP⟨p⟩ → kF⟨p, p⟩) ⊓
    (kGreedy true ⊓ (kGreedy false ⊓ (kMax false ⊓ kMax true))))

/-! ### Realization -/

section Realize

variable {A : Type} [KL.Structure A] {α : Type} {v : α → A}

theorem forall_fin1 {P : (Fin 1 → A) → Prop} : (∀ i, P i) ↔ ∀ a, P (fun _ => a) :=
  ⟨fun h a => h _, fun h i => by
    have := h (i 0)
    convert this using 2
    exact congrArg i (Subsingleton.elim _ _)⟩

theorem exists_fin1 {P : (Fin 1 → A) → Prop} : (∃ i, P i) ↔ ∃ a, P (fun _ => a) :=
  ⟨fun ⟨i, h⟩ => ⟨i 0, by convert h using 2; exact congrArg i (Subsingleton.elim _ _)⟩,
    fun ⟨a, h⟩ => ⟨_, h⟩⟩

/-- The atoms. -/
def aLe (x y : A) : Prop := RelMap symLe ![x, y]
/-- The atoms. -/
def aDl (x : A) : Prop := RelMap symDl ![x]
/-- The atoms. -/
def aOne (x : A) : Prop := RelMap symOne ![x]
/-- The atoms. -/
def aP (x : A) : Prop := RelMap symP ![x]
/-- The atoms. -/
def aF (x y : A) : Prop := RelMap symF ![x, y]
/-- The atoms. -/
def aG (x y : A) : Prop := RelMap symG ![x, y]

@[simp] theorem realize_kLe {x y : α} : (kLe x y).Realize v ↔ aLe (v x) (v y) := by
  simp [kLe, aLe, Formula.realize_rel₂]
@[simp] theorem realize_kDl {x : α} : (kDl x).Realize v ↔ aDl (v x) := by
  simp [kDl, aDl, Formula.realize_rel₁]
@[simp] theorem realize_kOne {x : α} : (kOne x).Realize v ↔ aOne (v x) := by
  simp [kOne, aOne, Formula.realize_rel₁]
@[simp] theorem realize_kP {x : α} : (kP x).Realize v ↔ aP (v x) := by
  simp [kP, aP, Formula.realize_rel₁]
@[simp] theorem realize_kF {x y : α} : (kF x y).Realize v ↔ aF (v x) (v y) := by
  simp [kF, aF, Formula.realize_rel₂]
@[simp] theorem realize_kG {x y : α} : (kG x y).Realize v ↔ aG (v x) (v y) := by
  simp [kG, aG, Formula.realize_rel₂]

@[simp] theorem realize_kLt {x y : α} : (kLt x y).Realize v ↔ LtR aLe (v x) (v y) := by
  simp [kLt, LtR]

@[simp] theorem realize_kLtO {o : Bool} {x y : α} :
    (kLtO o x y).Realize v ↔ LtO aLe o (v x) (v y) := by
  cases o <;> simp [kLtO, LtO]

@[simp] theorem realize_kFO {o : Bool} {x y : α} :
    (kFO o x y).Realize v ↔ (if o then aF else aG) (v x) (v y) := by
  cases o <;> simp [kFO]

@[simp] theorem realize_kSame {x y : α} : (kSame x y).Realize v ↔ SameR aOne (v x) (v y) := by
  simp [kSame, SameR]

@[simp] theorem realize_kLetter {c : Bool} {x : α} :
    (kLetter c x).Realize v ↔ LetterR aOne c (v x) := by
  cases c <;> simp [kLetter, LetterR]

@[simp] theorem realize_kIB {s p : α} : (kIB s p).Realize v ↔ IBR aLe aDl (v s) (v p) := by
  simp only [kIB, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_not, realize_kDl, realize_kLt, realize_kLe, forall_fin1, Sum.elim_inl,
    Sum.elim_inr, IBR]

@[simp] theorem realize_kFirstDl {s : α} :
    (kFirstDl s).Realize v ↔ FirstDlR aLe aDl (v s) := by
  simp only [kFirstDl, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    realize_kDl, realize_kLe, forall_fin1, Sum.elim_inl, Sum.elim_inr, FirstDlR]

@[simp] theorem realize_kPred {o : Bool} {p' p : α} :
    (kPred o p' p).Realize v ↔ PredR (LtO aLe o) aP (v p') (v p) := by
  simp only [kPred, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_not, realize_kP, realize_kLtO, forall_fin1, Sum.elim_inl, Sum.elim_inr, PredR]

@[simp] theorem realize_kPredL {p' p : α} :
    (kPredL p' p).Realize v ↔ PredR (LtR aLe) aP (v p') (v p) := by
  simp only [kPredL, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_not, realize_kP, realize_kLt, forall_fin1, Sum.elim_inl, Sum.elim_inr, PredR]

@[simp] theorem realize_kFirst {o : Bool} {p : α} :
    (kFirst o p).Realize v ↔ FirstR (LtO aLe o) aP (v p) := by
  simp only [kFirst, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_not, realize_kP, realize_kLtO, forall_fin1, Sum.elim_inl, Sum.elim_inr, FirstR]

@[simp] theorem realize_kLast {p : α} : (kLast p).Realize v ↔ LastR (LtR aLe) aP (v p) := by
  simp only [kLast, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_not, realize_kP, realize_kLt, forall_fin1, Sum.elim_inl, Sum.elim_inr, LastR]

theorem realize_kGreedy (o : Bool) :
    A ⊨ kGreedy o ↔ GreedyF (aLe (A := A)) aDl aOne o aP (if o then aF else aG) := by
  simp only [kGreedy, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_not, Formula.realize_equal,
    Term.realize_var, forall_fin1, exists_fin1, Sum.elim_inl, Sum.elim_inr,
    realize_kFO, realize_kP, realize_kSame, realize_kIB, realize_kDl, realize_kFirst,
    realize_kLtO, realize_kPred, GreedyF]

theorem realize_kMax (c : Bool) : A ⊨ kMax c ↔ MaxC (aLe (A := A)) aDl aOne c aP aF aG := by
  simp only [kMax, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_not,
    forall_fin1, exists_fin1, Sum.elim_inl, Sum.elim_inr,
    realize_kP, realize_kDl, realize_kIB, realize_kLetter, realize_kG, realize_kLt,
    realize_kPredL, realize_kF, realize_kLast, MaxC]

/-- **The kernel says `KSemF`.** -/
theorem realize_kernel : A ⊨ kernel ↔ KSemF (aLe (A := A)) aDl aOne aP aF aG := by
  have h1 := realize_kGreedy (A := A) true
  have h2 := realize_kGreedy (A := A) false
  have h3 := realize_kMax (A := A) false
  have h4 := realize_kMax (A := A) true
  simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
  simp only [kernel, Sentence.Realize, Formula.realize_inf] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]
  simp only [Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp,
    Formula.realize_inf, forall_fin1, exists_fin1, Sum.elim_inl, Sum.elim_inr, realize_kP,
    realize_kFirstDl, realize_kIB, realize_kF, KSemF]

end Realize

end MCSProof
