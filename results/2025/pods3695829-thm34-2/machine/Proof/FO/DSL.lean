import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.TransitiveClosure
import CslibFrontier.Logics.FirstOrder.Operator.Quantifiers

/-!
# A small FO(TC) formula library over word structures

Words are ordered structures with one unary relation `Bit`. Formulas are built with explicit
variable names; every builder comes with its meaning.
-/

namespace WM.FO
open FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Operator

inductive WRel : ℕ → Type
  | bit : WRel 1

def Lw : Language := ⟨fun _ => Empty, WRel⟩

instance : Lw.IsRelational := fun _ => (inferInstanceAs (IsEmpty Empty))

def vw : Vocabulary Lw where
  count := 1
  symbol :=
    { toFun := fun _ => ⟨1, WRel.bit⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun ⟨_, .bit⟩ => rfl }

abbrev LO := Ordered.language Lw
abbrev F (α : Type) := Operator.Formula LO TC.shape [] α

variable (M : Ordered.Structure Lw)

/-- Truth in an ordered word structure. -/
def Sat {α : Type} (φ : F α) (v : α → M) : Prop :=
  φ.Realize (M := M) TC.interpretation RelEnv.empty v

/-- The input relation. -/
def B (x : M) : Prop := Structure.RelMap (L := Lw) WRel.bit ![x]

variable {M}

/-! ### Atoms -/

def bitA : F (Fin 1) :=
  .ofFO (Relations.formula₁ ((LHom.sumInl : Lw →ᴸ LO).onRelation WRel.bit) (Term.var 0))
def leA : F (Fin 2) := .ofFO (Ordered.le Lw (Term.var 0) (Term.var 1))
def eqA : F (Fin 2) := .ofFO (Term.equal (Term.var 0) (Term.var 1))
def zeroA : F (Fin 1) := .ofFO (Term.equal (Term.var 0) (Ordered.zero Lw))
def maxA : F (Fin 1) := .ofFO (Term.equal (Term.var 0) (Ordered.max Lw))
def trueF {α : Type} : F α := .ofFO ⊤
def falseF {α : Type} : F α := .ofFO ⊥

@[simp] theorem sat_bitA (v : Fin 1 → M) : Sat M bitA v ↔ B M (v 0) := by
  unfold Sat bitA B
  simp only [Formula.realize_ofFO, Formula.realize_rel₁, Term.realize_var]
  change Structure.RelMap (L := Lw) WRel.bit _ ↔ _
  congr! 1

@[simp] theorem sat_leA (v : Fin 2 → M) : Sat M leA v ↔ v 0 ≤ v 1 := by
  unfold Sat leA
  simp only [Formula.realize_ofFO, Ordered.realize_le, Term.realize_var]

@[simp] theorem sat_eqA (v : Fin 2 → M) : Sat M eqA v ↔ v 0 = v 1 := by
  unfold Sat eqA
  simp only [Formula.realize_ofFO, Formula.realize_equal, Term.realize_var]

@[simp] theorem sat_zeroA (v : Fin 1 → M) : Sat M zeroA v ↔ (v 0).val = 0 := by
  unfold Sat zeroA
  simp only [Formula.realize_ofFO, Formula.realize_equal, Term.realize_var]
  rw [← Fin.val_inj, Ordered.realize_zero_val]

@[simp] theorem sat_maxA (v : Fin 1 → M) : Sat M maxA v ↔ (v 0).val = M.size - 1 := by
  unfold Sat maxA
  simp only [Formula.realize_ofFO, Formula.realize_equal, Term.realize_var]
  rw [← Fin.val_inj, Ordered.realize_max_val]

@[simp] theorem sat_trueF {α : Type} (v : α → M) : Sat M (trueF : F α) v := by
  unfold Sat trueF; simp

@[simp] theorem sat_falseF {α : Type} (v : α → M) : ¬ Sat M (falseF : F α) v := by
  unfold Sat falseF; simp

/-! ### Connectives -/

/-- Substitute variables. -/
def ap {α β : Type} (φ : F α) (f : α → β) : F β := φ.relabel f

@[simp] theorem sat_ap {α β : Type} (φ : F α) (f : α → β) (v : β → M) :
    Sat M (ap φ f) v ↔ Sat M φ (v ∘ f) := by
  unfold Sat ap; simp only [Operator.Formula.realize_relabel]

def notF {α : Type} (φ : F α) : F α := .neg φ
def andF {α : Type} (φ ψ : F α) : F α := .conj φ ψ
def orF {α : Type} (φ ψ : F α) : F α := .neg (.conj (.neg φ) (.neg ψ))
def impF {α : Type} (φ ψ : F α) : F α := .neg (.conj φ (.neg ψ))
def iffF {α : Type} (φ ψ : F α) : F α := andF (impF φ ψ) (impF ψ φ)
def exF {α : Type} (φ : F (Option α)) : F α := .ex φ
def allF {α : Type} (φ : F (Option α)) : F α := .neg (.ex (.neg φ))
def exsF {α : Type} (n : ℕ) (φ : F (α ⊕ Fin n)) : F α := φ.exs n

@[simp] theorem sat_notF {α : Type} (φ : F α) (v : α → M) : Sat M (notF φ) v ↔ ¬ Sat M φ v :=
  Iff.rfl
@[simp] theorem sat_andF {α : Type} (φ ψ : F α) (v : α → M) :
    Sat M (andF φ ψ) v ↔ Sat M φ v ∧ Sat M ψ v := Iff.rfl
@[simp] theorem sat_orF {α : Type} (φ ψ : F α) (v : α → M) :
    Sat M (orF φ ψ) v ↔ Sat M φ v ∨ Sat M ψ v := by
  unfold Sat orF; simp only [Formula.realize_neg, Formula.realize_conj]; tauto
@[simp] theorem sat_impF {α : Type} (φ ψ : F α) (v : α → M) :
    Sat M (impF φ ψ) v ↔ (Sat M φ v → Sat M ψ v) := by
  unfold Sat impF; simp only [Formula.realize_neg, Formula.realize_conj]; tauto
@[simp] theorem sat_iffF {α : Type} (φ ψ : F α) (v : α → M) :
    Sat M (iffF φ ψ) v ↔ (Sat M φ v ↔ Sat M ψ v) := by
  simp only [iffF, sat_andF, sat_impF]; tauto
@[simp] theorem sat_exF {α : Type} (φ : F (Option α)) (v : α → M) :
    Sat M (exF φ) v ↔ ∃ x, Sat M φ (Option.elim · x v) := Iff.rfl
@[simp] theorem sat_allF {α : Type} (φ : F (Option α)) (v : α → M) :
    Sat M (allF φ) v ↔ ∀ x, Sat M φ (Option.elim · x v) := by
  unfold Sat allF; simp only [Formula.realize_neg, Formula.realize_ex]; push Not; rfl
@[simp] theorem sat_exsF {α : Type} (n : ℕ) (φ : F (α ⊕ Fin n)) (v : α → M) :
    Sat M (exsF n φ) v ↔ ∃ xs : Fin n → M, Sat M φ (Sum.elim v xs) := by
  unfold Sat exsF; exact Formula.realize_exs _ _ _ _ _

/-- Finite conjunction over a list. -/
def conjL {α β : Type} : List β → (β → F α) → F α
  | [], _ => trueF
  | b :: l, f => andF (f b) (conjL l f)

/-- Finite disjunction over a list. -/
def disjL {α β : Type} : List β → (β → F α) → F α
  | [], _ => falseF
  | b :: l, f => orF (f b) (disjL l f)

@[simp] theorem sat_conjL {α β : Type} (l : List β) (f : β → F α) (v : α → M) :
    Sat M (conjL l f) v ↔ ∀ b ∈ l, Sat M (f b) v := by
  induction l with
  | nil => simp [conjL]
  | cons b l ih => simp [conjL, ih]

@[simp] theorem sat_disjL {α β : Type} (l : List β) (f : β → F α) (v : α → M) :
    Sat M (disjL l f) v ↔ ∃ b ∈ l, Sat M (f b) v := by
  induction l with
  | nil => simp [disjL]
  | cons b l ih => simp [disjL, ih]

/-! ### Variable helpers -/

@[simp] theorem comp_vec1 {A B : Type*} (f : A → B) (a : A) : f ∘ ![a] = ![f a] := by
  funext i; fin_cases i; rfl
@[simp] theorem comp_vec2 {A B : Type*} (f : A → B) (a b : A) : f ∘ ![a, b] = ![f a, f b] := by
  funext i; fin_cases i <;> rfl

theorem comp_elim_some {α : Type} (v : α → M) (x : M) :
    (Option.elim · x v) ∘ some = v := rfl

/-! ### Arithmetic on positions -/

def ltA : F (Fin 2) := andF leA (notF eqA)

@[simp] theorem sat_ltA (v : Fin 2 → M) : Sat M ltA v ↔ v 0 < v 1 := by
  simp [ltA, lt_iff_le_and_ne]

/-- `y = x + 1`. -/
def succA : F (Fin 2) :=
  andF ltA (notF (exF (andF (ap ltA ![some 0, none]) (ap ltA ![none, some 1]))))

@[simp] theorem sat_succA (v : Fin 2 → M) : Sat M succA v ↔ (v 1).val = (v 0).val + 1 := by
  simp only [succA, sat_andF, sat_ltA, sat_notF, sat_exF, sat_ap, not_exists]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    have hlt : (v 0).val + 1 < (v 1).val := by
      have : (v 0).val < (v 1).val := h1; omega
    refine h2 ⟨(v 0).val + 1, by omega⟩ ⟨?_, ?_⟩
    · simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Option.elim,
        Fin.lt_def]
      omega
    · simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Option.elim,
        Fin.lt_def]
      omega
  · intro h
    refine ⟨by rw [Fin.lt_def]; omega, fun x ⟨hx1, hx2⟩ => ?_⟩
    simp only [Function.comp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Option.elim] at hx1 hx2
    rw [Fin.lt_def] at hx1 hx2
    omega

/-- `y = x + c`. -/
def addA : ℕ → F (Fin 2)
  | 0 => eqA
  | c + 1 => exF (andF (ap succA ![some 0, none]) (ap (addA c) ![none, some 1]))

@[simp] theorem sat_addA (c : ℕ) (v : Fin 2 → M) :
    Sat M (addA c) v ↔ (v 1).val = (v 0).val + c := by
  induction c generalizing v with
  | zero => simp [addA, Fin.val_inj]; exact eq_comm
  | succ c ih =>
    simp only [addA, sat_exF, sat_andF, sat_ap, sat_succA, ih]
    simp only [Function.comp, Matrix.cons_val_zero, Matrix.cons_val_one, Option.elim]
    constructor
    · rintro ⟨x, h1, h2⟩; omega
    · intro h
      exact ⟨⟨(v 0).val + 1, by have := (v 1).isLt; omega⟩, rfl, by simp; omega⟩

/-! ### Transitive closure on single positions -/

def v2 {α : Type} (x y : α) : Fin 2 → α := ![x, y]

/-- Reflexive-transitive closure of a binary relation given by a body formula, whose variables
`inr 0` and `inr 1` are the source and the target. -/
def tc1 {α : Type} (body : F (α ⊕ Fin 2)) (x y : α) : F α :=
  TC.tc (k := 1) body (TC.pair ![Term.var x] ![Term.var y])

theorem pair_one {A : Type} (a b : A) : TC.pair ![a] ![b] = ![a, b] := by
  funext i; fin_cases i <;> rfl

theorem sat_tc1 {α : Type} (body : F (α ⊕ Fin 2)) (x y : α) (v : α → M) :
    Sat M (tc1 body x y) v ↔
      Relation.ReflTransGen (fun a b : M => Sat M body (Sum.elim v ![a, b])) (v x) (v y) := by
  unfold Sat tc1
  rw [TC.realize_tc_pair]
  have e : ∀ a : Fin 1 → M, a = ![a 0] := fun a => by funext i; fin_cases i; rfl
  constructor
  · intro h
    have key : ∀ a b : Fin 1 → M, Relation.ReflTransGen (fun us vs =>
        Operator.Formula.Realize TC.interpretation body (fun {k} => RelEnv.empty)
          (Sum.elim v (TC.pair us vs))) a b →
        Relation.ReflTransGen (fun a b : M => Sat M body (Sum.elim v ![a, b])) (a 0) (b 0) := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | tail _ hbc ih =>
        refine ih.tail ?_
        rename_i b c _
        rw [e b, e c, pair_one] at hbc
        exact hbc
    exact key _ _ h
  · intro h
    have key : ∀ a b : M, Relation.ReflTransGen (fun a b : M => Sat M body (Sum.elim v ![a, b]))
        a b → Relation.ReflTransGen (fun us vs =>
        Operator.Formula.Realize TC.interpretation body (fun {k} => RelEnv.empty)
          (Sum.elim v (TC.pair us vs))) ![a] ![b] := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | tail _ hbc ih =>
        refine ih.tail ?_
        change Operator.Formula.Realize TC.interpretation body _ _
        rw [pair_one]; exact hbc
    have := key _ _ h
    convert this using 2 <;> (rename_i i; fin_cases i; rfl)

/-- Reflexive-transitive closure on `k`-tuples, with the body variables named by `lft` and `rgt`. -/
def lft {α : Type} {k : ℕ} (i : Fin k) : α ⊕ Fin (2 * k) :=
  Sum.inr (Fin.cast (Nat.two_mul k).symm (Fin.castAdd k i))
def rgt {α : Type} {k : ℕ} (i : Fin k) : α ⊕ Fin (2 * k) :=
  Sum.inr (Fin.cast (Nat.two_mul k).symm (Fin.natAdd k i))

def tcK {α : Type} {k : ℕ} (body : F (α ⊕ Fin (2 * k))) (xs ys : Fin k → α) : F α :=
  TC.tc body (TC.pair (fun i => Term.var (xs i)) (fun i => Term.var (ys i)))

@[simp] theorem elim_lft {α : Type} {k : ℕ} (v : α → M) (xs ys : Fin k → M) (i : Fin k) :
    Sum.elim v (TC.pair xs ys) (lft i) = xs i := by
  simp only [lft, Sum.elim_inr]
  have := congrFun (TC.left_pair xs ys) i
  simpa [TC.left] using this

@[simp] theorem elim_rgt {α : Type} {k : ℕ} (v : α → M) (xs ys : Fin k → M) (i : Fin k) :
    Sum.elim v (TC.pair xs ys) (rgt i) = ys i := by
  simp only [rgt, Sum.elim_inr]
  have := congrFun (TC.right_pair xs ys) i
  simpa [TC.right] using this

theorem sat_tcK {α : Type} {k : ℕ} (body : F (α ⊕ Fin (2 * k))) (xs ys : Fin k → α)
    (v : α → M) :
    Sat M (tcK body xs ys) v ↔
      Relation.ReflTransGen (fun as bs : Fin k → M => Sat M body (Sum.elim v (TC.pair as bs)))
        (v ∘ xs) (v ∘ ys) := by
  unfold Sat tcK
  rw [TC.realize_tc_pair]
  rfl

end WM.FO
