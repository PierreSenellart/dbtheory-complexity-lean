import Proof.Fit
import DescriptiveComplexity.Exponential.Classes
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary

/-!
# Membership: the expansion's vocabulary, block and points

The complement of the problem is NP read over an exponential expansion. Its points are the
elements of the instance, the functions on the positive examples (the elements of the
product of the positive examples, and the choices of a fact in each of them), and the
functions on the instance (the selections of the values at the positions of an atom).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Proof
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity Spec

/-- The vocabulary of the expanded structure. -/
fo_language ME with me where
  isEl : 1
  isFn : 1
  isSel : 1
  bad : 1
  neg : 1
  headPos : 1
  hasEnt : 2
  pf : 2
  argOf : 3
  app : 3
  argTup : 3
  vc2 : 5
  conc : 3

/-- The block: one binary relation variable. -/
abbrev bB : SOBlock where
  ι := Unit
  arity := fun _ => 2

/-- The binary relation variable of the block. -/
def bR : bB.lang.Relations 2 := ⟨(), rfl⟩

/-- The tags of the points. -/
inductive MT
  | el | fn | sel
  deriving DecidableEq

instance : Finite MT :=
  Finite.of_injective (fun t : MT => match t with | .el => (0 : Fin 3) | .fn => 1 | .sel => 2)
    (by intro a b h; cases a <;> cases b <;> simp_all)

section Points

variable {A : Type} [Spec.L.Structure A]

/-- The relation of an assignment. -/
def RA (ρ : bB.Assignment A) (x y : A) : Prop := ρ () ![x, y]

/-- An element. -/
def IsElA (ρ : bB.Assignment A) : Prop := ∃ a, ∀ x y, RA ρ x y ↔ (x = a ∧ y = a)

/-- A function on the positive examples. -/
def IsFnA (ρ : bB.Assignment A) : Prop :=
  (∀ x y, RA ρ x y → IsPos x) ∧ (∀ x, IsPos x → ∃ y, RA ρ x y) ∧
    (∀ x y y', RA ρ x y → RA ρ x y' → y = y')

/-- A function on the instance. -/
def IsSelA (ρ : bB.Assignment A) : Prop :=
  (∀ x, ∃ y, RA ρ x y) ∧ (∀ x y y', RA ρ x y → RA ρ x y' → y = y')

/-- The domain condition of a point. -/
def DomA : MT → bB.Assignment A → Prop
  | .el, ρ => IsElA ρ
  | .fn, ρ => IsFnA ρ
  | .sel, ρ => IsSelA ρ

/-- The assignment of an element. -/
def elA (a : A) : bB.Assignment A := fun _ w => w 0 = a ∧ w 1 = a

/-- The assignment of a function on the positive examples. -/
def fnA (f : PosT A → A) : bB.Assignment A := fun _ w => ∃ h : IsPos (w 0), w 1 = f ⟨w 0, h⟩

/-- The assignment of a function on the instance. -/
def selA (s : A → A) : bB.Assignment A := fun _ w => w 1 = s (w 0)

@[simp] theorem RA_elA (a x y : A) : RA (elA a) x y ↔ (x = a ∧ y = a) := by
  simp [RA, elA]

@[simp] theorem RA_fnA (f : PosT A → A) (x y : A) :
    RA (fnA f) x y ↔ ∃ h : IsPos x, y = f ⟨x, h⟩ := by
  simp [RA, fnA]

@[simp] theorem RA_selA (s : A → A) (x y : A) : RA (selA s) x y ↔ y = s x := by
  simp [RA, selA]

theorem assign_ext {ρ σ : bB.Assignment A} (h : ∀ x y, RA ρ x y ↔ RA σ x y) : ρ = σ := by
  funext u w
  have hw : w = ![w 0, w 1] := by
    funext j; fin_cases j <;> rfl
  rw [hw]
  exact propext (h (w 0) (w 1))

theorem isElA_iff (ρ : bB.Assignment A) : IsElA ρ ↔ ∃ a, ρ = elA a := by
  constructor
  · rintro ⟨a, h⟩
    exact ⟨a, assign_ext fun x y => by rw [h, RA_elA]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, fun x y => RA_elA a x y⟩

theorem isFnA_iff (ρ : bB.Assignment A) : IsFnA ρ ↔ ∃ f, ρ = fnA f := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    choose g hg using h2
    refine ⟨fun e => g e.1 e.2, assign_ext fun x y => ?_⟩
    rw [RA_fnA]
    constructor
    · intro h
      exact ⟨h1 x y h, h3 x y _ h (hg x (h1 x y h))⟩
    · rintro ⟨hx, rfl⟩
      exact hg x hx
  · rintro ⟨f, rfl⟩
    refine ⟨fun x y h => ((RA_fnA f x y).mp h).1, fun x hx => ⟨f ⟨x, hx⟩, (RA_fnA f x _).mpr
      ⟨hx, rfl⟩⟩, fun x y y' h h' => ?_⟩
    obtain ⟨_, rfl⟩ := (RA_fnA f x y).mp h
    obtain ⟨_, rfl⟩ := (RA_fnA f x y').mp h'
    rfl

theorem isSelA_iff (ρ : bB.Assignment A) : IsSelA ρ ↔ ∃ s, ρ = selA s := by
  constructor
  · rintro ⟨h1, h2⟩
    choose g hg using h1
    refine ⟨g, assign_ext fun x y => ?_⟩
    rw [RA_selA]
    exact ⟨fun h => h2 x y _ h (hg x), fun h => h ▸ hg x⟩
  · rintro ⟨s, rfl⟩
    exact ⟨fun x => ⟨s x, (RA_selA s x _).mpr rfl⟩, fun x y y' h h' => by
      rw [RA_selA] at h h'; rw [h, h']⟩

theorem elA_inj {a b : A} (h : elA a = elA b) : a = b := by
  have := congrArg (fun ρ => RA ρ a a) h
  simp only [RA_elA, and_self, eq_iff_iff, true_iff] at this
  exact this

theorem fnA_inj {f g : PosT A → A} (h : fnA f = fnA g) : f = g := by
  funext e
  have := congrArg (fun ρ => RA ρ e.1 (f e)) h
  have h1 : RA (fnA f) e.1 (f e) := (RA_fnA f _ _).mpr ⟨e.2, rfl⟩
  rw [this] at h1
  obtain ⟨_, h'⟩ := (RA_fnA g _ _).mp h1
  exact h'

theorem selA_inj {s t : A → A} (h : selA s = selA t) : s = t := by
  funext x
  have := congrArg (fun ρ => RA ρ x (s x)) h
  simp only [RA_selA, eq_iff_iff, true_iff] at this
  exact this

end Points

end Proof
