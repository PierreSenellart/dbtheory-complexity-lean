import Proof.Sem
import Spec

/-!
# First-order formulas over words, with guessed alignment relations

The vocabulary of the kernel is `lang` expanded by one second-order block (`blockB b`):
three binary alignment relations and, for each `m ≤ b`, an `(m+2)`-ary relation (a
homomorphism from the product of `e_q` with `m` positive examples).

Formulas are interpreted on the canonical structure of a word `w` (universe
`Fin w.length`); `Sat` is their satisfaction.
-/

set_option linter.style.haveILetI false

noncomputable section

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec Classical

/-- The second-order block. -/
@[reducible] def blockB (b : ℕ) : SOBlock where
  ι := Fin 3 ⊕ Fin (b + 1)
  arity := fun i => match i with
    | .inl _ => 2
    | .inr m => m.val + 2

/-- The vocabulary of the kernel. -/
abbrev Lk (b : ℕ) : FirstOrder.Language.{0, 0} := lang.sum (blockB b).lang

/-- The relations of the canonical structure of a word. -/
def canonRel (w : List Letter) : ∀ {n}, Rel n → (Fin n → Fin w.length) → Prop
  | _, .letter c => fun x => w.get (x 0) = c
  | _, .lt => fun x => x 0 < x 1

/-- The canonical structure of a word: its positions, ordered, with their letters. -/
@[instance_reducible] def canonStr (w : List Letter) : lang.Structure (Fin w.length) where
  funMap f := isEmptyElim f
  RelMap R x := canonRel w R x

/-- The structure of the kernel vocabulary on the positions of `w`. -/
@[reducible] def M (b : ℕ) (w : List Letter) (ρ : (blockB b).Assignment (Fin w.length)) :
    (Lk b).Structure (Fin w.length) :=
  @sumStructure lang (blockB b).lang _ (canonStr w) ((blockB b).structure ρ)

section Sat

variable {b : ℕ} {w : List Letter} {ρ : (blockB b).Assignment (Fin w.length)}

/-- Satisfaction of a kernel formula on the positions of `w`. -/
def Sat (b : ℕ) (w : List Letter) (ρ : (blockB b).Assignment (Fin w.length)) {α : Type}
    (φ : (Lk b).Formula α) (v : α → Fin w.length) : Prop :=
  @Formula.Realize (Lk b) (Fin w.length) (M b w ρ) α φ v

variable {α : Type}

/-! ### Atomic formulas -/

/-- `x` carries the letter `c`. -/
def letF (c : Letter) (x : α) : (Lk b).Formula α :=
  Relations.formula₁ (Sum.inl (Rel.letter c) : (Lk b).Relations 1) (Term.var x)

/-- `x < y`. -/
def ltF (x y : α) : (Lk b).Formula α :=
  Relations.formula₂ (Sum.inl Rel.lt : (Lk b).Relations 2) (Term.var x) (Term.var y)

/-- `x = y`. -/
def eqF (x y : α) : (Lk b).Formula α := Term.equal (Term.var x) (Term.var y)

/-- The alignment relation `k`. -/
def alF (k : Fin 3) (x y : α) : (Lk b).Formula α :=
  Relations.formula₂ (Sum.inr ⟨Sum.inl k, rfl⟩ : (Lk b).Relations 2) (Term.var x) (Term.var y)

/-- The homomorphism relation for `m` positive examples. -/
def homF (m : Fin (b + 1)) (xs : Fin (m.val + 2) → α) : (Lk b).Formula α :=
  Relations.formula (Sum.inr ⟨Sum.inr m, rfl⟩ : (Lk b).Relations (m.val + 2))
    fun i => Term.var (xs i)

/-- Existential quantification of one variable. -/
def exF (φ : (Lk b).Formula (α ⊕ Unit)) : (Lk b).Formula α := Formula.iExs Unit φ

/-- Universal quantification of one variable. -/
def allF (φ : (Lk b).Formula (α ⊕ Unit)) : (Lk b).Formula α := Formula.iAlls Unit φ

theorem lt_val (i : Fin w.length) : lt w i = w.get i := by
  rw [lt_eq_getElem w i i.2]; rfl

@[simp] theorem sat_letF (c : Letter) (x : α) (v : α → Fin w.length) :
    Sat b w ρ (letF c x) v ↔ lt w (v x) = c := by
  rw [lt_val]; exact Iff.rfl

@[simp] theorem sat_ltF (x y : α) (v : α → Fin w.length) :
    Sat b w ρ (ltF x y) v ↔ (v x : ℕ) < v y := Iff.rfl

@[simp] theorem sat_eqF (x y : α) (v : α → Fin w.length) :
    Sat b w ρ (eqF x y) v ↔ v x = v y := Iff.rfl

@[simp] theorem sat_alF (k : Fin 3) (x y : α) (v : α → Fin w.length) :
    Sat b w ρ (alF k x y) v ↔ ρ (Sum.inl k) ![v x, v y] := by
  unfold Sat alF
  change ρ (Sum.inl k) _ ↔ _
  refine iff_of_eq (congrArg _ (funext fun j => ?_))
  fin_cases j <;> rfl

@[simp] theorem sat_homF (m : Fin (b + 1)) (xs : Fin (m.val + 2) → α) (v : α → Fin w.length) :
    Sat b w ρ (homF m xs) v ↔ ρ (Sum.inr m) (v ∘ xs) := by
  exact Iff.rfl

@[simp] theorem sat_inf (φ ψ : (Lk b).Formula α) (v : α → Fin w.length) :
    Sat b w ρ (φ ⊓ ψ) v ↔ Sat b w ρ φ v ∧ Sat b w ρ ψ v := by
  unfold Sat; letI := M b w ρ; exact Formula.realize_inf

@[simp] theorem sat_sup (φ ψ : (Lk b).Formula α) (v : α → Fin w.length) :
    Sat b w ρ (φ ⊔ ψ) v ↔ Sat b w ρ φ v ∨ Sat b w ρ ψ v := by
  unfold Sat; letI := M b w ρ; exact Formula.realize_sup

@[simp] theorem sat_not (φ : (Lk b).Formula α) (v : α → Fin w.length) :
    Sat b w ρ (∼φ) v ↔ ¬ Sat b w ρ φ v := by
  unfold Sat; letI := M b w ρ; exact Formula.realize_not

@[simp] theorem sat_imp (φ ψ : (Lk b).Formula α) (v : α → Fin w.length) :
    Sat b w ρ (φ.imp ψ) v ↔ (Sat b w ρ φ v → Sat b w ρ ψ v) := by
  unfold Sat; letI := M b w ρ; exact Formula.realize_imp

@[simp] theorem sat_iff (φ ψ : (Lk b).Formula α) (v : α → Fin w.length) :
    Sat b w ρ (φ.iff ψ) v ↔ (Sat b w ρ φ v ↔ Sat b w ρ ψ v) := by
  unfold Sat; letI := M b w ρ; exact Formula.realize_iff

@[simp] theorem sat_top (v : α → Fin w.length) : Sat b w ρ (⊤ : (Lk b).Formula α) v ↔ True := by
  unfold Sat; letI := M b w ρ; exact Formula.realize_top

@[simp] theorem sat_bot (v : α → Fin w.length) : Sat b w ρ (⊥ : (Lk b).Formula α) v ↔ False := by
  unfold Sat; letI := M b w ρ; exact Formula.realize_bot

@[simp] theorem sat_exF (φ : (Lk b).Formula (α ⊕ Unit)) (v : α → Fin w.length) :
    Sat b w ρ (exF φ) v ↔ ∃ y : Fin w.length, Sat b w ρ φ (Sum.elim v fun _ => y) := by
  unfold Sat exF; letI := M b w ρ
  rw [Formula.realize_iExs]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i (), ?_⟩
    have : i = fun _ => i () := funext fun u => rfl
    rw [this] at hi; exact hi
  · rintro ⟨y, hy⟩; exact ⟨_, hy⟩

@[simp] theorem sat_allF (φ : (Lk b).Formula (α ⊕ Unit)) (v : α → Fin w.length) :
    Sat b w ρ (allF φ) v ↔ ∀ y : Fin w.length, Sat b w ρ φ (Sum.elim v fun _ => y) := by
  unfold Sat allF; letI := M b w ρ
  rw [Formula.realize_iAlls]
  constructor
  · intro h y; exact h _
  · intro h i
    have : i = fun _ => i () := funext fun u => rfl
    rw [this]; exact h _

@[simp] theorem sat_iExs {β : Type} [Finite β] (φ : (Lk b).Formula (α ⊕ β))
    (v : α → Fin w.length) :
    Sat b w ρ (Formula.iExs β φ) v ↔ ∃ i : β → Fin w.length, Sat b w ρ φ (Sum.elim v i) := by
  unfold Sat; letI := M b w ρ; exact Formula.realize_iExs

@[simp] theorem sat_iAlls {β : Type} [Finite β] (φ : (Lk b).Formula (α ⊕ β))
    (v : α → Fin w.length) :
    Sat b w ρ (Formula.iAlls β φ) v ↔ ∀ i : β → Fin w.length, Sat b w ρ φ (Sum.elim v i) := by
  unfold Sat; letI := M b w ρ; exact Formula.realize_iAlls

@[simp] theorem sat_iInf {β : Type} [Finite β] (f : β → (Lk b).Formula α)
    (v : α → Fin w.length) :
    Sat b w ρ (Formula.iInf f) v ↔ ∀ i, Sat b w ρ (f i) v := by
  unfold Sat; letI := M b w ρ; exact Formula.realize_iInf

@[simp] theorem sat_iSup {β : Type} [Finite β] (f : β → (Lk b).Formula α)
    (v : α → Fin w.length) :
    Sat b w ρ (Formula.iSup f) v ↔ ∃ i, Sat b w ρ (f i) v := by
  unfold Sat; letI := M b w ρ; exact Formula.realize_iSup

end Sat

/-! ### Quantifiers below a position -/

theorem fin_forall_lt {n m : ℕ} (hm : m ≤ n) {P : ℕ → Prop} :
    (∀ j : Fin n, (j : ℕ) < m → P j) ↔ ∀ j < m, P j :=
  ⟨fun h j hj => h ⟨j, by omega⟩ hj, fun h j hj => h j hj⟩

theorem fin_exists_lt {n m : ℕ} (hm : m ≤ n) {P : ℕ → Prop} :
    (∃ j : Fin n, (j : ℕ) < m ∧ P j) ↔ ∃ j < m, P j :=
  ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, h⟩, fun ⟨j, hj, h⟩ => ⟨⟨j, by omega⟩, hj, h⟩⟩

end Proof

end
