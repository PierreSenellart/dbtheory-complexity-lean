import Problem

/-!
# Shapes of operator sequences

A sequence of temporal operators `O*` evaluated at `t` looks for a time `t'` in a set of one of
four forms: `{t + c}`, `[t + c, ∞)`, `(-∞, t + c]` or `ℤ`.
-/

namespace Proof
open Problem

inductive Shape where
  | exact (c : ℤ)
  | ge (c : ℤ)
  | le (c : ℤ)
  | any
  deriving DecidableEq

namespace Shape

def sem (P : ℤ → Prop) : Shape → ℤ → Prop
  | .exact c, t => P (t + c)
  | .ge c, t => ∃ t', t + c ≤ t' ∧ P t'
  | .le c, t => ∃ t', t' ≤ t + c ∧ P t'
  | .any, _ => ∃ t', P t'

def shift (d : ℤ) : Shape → Shape
  | .exact c => .exact (c + d)
  | .ge c => .ge (c + d)
  | .le c => .le (c + d)
  | .any => .any

def fut : Shape → Shape
  | .exact c => .ge (c + 1)
  | .ge c => .ge (c + 1)
  | .le _ => .any
  | .any => .any

def pst : Shape → Shape
  | .exact c => .le (c - 1)
  | .le c => .le (c - 1)
  | .ge _ => .any
  | .any => .any

/-- The absolute value of the offset. -/
def off : Shape → ℕ
  | .exact c => c.natAbs
  | .ge c => c.natAbs
  | .le c => c.natAbs
  | .any => 0

theorem sem_shift (P : ℤ → Prop) (s : Shape) (d t : ℤ) :
    (s.shift d).sem P t ↔ s.sem P (t + d) := by
  cases s with
  | exact c => simp only [shift, sem]; rw [show t + (c + d) = t + d + c by ring]
  | ge c =>
    simp only [shift, sem]
    constructor <;> rintro ⟨t', h1, h2⟩ <;> exact ⟨t', by linarith, h2⟩
  | le c =>
    simp only [shift, sem]
    constructor <;> rintro ⟨t', h1, h2⟩ <;> exact ⟨t', by linarith, h2⟩
  | any => exact Iff.rfl

theorem sem_fut (P : ℤ → Prop) (s : Shape) (t : ℤ) :
    s.fut.sem P t ↔ ∃ t', t < t' ∧ s.sem P t' := by
  cases s with
  | exact c =>
    simp only [fut, sem]
    constructor
    · rintro ⟨u, hu, hP⟩; exact ⟨u - c, by linarith, by simpa using hP⟩
    · rintro ⟨t', ht, hP⟩; exact ⟨t' + c, by linarith, hP⟩
  | ge c =>
    simp only [fut, sem]
    constructor
    · rintro ⟨u, hu, hP⟩; exact ⟨t + 1, by linarith, u, by linarith, hP⟩
    · rintro ⟨t', ht, u, hu, hP⟩; exact ⟨u, by linarith, hP⟩
  | le c =>
    simp only [fut, sem]
    constructor
    · rintro ⟨u, hP⟩
      exact ⟨max (t + 1) (u - c), by omega, u, by omega, hP⟩
    · rintro ⟨t', _, u, _, hP⟩; exact ⟨u, hP⟩
  | any =>
    simp only [fut, sem]
    constructor
    · rintro ⟨u, hP⟩; exact ⟨t + 1, by linarith, u, hP⟩
    · rintro ⟨_, _, u, hP⟩; exact ⟨u, hP⟩

theorem sem_pst (P : ℤ → Prop) (s : Shape) (t : ℤ) :
    s.pst.sem P t ↔ ∃ t', t' < t ∧ s.sem P t' := by
  cases s with
  | exact c =>
    simp only [pst, sem]
    constructor
    · rintro ⟨u, hu, hP⟩; exact ⟨u - c, by linarith, by simpa using hP⟩
    · rintro ⟨t', ht, hP⟩; exact ⟨t' + c, by linarith, hP⟩
  | le c =>
    simp only [pst, sem]
    constructor
    · rintro ⟨u, hu, hP⟩; exact ⟨t - 1, by linarith, u, by linarith, hP⟩
    · rintro ⟨t', ht, u, hu, hP⟩; exact ⟨u, by linarith, hP⟩
  | ge c =>
    simp only [pst, sem]
    constructor
    · rintro ⟨u, hP⟩
      exact ⟨min (t - 1) (u - c), by omega, u, by omega, hP⟩
    · rintro ⟨t', _, u, _, hP⟩; exact ⟨u, hP⟩
  | any =>
    simp only [pst, sem]
    constructor
    · rintro ⟨u, hP⟩; exact ⟨t - 1, by linarith, u, hP⟩
    · rintro ⟨_, _, u, hP⟩; exact ⟨u, hP⟩

theorem sem_mono {P Q : ℤ → Prop} (h : ∀ t, P t → Q t) (s : Shape) (t : ℤ) :
    s.sem P t → s.sem Q t := by
  cases s <;> simp only [sem]
  · exact h _
  · rintro ⟨t', h1, h2⟩; exact ⟨t', h1, h _ h2⟩
  · rintro ⟨t', h1, h2⟩; exact ⟨t', h1, h _ h2⟩
  · rintro ⟨t', h2⟩; exact ⟨t', h _ h2⟩

end Shape

/-- The shape of a sequence of operators. -/
def shape : List Op → Shape
  | [] => .exact 0
  | .next :: os => (shape os).shift 1
  | .prev :: os => (shape os).shift (-1)
  | .future :: os => (shape os).fut
  | .past :: os => (shape os).pst

theorem evalOps_iff (P : ℤ → Prop) (ops : List Op) (t : ℤ) :
    evalOps P ops t ↔ (shape ops).sem P t := by
  induction ops generalizing t with
  | nil => simp [evalOps, shape, Shape.sem]
  | cons o os ih =>
    cases o with
    | next => simp only [evalOps, shape, Shape.sem_shift, ih]
    | prev => simp only [evalOps, shape, Shape.sem_shift, ih]; rfl
    | future => simp only [evalOps, shape, Shape.sem_fut, ih]
    | past => simp only [evalOps, shape, Shape.sem_pst, ih]

theorem off_shape_le (ops : List Op) : (shape ops).off ≤ ops.length := by
  induction ops with
  | nil => simp [shape, Shape.off]
  | cons o os ih =>
    cases o <;> simp only [shape, List.length_cons] <;>
      cases h : shape os <;> rw [h] at ih <;>
      simp only [Shape.shift, Shape.fut, Shape.pst, Shape.off] at ih ⊢ <;> omega

end Proof
