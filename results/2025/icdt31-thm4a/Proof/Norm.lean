import Problem

/-!
# Normal forms of sequences of temporal operators

A sequence of the operators `○`, `○⁻`, `◇`, `◇⁻` applied to an atom says that
the atom holds at `t + k`, somewhere after `t + k`, somewhere before `t + k`, or
somewhere at all, for an offset `k` bounded by the length of the sequence.
-/

namespace Mem

open Problem

/-- A normalized sequence of temporal operators. -/
inductive NOp
  | pt (k : ℤ)
  | aft (k : ℤ)
  | bef (k : ℤ)
  | any

namespace NOp

/-- The meaning of a normalized sequence. -/
def eval (P : ℤ → Prop) : NOp → ℤ → Prop
  | .pt k, t => P (t + k)
  | .aft k, t => ∃ s, t + k < s ∧ P s
  | .bef k, t => ∃ s, s < t + k ∧ P s
  | .any, _ => ∃ s, P s

/-- Evaluation `c` steps later. -/
def shift (c : ℤ) : NOp → NOp
  | .pt k => .pt (k + c)
  | .aft k => .aft (k + c)
  | .bef k => .bef (k + c)
  | .any => .any

/-- Prefixing by `◇`. -/
def fut : NOp → NOp
  | .pt k => .aft k
  | .aft k => .aft (k + 1)
  | .bef _ => .any
  | .any => .any

/-- Prefixing by `◇⁻`. -/
def pst : NOp → NOp
  | .pt k => .bef k
  | .bef k => .bef (k - 1)
  | .aft _ => .any
  | .any => .any

/-- The offset. -/
def off : NOp → ℤ
  | .pt k => k
  | .aft k => k
  | .bef k => k
  | .any => 0

end NOp

/-- The normal form of a sequence of operators (outermost first). -/
def norm : List Op → NOp
  | [] => .pt 0
  | .next :: os => (norm os).shift 1
  | .prev :: os => (norm os).shift (-1)
  | .future :: os => (norm os).fut
  | .past :: os => (norm os).pst

theorem eval_shift (P : ℤ → Prop) (c : ℤ) (n : NOp) (t : ℤ) :
    (n.shift c).eval P t ↔ n.eval P (t + c) := by
  cases n with
  | pt k => simp only [NOp.shift, NOp.eval]; rw [show t + (k + c) = t + c + k by ring]
  | aft k =>
    simp only [NOp.shift, NOp.eval]
    constructor <;> rintro ⟨s, hs, h⟩ <;> exact ⟨s, by omega, h⟩
  | bef k =>
    simp only [NOp.shift, NOp.eval]
    constructor <;> rintro ⟨s, hs, h⟩ <;> exact ⟨s, by omega, h⟩
  | any => rfl

theorem eval_fut (P : ℤ → Prop) (n : NOp) (t : ℤ) :
    n.fut.eval P t ↔ ∃ t', t < t' ∧ n.eval P t' := by
  cases n with
  | pt k =>
    simp only [NOp.fut, NOp.eval]
    constructor
    · rintro ⟨s, hs, h⟩; exact ⟨s - k, by omega, by rw [show s - k + k = s by ring]; exact h⟩
    · rintro ⟨t', ht, h⟩; exact ⟨t' + k, by omega, h⟩
  | aft k =>
    simp only [NOp.fut, NOp.eval]
    constructor
    · rintro ⟨s, hs, h⟩; exact ⟨t + 1, by omega, s, by omega, h⟩
    · rintro ⟨t', ht, s, hs, h⟩; exact ⟨s, by omega, h⟩
  | bef k =>
    simp only [NOp.fut, NOp.eval]
    constructor
    · rintro ⟨s, h⟩; exact ⟨max (t + 1) (s - k + 1), by omega, s, by omega, h⟩
    · rintro ⟨t', -, s, -, h⟩; exact ⟨s, h⟩
  | any =>
    simp only [NOp.fut, NOp.eval]
    constructor
    · rintro ⟨s, h⟩; exact ⟨t + 1, by omega, s, h⟩
    · rintro ⟨t', -, h⟩; exact h

theorem eval_pst (P : ℤ → Prop) (n : NOp) (t : ℤ) :
    n.pst.eval P t ↔ ∃ t', t' < t ∧ n.eval P t' := by
  cases n with
  | pt k =>
    simp only [NOp.pst, NOp.eval]
    constructor
    · rintro ⟨s, hs, h⟩; exact ⟨s - k, by omega, by rw [show s - k + k = s by ring]; exact h⟩
    · rintro ⟨t', ht, h⟩; exact ⟨t' + k, by omega, h⟩
  | bef k =>
    simp only [NOp.pst, NOp.eval]
    constructor
    · rintro ⟨s, hs, h⟩; exact ⟨t - 1, by omega, s, by omega, h⟩
    · rintro ⟨t', ht, s, hs, h⟩; exact ⟨s, by omega, h⟩
  | aft k =>
    simp only [NOp.pst, NOp.eval]
    constructor
    · rintro ⟨s, h⟩; exact ⟨min (t - 1) (s - k - 1), by omega, s, by omega, h⟩
    · rintro ⟨t', -, s, -, h⟩; exact ⟨s, h⟩
  | any =>
    simp only [NOp.pst, NOp.eval]
    constructor
    · rintro ⟨s, h⟩; exact ⟨t - 1, by omega, s, h⟩
    · rintro ⟨t', -, h⟩; exact h

/-- **Normal forms are correct.** -/
theorem evalOps_iff (P : ℤ → Prop) : ∀ (os : List Op) (t : ℤ),
    evalOps P os t ↔ (norm os).eval P t
  | [], t => by simp [evalOps, norm, NOp.eval]
  | .next :: os, t => by
    rw [evalOps, norm, eval_shift, evalOps_iff P os]
  | .prev :: os, t => by
    rw [evalOps, norm, eval_shift, evalOps_iff P os]
    rfl
  | .future :: os, t => by
    rw [evalOps, norm, eval_fut]
    exact exists_congr fun t' => and_congr Iff.rfl (evalOps_iff P os t')
  | .past :: os, t => by
    rw [evalOps, norm, eval_pst]
    exact exists_congr fun t' => and_congr Iff.rfl (evalOps_iff P os t')

/-- **Offsets are bounded by the length.** -/
theorem off_norm_le : ∀ os : List Op, |(norm os).off| ≤ os.length
  | [] => by simp [norm, NOp.off]
  | o :: os => by
    have ih := off_norm_le os
    rw [abs_le] at ih ⊢
    cases o <;> simp only [norm, List.length_cons] <;>
      cases h : norm os <;> simp only [h, NOp.shift, NOp.fut, NOp.pst, NOp.off] at ih ⊢ <;>
      push_cast <;> omega

end Mem
