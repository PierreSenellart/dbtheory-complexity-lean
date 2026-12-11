import Proof.Primrec

/-!
# The halting problem is Diophantine

The set of codes of partial recursive functions halting on input `0` is Diophantine, because
`Nat.Partrec.Code.evaln` is primitive recursive.
-/

open Dioph Encodable Nat.Partrec

namespace H10

/-- `evaln`, as a function on codes. -/
def haltH : ℕ → ℕ := fun m =>
  encode ((decode (α := (ℕ × Code) × ℕ) m).map fun a => Code.evaln a.1.1 a.1.2 a.2)

theorem haltH_primrec : Nat.Primrec haltH := Code.primrec_evaln

theorem haltH_eval (k : ℕ) (c : Code) (n : ℕ) :
    haltH (Nat.pair (Nat.pair k (encode c)) n) = encode (Code.evaln k c n) + 1 := by
  have : Nat.pair (Nat.pair k (encode c)) n = encode ((k, c), n) := rfl
  rw [this, haltH, encodek]
  rfl

theorem dom_iff (c : Code) (n : ℕ) :
    (Code.eval c n).Dom ↔ ∃ k, 2 ≤ haltH (Nat.pair (Nat.pair k (encode c)) n) := by
  simp only [haltH_eval]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Code.evaln_complete.1 (Part.get_mem h)
    refine ⟨k, ?_⟩
    rw [Option.mem_def] at hk
    rw [hk]; simp
  · rintro ⟨k, hk⟩
    cases h : Code.evaln k c n with
    | none => rw [h] at hk; simp at hk
    | some x => exact Part.dom_iff_mem.2 ⟨x, Code.evaln_sound h⟩

/-- The halting set (on input `0`), with the code as the single parameter. -/
def haltSet : Set (Unit → ℕ) := {v | ∃ k, 2 ≤ haltH (Nat.pair (Nat.pair k (v ())) 0)}

theorem haltSet_dioph : Dioph haltSet := by
  have d : Dioph {y : Option Unit → ℕ | 2 ≤ haltH (Nat.pair (Nat.pair (y none) (y (some ()))) 0)} :=
    le_dioph (const_dioph 2) (primrec_dioph haltH_primrec
      (pair_dioph (pair_dioph (proj_dioph _) (proj_dioph _)) (const_dioph 0)))
  exact Dioph.ext (ex1_dioph d) fun v => Iff.rfl

end H10
