import Proof.Struct
import DescriptiveComplexity.Hierarchy

/-!
# The second-order block and the atomic formulas of the kernel

The certificate is one block of relation variables (`Kr.blk k`): for the unfoldings of
`k`-tuples, the closures `E c c'`, the orders `O c c'` (one per pair of copies) and the
homomorphisms `H c` (one per copy), each taking the tuple as its first `k` arguments; for the
single unfoldings witnessing non-unifiability, `E1 c c'` and `O1 c c'`, taking the atom as
first argument.

Formulas have variables in `Pm ⊕ ℕ`: parameters in `Pm`, and named variables `Sum.inr n`
bound by `allN n`/`exN n`.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Problem

namespace Kr

/-- The relation variables of the certificate. -/
inductive Idx (k : ℕ)
  | E (c c' : Option (Fin k))
  | O (c c' : Option (Fin k))
  | H (c : Option (Fin k))
  | E1 (c c' : Option (Fin 1))
  | O1 (c c' : Option (Fin 1))
  deriving DecidableEq, Fintype

/-- Their arities. -/
def arity (k : ℕ) : Idx k → ℕ
  | .E _ _ => k + 4
  | .O _ _ => k + 4
  | .H _ => k + 2
  | .E1 _ _ => 1 + 4
  | .O1 _ _ => 1 + 4

/-- The second-order block. -/
def blk (k : ℕ) : SOBlock := ⟨Idx k, arity k⟩

/-- The vocabulary of the kernel. -/
abbrev L' (k : ℕ) : Language := Language.negQuery.sum (blk k).lang

variable {k : ℕ}

/-! ### Symbols -/

abbrev sIsPos : (L' k).Relations 1 := Sum.inl nqIsPos
abbrev sIsNeg : (L' k).Relations 1 := Sum.inl nqIsNeg
abbrev sPredBit : (L' k).Relations 2 := Sum.inl nqPredBit
abbrev sArgAt : (L' k).Relations 2 := Sum.inl nqArgAt
abbrev sArgVar : (L' k).Relations 2 := Sum.inl nqArgVar
abbrev sArgBit : (L' k).Relations 3 := Sum.inl nqArgBit
abbrev sE (c c' : Option (Fin k)) : (L' k).Relations (k + 4) := Sum.inr ⟨.E c c', rfl⟩
abbrev sO (c c' : Option (Fin k)) : (L' k).Relations (k + 4) := Sum.inr ⟨.O c c', rfl⟩
abbrev sH (c : Option (Fin k)) : (L' k).Relations (k + 2) := Sum.inr ⟨.H c, rfl⟩
abbrev sE1 (c c' : Option (Fin 1)) : (L' k).Relations (1 + 4) := Sum.inr ⟨.E1 c c', rfl⟩
abbrev sO1 (c c' : Option (Fin 1)) : (L' k).Relations (1 + 4) := Sum.inr ⟨.O1 c c', rfl⟩

/-! ### Named binders -/

variable {Pm : Type} [DecidableEq Pm]

/-- `∀ n, φ`. -/
noncomputable def allN (n : ℕ) (φ : (L' k).Formula (Pm ⊕ ℕ)) : (L' k).Formula (Pm ⊕ ℕ) :=
  Formula.iAlls (Fin 1) (φ.relabel fun w => if w = Sum.inr n then Sum.inr 0 else Sum.inl w)

/-- `∃ n, φ`. -/
noncomputable def exN (n : ℕ) (φ : (L' k).Formula (Pm ⊕ ℕ)) : (L' k).Formula (Pm ⊕ ℕ) :=
  Formula.iExs (Fin 1) (φ.relabel fun w => if w = Sum.inr n then Sum.inr 0 else Sum.inl w)

variable {A : Type} [Language.negQuery.Structure A] (ρ : (blk k).Assignment A)

/-- The structure of the kernel vocabulary, for an assignment of the block. -/
abbrev kStr : (L' k).Structure A := @sumStructure _ _ A _ ((blk k).structure ρ)

theorem upd_comp {v : Pm ⊕ ℕ → A} {n : ℕ} {a : A} :
    (Sum.elim v fun _ : Fin 1 => a) ∘
        (fun w : Pm ⊕ ℕ => if w = Sum.inr n then (Sum.inr 0 : (Pm ⊕ ℕ) ⊕ Fin 1) else Sum.inl w) =
      Function.update v (Sum.inr n) a := by
  funext w
  by_cases h : w = Sum.inr n
  · subst h; simp
  · simp [h, Function.update_of_ne h]

theorem realize_allN {n : ℕ} {φ : (L' k).Formula (Pm ⊕ ℕ)} {v : Pm ⊕ ℕ → A} :
    @Formula.Realize _ A (kStr ρ) _ (allN n φ) v ↔
      ∀ a, @Formula.Realize _ A (kStr ρ) _ φ (Function.update v (Sum.inr n) a) := by
  letI := kStr ρ
  unfold allN
  rw [Formula.realize_iAlls]
  constructor
  · intro h a
    have := h fun _ => a
    rwa [Formula.realize_relabel, upd_comp] at this
  · intro h i
    have hi : i = fun _ => i 0 := funext fun j => by fin_cases j; rfl
    rw [hi, Formula.realize_relabel, upd_comp]
    exact h _

theorem realize_exN {n : ℕ} {φ : (L' k).Formula (Pm ⊕ ℕ)} {v : Pm ⊕ ℕ → A} :
    @Formula.Realize _ A (kStr ρ) _ (exN n φ) v ↔
      ∃ a, @Formula.Realize _ A (kStr ρ) _ φ (Function.update v (Sum.inr n) a) := by
  letI := kStr ρ
  unfold exN
  rw [Formula.realize_iExs]
  constructor
  · rintro ⟨i, h⟩
    have hi : i = fun _ => i 0 := funext fun j => by fin_cases j; rfl
    rw [hi, Formula.realize_relabel, upd_comp] at h
    exact ⟨_, h⟩
  · rintro ⟨a, h⟩
    refine ⟨fun _ => a, ?_⟩
    rwa [Formula.realize_relabel, upd_comp]

end Kr

end Problem
