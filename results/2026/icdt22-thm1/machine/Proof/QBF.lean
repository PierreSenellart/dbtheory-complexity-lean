import Proof.Game
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.Prenex

/-!
# Quantified Boolean formulas in alternating prenex form as games on blocks

The formula `∃ x₁ ∀ y₁ ⋯ ∃ xₙ ∀ yₙ, φ` is true under `σ` exactly when the game `Tr n P` is won,
where `P b` evaluates `φ` under `σ` updated by the bits `b` along the quantified variables
`x₁, y₁, …, xₙ, yₙ` in this order (a later quantifier over the same variable shadows an earlier
one).
-/

namespace Proof

open Cslib.Logic.PL

/-- Update `σ` along the variables `vs` with the bits `b`, in order. -/
def upd (σ : ℕ → Bool) : List ℕ → List Bool → ℕ → Bool
  | v :: vs, c :: b => upd (Function.update σ v c) vs b
  | _, _ => σ

theorem eval_rounds_iff : ∀ (ps : List (ℕ × ℕ)) (φ : QBF ℕ) (σ : ℕ → Bool),
    (QBF.rounds ps φ).eval σ = true ↔
      Tr ps.length (fun b => φ.eval (upd σ (QBF.roundVars ps) b) = true) := by
  intro ps
  induction ps with
  | nil => intro φ σ; simp [QBF.rounds, Tr, upd]
  | cons p ps ih =>
    intro φ σ
    obtain ⟨x, y⟩ := p
    simp only [QBF.rounds, List.foldr_cons] at ih ⊢
    rw [QBF.eval_ex_eq_true_iff]
    simp only [QBF.eval_all_eq_true_iff, List.length_cons, Tr]
    refine exists_congr fun bx => forall_congr' fun py => ?_
    rw [ih]
    rfl

theorem upd_notMem : ∀ (vs : List ℕ) (b : List Bool) (σ : ℕ → Bool) (v : ℕ), v ∉ vs →
    upd σ vs b v = σ v := by
  intro vs
  induction vs with
  | nil => intro b σ v _; cases b <;> rfl
  | cons w vs ih =>
    intro b σ v hv
    cases b with
    | nil => rfl
    | cons c b =>
      simp only [List.mem_cons, not_or] at hv
      simp only [upd]
      rw [ih b _ v hv.2, Function.update_of_ne hv.1]

theorem upd_last : ∀ (vs : List ℕ) (b : List Bool) (σ : ℕ → Bool), vs.length = b.length →
    ∀ (j : ℕ) (hj : j < vs.length), vs[j] ∉ vs.drop (j + 1) →
      upd σ vs b vs[j] = b.getD j false := by
  intro vs
  induction vs with
  | nil => intro b σ _ j hj; simp at hj
  | cons w vs ih =>
    intro b σ hl j hj hlast
    cases b with
    | nil => simp at hl
    | cons c b =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [upd]
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero] at hlast ⊢
        rw [upd_notMem vs b _ w hlast]
        simp
      | succ j =>
        simp only [List.getElem_cons_succ, List.drop_succ_cons] at hlast ⊢
        exact ih b _ hl j (by simpa using hj) hlast

theorem exists_last : ∀ (vs : List ℕ) (v : ℕ), v ∈ vs →
    ∃ j, ∃ hj : j < vs.length, vs[j] = v ∧ v ∉ vs.drop (j + 1) := by
  intro vs
  induction vs with
  | nil => intro v h; simp at h
  | cons w vs ih =>
    intro v h
    by_cases hv : v ∈ vs
    · obtain ⟨j, hj, h1, h2⟩ := ih v hv
      exact ⟨j + 1, by simpa using hj, by simpa using h1, by simpa using h2⟩
    · have : w = v := by
        rcases List.mem_cons.1 h with h | h
        · exact h.symm
        · exact absurd h hv
      exact ⟨0, by simp, by simpa using this, by simpa using hv⟩

/-- A literal of the clause is satisfied by an unquantified variable (whose value is `false`). -/
def sat0 (vs : List ℕ) (C : Clause ℕ) : Bool :=
  C.any fun l => decide (l.1 ∉ vs) && !l.2

/-- Reading the bit `c` at position `j` satisfies a literal of the clause: position `j` is the last
quantification of the literal's variable, and `c` is the literal's sign. -/
def litAt (vs : List ℕ) (C : Clause ℕ) (j : ℕ) (c : Bool) : Bool :=
  C.any fun l => decide (vs[j]? = some l.1) && decide (l.1 ∉ vs.drop (j + 1)) && (c == l.2)

theorem clause_eval_iff (vs : List ℕ) (b : List Bool) (hl : vs.length = b.length) (C : Clause ℕ) :
    C.eval (upd (fun _ => false) vs b) = true ↔
      sat0 vs C = true ∨ ∃ j < vs.length, litAt vs C j (b.getD j false) = true := by
  rw [Clause.eval_eq_true_iff]
  simp only [sat0, litAt, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    beq_iff_eq]
  constructor
  · rintro ⟨l, hl', hval⟩
    by_cases hv : l.1 ∈ vs
    · obtain ⟨j, hj, h1, h2⟩ := exists_last vs l.1 hv
      refine Or.inr ⟨j, hj, l, hl', ⟨⟨?_, h2⟩, ?_⟩⟩
      · rw [List.getElem?_eq_getElem hj, h1]
      · rw [← hval, ← h1, upd_last vs b _ hl j hj (h1 ▸ h2)]
    · rw [upd_notMem vs b _ _ hv] at hval
      exact Or.inl ⟨l, hl', hv, hval.symm⟩
  · rintro (⟨l, hl', hv, hval⟩ | ⟨j, hj, l, hl', ⟨h1, h2⟩, hval⟩)
    · exact ⟨l, hl', by rw [upd_notMem vs b _ _ hv, hval]⟩
    · rw [List.getElem?_eq_getElem hj, Option.some.injEq] at h1
      refine ⟨l, hl', ?_⟩
      rw [← h1, upd_last vs b _ hl j hj (h1 ▸ h2), hval]

end Proof
