import Proof.Pos
import DescriptiveComplexity.Syntax

/-!
# First-order builders over a word structure with a state

Formulas are written over an arbitrary relational language `L'` given by a record of symbols
(`Syms`); their meaning is read on the positions `Fin l.length` through `Interp`.
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec

/-- The relations of a state of the walk, on natural-number positions. -/
structure St where
  D : ℕ → ℕ → Prop
  E : ℕ → ℕ → ℕ → ℕ → Prop
  T : ℕ → ℕ → Prop
  Act : ℕ → Prop
  Par : ℕ → ℕ → Prop
  Pend : ℕ → Prop
  Th : ℕ → ℕ → ℕ → Prop

/-- The symbols a formula may use: the word structure and one copy of the state. -/
structure Syms (L' : FirstOrder.Language.{0, 0}) where
  lt : L'.Relations 2
  kd : Kind → L'.Relations 1
  one : L'.Relations 1
  D : L'.Relations 2
  E : L'.Relations 4
  T : L'.Relations 2
  Act : L'.Relations 1
  Par : L'.Relations 2
  Pend : L'.Relations 1
  Th : L'.Relations 3

/-- The digit at position `i` is `1`. -/
def bt (l : List Token) (i : ℕ) : Prop := (tk l i).2 = true

/-- The symbols are read as the word structure of `l` with the state `σ`. -/
structure Interp {L' : FirstOrder.Language.{0, 0}} (S : Syms L') (l : List Token) (σ : St)
    (M : L'.Structure (Fin l.length)) : Prop where
  lt : ∀ i j : Fin l.length, RelMap S.lt ![i, j] ↔ i.val < j.val
  kd : ∀ (κ : Kind) (i : Fin l.length), RelMap (S.kd κ) ![i] ↔ kk l i.val = κ
  one : ∀ i : Fin l.length, RelMap S.one ![i] ↔ bt l i.val
  D : ∀ i j : Fin l.length, RelMap S.D ![i, j] ↔ σ.D i j
  E : ∀ a b c d : Fin l.length, RelMap S.E ![a, b, c, d] ↔ σ.E a b c d
  T : ∀ i j : Fin l.length, RelMap S.T ![i, j] ↔ σ.T i j
  Act : ∀ i : Fin l.length, RelMap S.Act ![i] ↔ σ.Act i
  Par : ∀ i j : Fin l.length, RelMap S.Par ![i, j] ↔ σ.Par i j
  Pend : ∀ i : Fin l.length, RelMap S.Pend ![i] ↔ σ.Pend i
  Th : ∀ a b c : Fin l.length, RelMap S.Th ![a, b, c] ↔ σ.Th a b c

variable {L' : FirstOrder.Language.{0, 0}} (S : Syms L')

/-- The kind of `x` satisfies `p`. -/
noncomputable def fKP (p : Kind → Bool) {α : Type} (x : α) : L'.Formula α :=
  Formula.iSup fun κ : Kind => if p κ then (S.kd κ).formula₁ (Term.var x) else ⊥

noncomputable def fDigOf {α : Type} (m d : α) : L'.Formula α :=
  fo%[m, d] (fKP S Kind.IsMarker)⟨m⟩ ∧ (S.lt)(m, d) ∧
    ∀ z, (S.lt)(m, z) → ¬ (S.lt)(d, z) → ¬ (fKP S Kind.IsMarker)⟨z⟩

section Realize

variable {S} {l : List Token} {σ : St} {M : L'.Structure (Fin l.length)}

theorem realize_fKP (hI : Interp S l σ M) (p : Kind → Bool) {α : Type} (x : α)
    (v : α → Fin l.length) : (fKP S p x).Realize v ↔ p (kk l (v x)) = true := by
  simp only [fKP, Formula.realize_iSup]
  constructor
  · rintro ⟨κ, h⟩
    by_cases hp : p κ = true
    · rw [if_pos hp] at h
      rw [Formula.realize_rel₁, Term.realize_var, hI.kd] at h
      rw [h]; exact hp
    · rw [if_neg hp] at h; exact absurd h (by simp)
  · intro h
    refine ⟨kk l (v x), ?_⟩
    rw [if_pos h, Formula.realize_rel₁, Term.realize_var, hI.kd]

theorem realize_fDigOf (hI : Interp S l σ M) {α : Type} (m d : α) (v : α → Fin l.length) :
    (fDigOf S m d).Realize v ↔ DigOf l (v m) (v d) := by
  simp only [fDigOf, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_not, Formula.realize_rel₂, Term.realize_var, realize_fKP hI, hI.lt,
    Sum.elim_inl, Sum.elim_inr]
  unfold DigOf
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, (v d).2, fun z hz1 hz2 => ?_⟩
    have := h3 (fun _ => ⟨z, by omega⟩) hz1 (by simp; omega)
    simpa using this
  · rintro ⟨h1, h2, -, h3⟩
    refine ⟨h1, h2, fun xs hz1 hz2 => ?_⟩
    simpa using h3 _ hz1 (by omega)

end Realize

end FCD

namespace FCD
open FirstOrder Language Structure DescriptiveComplexity Spec
variable {L' : FirstOrder.Language.{0, 0}} (S : Syms L')

noncomputable def fInRule {α : Type} (r o : α) : L'.Formula α :=
  fo%[r, o] (S.kd Kind.rule)(r) ∧ (S.lt)(r, o) ∧
    ∀ z, (S.lt)(r, z) → ¬ (S.lt)(o, z) → ¬ (fKP S IsTop)⟨z⟩

noncomputable def fInAtom {α : Type} (q s : α) : L'.Formula α :=
  fo%[q, s] (fKP S isAtomK)⟨q⟩ ∧ (S.lt)(q, s) ∧
    ∀ z, (S.lt)(q, z) → ¬ (S.lt)(s, z) → ¬ (fKP S isAtomEndK)⟨z⟩

noncomputable def fItem {α : Type} (p m : α) : L'.Formula α :=
  fo%[p, m] (fDigOf S)⟨m, p⟩ ∨ ((S.kd Kind.head)(p) ∧ (fInRule S)⟨m, p⟩) ∨
    ((S.kd Kind.arg)(p) ∧ (S.kd Kind.relAtom)(m) ∧ (fInAtom S)⟨m, p⟩)

end FCD
