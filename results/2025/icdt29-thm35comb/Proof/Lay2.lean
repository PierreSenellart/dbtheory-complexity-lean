import Proof.Lay

/-!
# Layouts: the interpretation and its spelling
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec

attribute [local instance low] Classical.propDecidable

namespace Lay

variable {L : FirstOrder.Language.{0, 0}} {D : ℕ}

section Sem

variable {A : Type} [L.Structure A] [LinearOrder A] [Fintype A]

theorem ltS_asymm : ∀ (lay : Lay L D) (p q : List Bool) (d : ℕ) (v w : Fin D → A),
    ltS lay p q d v w → ¬ ltS lay q p d w v
  | nil, _, _, _, _, _, h => by simp [ltS] at h
  | tok _ _, _, _, _, _, _, h => by simp [ltS] at h
  | app x y, p, q, d, v, w, h => by
    cases p with
    | nil => simp [ltS] at h
    | cons b p =>
      cases q with
      | nil => cases b <;> simp [ltS] at h
      | cons b' q =>
        cases b <;> cases b' <;> simp only [ltS] at h ⊢
        · exact ltS_asymm x p q d v w h
        · simp
        · exact ltS_asymm y p q d v w h
  | each c body, p, q, d, v, w, h => by
    simp only [ltS] at h ⊢
    obtain ⟨hd, h⟩ := h
    rintro ⟨_, h'⟩
    rcases h with h | ⟨h1, h2⟩ <;> rcases h' with h' | ⟨h1', h2'⟩
    · exact lt_asymm h h'
    · rw [h1'] at h; exact lt_irrefl _ h
    · rw [h1] at h'; exact lt_irrefl _ h'
    · exact ltS_asymm body p q (d + 1) v w h2 h2'

end Sem

/-! ### The formulas -/

noncomputable def ltFm : Lay L D → List Bool → List Bool → ℕ →
    (L.sum Language.order).Formula (Fin 2 × Fin D)
  | app x _, false :: p, false :: q, d => ltFm x p q d
  | app _ _, false :: _, true :: _, _ => ⊤
  | app _ y, true :: p, true :: q, d => ltFm y p q d
  | each _ body, p, q, d =>
    if h : d < D then
      ltF ((0 : Fin 2), (⟨d, h⟩ : Fin D)) ((1 : Fin 2), (⟨d, h⟩ : Fin D)) ⊔
        ((Term.equal (Term.var ((0 : Fin 2), (⟨d, h⟩ : Fin D)))
          (Term.var ((1 : Fin 2), (⟨d, h⟩ : Fin D)))) ⊓ ltFm body p q (d + 1))
    else ⊥
  | _, _, _, _ => ⊥

noncomputable def domFm : Lay L D → List Bool → ℕ → (L.sum Language.order).Formula (Fin D)
  | tok _ _, [], d => Formula.iInf fun i : Fin D => if d ≤ i.val then minF i else ⊤
  | app x _, false :: p, d => domFm x p d
  | app _ y, true :: p, d => domFm y p d
  | each c body, p, d => if d < D then c ⊓ domFm body p (d + 1) else ⊥
  | _, _, _ => ⊥

noncomputable def bitFm : BitS D → (L.sum Language.order).Formula (Fin 1 × Fin D)
  | .ff => ⊥
  | .tt => ⊤
  | .eq i j => Term.equal (Term.var ((0 : Fin 1), i)) (Term.var ((0 : Fin 1), j))

section Realize

variable {A : Type} [L.Structure A] [LinearOrder A] [Fintype A]

theorem realize_ltFm : ∀ (lay : Lay L D) (p q : List Bool) (d : ℕ) (u : Fin 2 × Fin D → A),
    (ltFm lay p q d).Realize u ↔ ltS lay p q d (fun i => u (0, i)) (fun i => u (1, i))
  | nil, p, q, d, u => by cases p <;> cases q <;> simp [ltFm, ltS]
  | tok _ _, p, q, d, u => by cases p <;> cases q <;> simp [ltFm, ltS]
  | app x y, p, q, d, u => by
    cases p with
    | nil => cases q <;> simp [ltFm, ltS]
    | cons b p =>
      cases q with
      | nil => cases b <;> simp [ltFm, ltS]
      | cons b' q =>
        cases b <;> cases b' <;> simp only [ltFm, ltS]
        · exact realize_ltFm x p q d u
        · simp
        · simp
        · exact realize_ltFm y p q d u
  | each c body, p, q, d, u => by
    simp only [ltFm, ltS]
    split
    · rename_i hd
      rw [Formula.realize_sup, Formula.realize_inf, realize_ltF, Formula.realize_equal,
        Term.realize_var, Term.realize_var, realize_ltFm body p q (d + 1) u]
      exact ⟨fun h => ⟨hd, h⟩, fun ⟨_, h⟩ => h⟩
    · rename_i hd
      simp only [Formula.realize_bot, false_iff, not_exists]
      intro h; exact absurd h hd

theorem realize_domFm : ∀ (lay : Lay L D) (p : List Bool) (d : ℕ) (v : Fin D → A),
    (domFm lay p d).Realize v ↔ domSem lay p d v
  | nil, p, d, v => by cases p <;> simp [domFm, domSem]
  | tok _ _, p, d, v => by
    cases p with
    | nil =>
      simp only [domFm, domSem, Formula.realize_iInf]
      constructor
      · intro h i hi a
        have := h i
        rw [if_pos hi, realize_minF] at this
        exact this a
      · intro h i
        split
        · rw [realize_minF]; exact h i (by assumption)
        · exact Formula.realize_top.mpr trivial
    | cons b p => simp [domFm, domSem]
  | app x y, p, d, v => by
    cases p with
    | nil => simp [domFm, domSem]
    | cons b p =>
      cases b
      · exact realize_domFm x p d v
      · exact realize_domFm y p d v
  | each c body, p, d, v => by
    simp only [domFm, domSem]
    split
    · rename_i hd
      rw [Formula.realize_inf, realize_domFm body p (d + 1) v]
      exact ⟨fun h => ⟨hd, h⟩, fun ⟨_, h⟩ => h⟩
    · rename_i hd
      simp only [Formula.realize_bot, false_iff, not_exists]
      intro h; exact absurd h hd

theorem realize_bitFm (b : BitS D) (u : Fin 1 × Fin D → A) :
    (bitFm (L := L) b).Realize u ↔ bitE b (fun i => u (0, i)) = true := by
  cases b with
  | ff => simp [bitFm, bitE]
  | tt => simp [bitFm, bitE]
  | eq i j => simp [bitFm, bitE, Formula.realize_equal]

end Realize

/-! ### The interpretation -/

/-- The tags: the leaves of the layout. -/
def Tg (lay : Lay L D) : Type := {p : List Bool // p ∈ leaves lay}

instance (lay : Lay L D) : Finite (Tg lay) :=
  (List.finite_toSet (leaves lay)).to_subtype

/-- The interpretation of a layout. -/
noncomputable def interp (lay : Lay L D) : RelFOInterpretation (L.sum Language.order) Spec.L (Tg lay) D where
  relFormula := fun {n} R ts =>
    match n, R with
    | _, .lt => ltFm lay (ts 0).1 (ts 1).1 0
    | _, .kind κ => if leafKind lay (ts 0).1 = κ then ⊤ else ⊥
    | _, .one => bitFm (leafBit lay (ts 0).1)
  domFormula t := domFm lay t.1 0

end Lay

end FCD
