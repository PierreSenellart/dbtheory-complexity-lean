import Proof.BAut

/-!
# The atoms of the interpreted structure and their languages
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Rd

open DescriptiveComplexity FirstOrder Language Structure Enc Fm Spec

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

/-! ### Elements -/

/-- The element of a state. -/
noncomputable def stE (s : ST) (a : Option A) (h : DomS s (cv a)) : B A :=
  mkB (.st s) (cv a) (m0 A) ⟨h, m0_le⟩

/-- The element of a non-digit atom. -/
noncomputable def atE (a : AT) (h : a ≠ .LD) : B A :=
  mkB (.atom a) (m0 A) (m0 A) (by cases a <;> simp_all [DomP, m0_le])

/-- The element of the atom of the digit `d`. -/
noncomputable def atD (d : A) (h : WTDig d) : B A :=
  mkB (.atom .LD) d (m0 A) ⟨h, m0_le⟩

/-- The element of a variable. -/
noncomputable def varE (v : VT) : B A := mkB (.var v) (m0 A) (m0 A) ⟨m0_le, m0_le⟩

/-- The element counting the bound. -/
noncomputable def boundE : B A := mkB .bound (m0 A) (m0 A) ⟨m0_le, m0_le⟩

theorem init_iff' (e s : B A) :
    (∃ x, CMInitOf x e ∧ CMInitState x s) ↔ CMStateOf s e ∧ ∃ st, tg s = .st st ∧ InitP (A := A) st := by
  constructor
  · rintro ⟨x, hx, hxs⟩
    obtain ⟨st, a, hxt, he, hsta, hi⟩ := (initOf_iff x e).mp hx
    obtain ⟨st', h1, h2, h3⟩ := (initState_iff x s).mp hxs
    rw [hxt] at h1
    cases h1
    exact ⟨(stateOf_iff s e).mpr ⟨st, a, h2, he, h3 ▸ hsta⟩, st, h2, hi⟩
  · rintro ⟨hs, st, hst, hi⟩
    obtain ⟨st', a, hst', he, hsta⟩ := (stateOf_iff s e).mp hs
    rw [hst] at hst'
    cases hst'
    exact ⟨s, (initOf_iff s e).mpr ⟨st, a, hst, he, hsta, hi⟩, (initState_iff s s).mpr ⟨st, hst, hst, rfl⟩⟩

theorem final_iff' (e s : B A) :
    (∃ x, CMFinalOf x e ∧ CMFinalState x s) ↔ CMStateOf s e ∧ ∃ st, tg s = .st st ∧ FinalP st := by
  constructor
  · rintro ⟨x, hx, hxs⟩
    obtain ⟨st, a, hxt, he, hsta, hi⟩ := (finalOf_iff x e).mp hx
    obtain ⟨st', h1, h2, h3⟩ := (finalState_iff x s).mp hxs
    rw [hxt] at h1
    cases h1
    exact ⟨(stateOf_iff s e).mpr ⟨st, a, h2, he, h3 ▸ hsta⟩, st, h2, hi⟩
  · rintro ⟨hs, st, hst, hi⟩
    obtain ⟨st', a, hst', he, hsta⟩ := (stateOf_iff s e).mp hs
    rw [hst] at hst'
    cases hst'
    exact ⟨s, (finalOf_iff s e).mpr ⟨st, a, hst, he, hsta, hi⟩,
      (finalState_iff s s).mpr ⟨st, hst, hst, rfl⟩⟩

theorem sstep_stE (p q : ST) (a b : Option A) (hp hq) (ℓ : FL A) (hℓ : ℓ.Valid) :
    SStep (stE p a hp) (ltrE ℓ hℓ) (stE q b hq) ↔
      (stepF p (tagL ℓ) q (0 : Fin 3) 1 2).Realize ![cv a, cv (coL ℓ), cv b] := by
  constructor
  · rintro ⟨st, lt, rs, h1, h2, h3, h4⟩
    change Tag.st p = Tag.st st at h1
    change Tag.ltr (tagL ℓ) = Tag.ltr lt at h2
    change Tag.st q = Tag.st rs at h3
    cases h1; cases h2; cases h3
    exact h4
  · intro h
    exact ⟨p, tagL ℓ, q, rfl, rfl, rfl, h⟩

/-- The states of an atom, through an encoding of the states of an automaton. -/
theorem hst_of {Q : Type} (e : B A) (τ : Q → ST) (co : Q → Option A)
    (hd : ∀ q, DomS (τ q) (cv (co q))) (dec : ST → A → Q)
    (hdec : ∀ s a, (∃ ea, tg e = .atom ea ∧ StOf s ea a (c0 e)) → DomS s a →
      τ (dec s a) = s ∧ cv (co (dec s a)) = a)
    (hof : ∀ q, ∃ ea, tg e = .atom ea ∧ StOf (τ q) ea (cv (co q)) (c0 e)) (x : B A) :
    CMStateOf x e ↔ ∃ q, stE (τ q) (co q) (hd q) = x := by
  constructor
  · intro hx
    obtain ⟨st, a, hxt, he, hsta⟩ := (stateOf_iff x e).mp hx
    have hdx := dom_of x
    rw [hxt] at hdx
    obtain ⟨h1, h2⟩ := hdec st (c0 x) ⟨a, he, hsta⟩ hdx.1
    refine ⟨dec st (c0 x), B_ext ?_ ?_ ?_⟩
    · change Tag.st _ = tg x
      rw [h1, hxt]
    · change cv _ = c0 x
      exact h2
    · change m0 A = c1 x
      exact (c1_st hxt).symm
  · rintro ⟨q, rfl⟩
    obtain ⟨ea, he, h⟩ := hof q
    exact (stateOf_iff _ e).mpr ⟨τ q, ea, rfl, he, h⟩

end Rd
