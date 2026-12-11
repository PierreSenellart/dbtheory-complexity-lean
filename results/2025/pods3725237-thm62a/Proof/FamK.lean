import Proof.BSem

/-!
# The step formulas, family by family

Each step formula, evaluated at the coordinates of semantic states and letters, is the
step of the corresponding automaton.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Rd

open DescriptiveComplexity FirstOrder Language Structure Enc Fm

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]
variable {α : Type} (v : α → A) (x y z : α) (m : A)

theorem realize_stepK (p : KSt A) (c : Ltr A) (q : KSt A)
    (hx : v x = (coK p).getD m) (hy : v y = (coC c).getD m) (hz : v z = (coK q).getD m) :
    (stepK (tagK p) (tagC c) (tagK q) x y z).Realize v ↔ KAut.step p c q := by
  simp only [KAut, stepK]
  rw [Formula.realize_sup, Formula.realize_inf]
  refine or_congr ?_ (and_congr ?_ ?_)
  · rcases p with _ | _ | _ | m₁ | _ | _ | _ | ⟨y, f1, f2⟩ | _ | _ <;>
      rcases c with _ | _ | ⟨t, r⟩ | ⟨d, b, c'⟩ <;>
      rcases q with _ | _ | _ | m₂ | _ | _ | _ | ⟨y', f1', f2'⟩ | _ | _ <;>
      (try cases r) <;> (try cases b) <;>
      simp [stepKA, KStepA, tagK, tagC, coK, coC, eq_comm, and_assoc, hx, hy, hz]
  · rcases p with _ | _ | _ | m₁ | _ | _ | _ | ⟨y, f1, f2⟩ | _ | _ <;>
      (try cases f1) <;> (try cases f2) <;> simp [kComplete, KComplete, tagK]
  · rcases c with _ | _ | ⟨t, r⟩ | ⟨d, b, c'⟩ <;>
      rcases q with _ | _ | _ | m₂ | _ | _ | _ | ⟨y', f1', f2'⟩ | _ | _ <;>
      (try cases r) <;>
      simp [stepKC, KStepC, tagK, tagC, coK, coC, and_assoc, hx, hy, hz]

theorem isRSc_iff (c : Ltr A) : isRSc (tagC c) = true ↔ c.IsRS := by
  rcases c with _ | _ | ⟨t, r⟩ | _ <;> (try cases r) <;> simp [isRSc, tagC, Ltr.IsRS]

theorem isBitc_iff (c : Ltr A) : isBitc (tagC c) = true ↔ c.IsBit := by
  rcases c with _ | _ | ⟨t, r⟩ | _ <;> simp [isBitc, tagC, Ltr.IsBit]

theorem realize_stepG (p : GSt A) (c : Ltr A) (q : GSt A)
    (hx : v x = (coG p).getD m) (hy : v y = (coC c).getD m) (hz : v z = (coG q).getD m) :
    (stepG (tagG p) (tagC c) (tagG q) x y z).Realize v ↔ GStep p c q := by
  rcases p with _ | t₁ | t₁ | _ <;>
    rcases c with _ | _ | ⟨t, r⟩ | ⟨d, b, c'⟩ <;>
    rcases q with _ | t₂ | t₂ | _ <;>
    (try cases r) <;>
    simp [stepG, GStep, tagG, tagC, coG, coC, isRSc, isBitc, Ltr.IsRS, Ltr.IsBit, eq_comm, hx, hy, hz]

theorem realize_stepD (d : A) (p : DSt) (c : Ltr A) (q : DSt)
    (hx : v x = d) (hy : v y = (coC c).getD m) :
    (stepD (tagD p) (tagC c) (tagD q) x y).Realize v ↔ DStep d p c q := by
  rcases p with _ | _ | b₁ | b₁ | b₁ | _ <;>
    rcases c with _ | _ | ⟨t, r⟩ | ⟨e, b, c'⟩ <;>
    rcases q with _ | _ | b₂ | b₂ | b₂ | _ <;>
    (try cases r) <;> (try cases b) <;> (try cases b₁) <;> (try cases b₂) <;>
    simp [stepD, DStep, tagD, tagC, coC, isRSc, isBitc, Ltr.IsRS, Ltr.IsBit, eq_comm, hx, hy]

theorem realize_nextF (c₁ c : Ltr A) (hx : v x = (coC c₁).getD m) (hy : v y = (coC c).getD m) :
    (nextF (tagC c₁) (tagC c) x y).Realize v ↔ Next c₁ c := by
  rcases c₁ with _ | _ | ⟨t₁, r₁⟩ | ⟨d₁, b₁, e₁⟩ <;>
    rcases c with _ | _ | ⟨t, r⟩ | ⟨d, b, e⟩ <;>
    (try cases r) <;> (try cases b) <;> (try cases e) <;> (try cases b₁) <;> (try cases e₁) <;>
    simp [nextF, Next, tagC, coC, hx, hy]

theorem realize_sstartF (md : Mode) (c : Ltr A) (hy : v y = (coC c).getD m) :
    (sstartF md (tagC c) y).Realize v ↔ SStart md c := by
  rcases md <;> rcases c with _ | _ | ⟨t, r⟩ | ⟨d, b, e⟩ <;> (try cases r) <;>
    simp [sstartF, SStart, tagC, coC, hy]

theorem realize_smidF (md : Mode) (c₁ c : Ltr A) (hx : v x = (coC c₁).getD m)
    (hy : v y = (coC c).getD m) :
    (smidF md (tagC c₁) (tagC c) x y).Realize v ↔ SMid md c₁ c := by
  rcases md <;> rcases c₁ with _ | _ | ⟨t₁, r₁⟩ | ⟨d₁, b₁, e₁⟩ <;>
    rcases c with _ | _ | ⟨t, r⟩ | ⟨d, b, e⟩ <;> (try cases r) <;>
    simp [smidF, SMid, tagC, coC, isBitc, Ltr.IsBit, Ltr.IsDBit, hx, hy, eq_comm]

theorem realize_sstopF (md : Mode) (c₁ c : Ltr A) (hx : v x = (coC c₁).getD m)
    (hy : v y = (coC c).getD m) :
    (sstopF md (tagC c₁) (tagC c) x y).Realize v ↔ SStop md c₁ c := by
  rcases md
  · simp only [sstopF, SStop, Formula.realize_not]
    rw [realize_nextF v x y m c₁ c hx hy]
  all_goals
    rcases c₁ with _ | _ | ⟨t₁, r₁⟩ | ⟨d₁, b₁, e₁⟩ <;>
      rcases c with _ | _ | ⟨t, r⟩ | ⟨d, b, e⟩ <;> (try cases r) <;>
      (try cases b) <;> (try cases b₁) <;> (try cases e₁) <;>
      simp [sstopF, SStop, tagC, coC, Ltr.IsRS, hx, hy, eq_comm]

theorem tagC_coC_eq (ℓ ℓ' : Ltr A) :
    (tagC ℓ = tagC ℓ' ∧ (coC ℓ).getD m = (coC ℓ').getD m) ↔ ℓ = ℓ' := by
  rcases ℓ with _ | _ | ⟨t, r⟩ | ⟨d, b, e⟩ <;> rcases ℓ' with _ | _ | ⟨t', r'⟩ | ⟨d', b', e'⟩ <;>
    simp [tagC, coC, and_comm]

end Rd

namespace Rd

open DescriptiveComplexity FirstOrder Language Structure Enc Fm

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]
variable {α : Type} (v : α → A) (x y z : α) (m : A)

theorem realize_stepFF (p : FSt A) (c : Ltr A) (q : FSt A)
    (hx : v x = (coF p).getD m) (hy : v y = (coC c).getD m) (hz : v z = (coF q).getD m) :
    (stepFF (tagF p) (tagC c) (tagF q) x y z).Realize v ↔ FStep p c q := by
  rcases p with _ | ⟨md₁, ℓ₁⟩ | _ <;> rcases q with _ | ⟨md₂, ℓ₂⟩ | _
  all_goals simp only [stepFF, FStep, tagF, Formula.realize_bot, Formula.realize_inf,
    realize_bc, realize_eq]
  · simp only [coF] at hz
    rw [realize_sstartF v y m md₂ c hy, hz, hy, beq_iff_eq]
    have := tagC_coC_eq m ℓ₂ c
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨this.mp ⟨h1, h2⟩, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨this.mpr h1, h3⟩
  · simp only [coF] at hx hz
    rw [realize_smidF v x y m md₁ ℓ₁ c hx hy, hz, hx]
    simp only [Bool.and_eq_true, beq_iff_eq]
    have := tagC_coC_eq m ℓ₂ ℓ₁
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, this.mp ⟨h2, h3⟩, h4⟩
    · rintro ⟨h1, h2, h4⟩
      exact ⟨⟨⟨h1, (this.mpr h2).1⟩, (this.mpr h2).2⟩, h4⟩
  · simp only [coF] at hx
    exact realize_sstopF v x y m md₁ ℓ₁ c hx hy

end Rd
