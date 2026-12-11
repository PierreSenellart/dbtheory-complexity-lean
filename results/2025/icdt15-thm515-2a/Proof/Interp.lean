import Proof.Kit

/-!
# The hardness reduction as a first-order interpretation
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Proof
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity

section Forms

variable {α : Type}

/-- The coordinates of a canonical base element. -/
noncomputable def canonF : BT → α → α → Lw.Formula α
  | .exD, x0, x1 => r1 wtDig x0 ⊓ isMF x1
  | .rH, x0, x1 => r1 wtDig x0 ⊓ isMF x1
  | .rV, x0, x1 => r1 wtDig x0 ⊓ isMF x1
  | .rBR, x0, x1 => r1 wtDig x0 ⊓ isMF x1
  | .vB _ _ s, x0, x1 => r1 wtTile x0 ⊓ ((bF s).imp (goodF x1) ⊓ (bF (!s)).imp (isMF x1))
  | .rSeg, x0, x1 => goodF x0 ⊓ isMF x1
  | .rNS, x0, x1 => goodF x0 ⊓ r1 wtDig x1
  | .hd, x0, x1 | .ix0, x0, x1 | .ix1, x0, x1 | .exU, x0, x1 | .exN, x0, x1 | .vA _ _, x0, x1
  | .vU, x0, x1 | .rCell, x0, x1 | .rStart, x0, x1 | .rEL, x0, x1 | .rER, x0, x1
  | .rBot, x0, x1 | .rTop, x0, x1 => isMF x0 ⊓ isMF x1

/-- The specific condition of an atom. -/
noncomputable def ruleF : AK → (Fin 8 → α) → Lw.Formula α
  | .dH a _ a', c => hpatF (c 0) (c 2) a a'
  | .dV _ b b', c => hpatF (c 0) (c 2) b b'
  | .dSeg a, c => (bF a).iff (inSegF (c 0) (c 2))
  | .dNS a, c => (eqF (c 0) (c 3)).imp ((bF a).iff ∼(inSegF (c 3) (c 2)))
  | .dBR a, c => (eqF (c 0) (c 2)).imp (bF a)
  | .nCell .., c => eqF (c 4) (c 6) ⊓ eqF (c 5) (c 7)
  | .nH r _ _ r' _ _, c => r2 wtHoriz (c 4) (c 6) ⊓ (bF r').imp (bF r ⊔ r1 wtAcc (c 6))
  | .nV _ cc _ r' c' _, c => r2 wtVert (c 4) (c 6) ⊓ (bF c').imp (bF cc ⊔ bF r')
  | .nEL r _ _, c => eqF (c 4) (c 6) ⊓ (eqF (c 5) (c 7) ⊓ (r1 wtEdgeL (c 4) ⊓
      (bF r).imp (r1 wtAcc (c 4))))
  | .nER .., c => eqF (c 4) (c 6) ⊓ (eqF (c 5) (c 7) ⊓ r1 wtEdgeR (c 4))
  | .nStart .., c => eqF (c 4) (c 6) ⊓ (eqF (c 5) (c 7) ⊓ r1 wtStart (c 4))
  | .nBot r c' _, c => eqF (c 4) (c 6) ⊓ (eqF (c 5) (c 7) ⊓ (bF c').imp (bF r))
  | .nTop _ c' _, c => eqF (c 4) (c 6) ⊓ (eqF (c 5) (c 7) ⊓ bF c')
  | .nSeg .., c => eqF (c 4) (c 6) ⊓ (eqF (c 5) (c 7) ⊓ (eqF (c 5) (c 2) ⊓
      r2 wtFirst (c 2) (c 4)))
  | .nNS _ _ s, c => eqF (c 4) (c 6) ⊓ (eqF (c 5) (c 7) ⊓ ∼(bF s ⊓ eqF (c 5) (c 2)))
  | .nBR _ _ s, c => eqF (c 4) (c 6) ⊓ (eqF (c 5) (c 7) ⊓ (bF s ⊔ r1 wtBase (c 4)))
  | .dCell .., _ | .dStart, _ | .dEL _, _ | .dER _, _ | .dBot _, _ | .dTop, _
  | .uCell, _ | .uH, _ | .uV, _ | .uStart, _ | .uEL, _ | .uER, _ | .uBot, _ | .uTop, _
  | .uSeg, _ | .uNS, _ | .uBR, _ => ⊤

/-- The validity of an atom. -/
noncomputable def validF (k : AK) (c : Fin 8 → α) : Lw.Formula α :=
  canonF (ownerTag k) (c 0) (c 1) ⊓ (canonF (relTag k) (c 2) (c 3) ⊓
    (canonF (v0Tag k) (c 4) (c 5) ⊓ (canonF (v1Tag k) (c 6) (c 7) ⊓ ruleF k c)))

/-- The unused coordinates hold the least element. -/
noncomputable def restF (c : Fin 8 → α) : Lw.Formula α :=
  isMF (c 2) ⊓ (isMF (c 3) ⊓ (isMF (c 4) ⊓ (isMF (c 5) ⊓ (isMF (c 6) ⊓ isMF (c 7)))))

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] {v : α → A}

@[simp] theorem realize_canonF (b : BT) (x0 x1 : α) :
    (canonF b x0 x1).Realize v ↔ CanonB b (v x0) (v x1) := by
  cases b <;> simp [canonF, CanonB, WTDig, WTTile]

@[simp] theorem realize_ruleF (k : AK) (c : Fin 8 → α) :
    (ruleF k c).Realize v ↔ Rule k (fun j => v (c j)) := by
  cases k <;> simp [ruleF, Rule, WTHoriz, WTVert, WTAcc, WTEdgeL, WTEdgeR, WTStart, WTFirst,
    WTBase]

@[simp] theorem realize_validF (k : AK) (c : Fin 8 → α) :
    (validF k c).Realize v ↔ AValid k (fun j => v (c j)) := by
  simp [validF, AValid]

@[simp] theorem realize_restF (c : Fin 8 → α) :
    (restF c).Realize v ↔ ∀ j : Fin 8, 2 ≤ j.val → IsM (v (c j)) := by
  simp only [restF, Formula.realize_inf, realize_isMF]
  constructor
  · rintro ⟨h2, h3, h4, h5, h6, h7⟩ j hj
    fin_cases j <;> first | assumption | (exfalso; simp at hj)
  · intro h
    exact ⟨h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide),
      h 7 (by decide)⟩

end Forms

end Proof
