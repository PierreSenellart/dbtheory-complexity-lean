import Proof.Kernel4

/-!
# The kernel sentence
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Problem

namespace Pres

variable {X J : Type} (P : Pres X J) [Fintype X]

theorem safe_iff : P.query.Safe ↔ ∀ x j, P.isN x → P.valid x j → (P.tm x j).IsVar →
    ∃ y j', P.isP y ∧ P.valid y j' ∧ P.tm y j' = P.tm x j := by
  constructor
  · intro hs x j hx hj hv
    obtain ⟨w, hw⟩ : ∃ w, P.tm x j = .var w := by
      revert hv; cases P.tm x j <;> simp [Term.IsVar]
    have hmem : Term.var w ∈ (P.atm x).args := by
      rw [← hw, P.tm_eq hj]; exact List.getElem_mem _
    obtain ⟨a, ha, hwa⟩ := hs _ ((P.mem_neg).mpr ⟨x, hx, rfl⟩) w hmem
    obtain ⟨y, hy, rfl⟩ := (P.mem_pos).mp ha
    obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hwa
    exact ⟨y, P.jx y ⟨i, hi⟩, hy, P.valid_jx y _, by rw [P.tm_jx, hw]; exact hie⟩
  · intro h b hb w hw
    obtain ⟨x, hx, rfl⟩ := (P.mem_neg).mp hb
    obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hw
    have hj := P.valid_jx x ⟨i, hi⟩
    have ht : P.tm x (P.jx x ⟨i, hi⟩) = .var w := by rw [P.tm_jx]; exact hie
    obtain ⟨y, j', hy, hj', he⟩ := h x _ hx hj (by rw [ht]; trivial)
    refine ⟨P.atm y, (P.mem_pos).mpr ⟨y, hy, rfl⟩, ?_⟩
    rw [← ht, ← he, P.tm_eq hj']
    exact List.getElem_mem _

end Pres

namespace Kr

variable {k : ℕ}

local notation "#" n => (Sum.inr n : V _)

/-! ### Formulas -/

/-- Parameters of the criterion part: the tuple and the negated atom. -/
abbrev PmS (k : ℕ) := Fin k ⊕ Unit

/-- Parameters of the unifiability part: `k + 1` atoms and the negated atom. -/
abbrev PmU (k : ℕ) := Fin (k + 1) ⊕ Unit

/-- The criterion part, for a tuple of positive atoms. -/
noncomputable def critBody : (L' k).Formula (V (PmS k)) :=
  (Formula.iInf fun i : Fin k => isPosF (.inl (.inl i))).imp
    (certCritF (fun i : Fin k => (Sum.inl i : PmS k)) (Sum.inr ())
      (fun c c' => eAt c c' Sum.inl) (fun c c' => oAt c c' Sum.inl) (fun c => hAt c Sum.inl))

/-- The certificate that the `i`-th atom does not unify with the negated atom. -/
noncomputable def certUF (i : Fin (k + 1)) : (L' k).Formula (V (PmU k)) :=
  ∼(spaF (.inl (.inl i)) (.inl (.inr ()))) ⊔
    (caxF (fun _ : Fin 1 => (Sum.inl i : PmU k)) (Sum.inr ())
        (fun c c' => e1At c c' fun _ => (Sum.inl i : PmU k))
        (fun c c' => o1At c c' fun _ => (Sum.inl i : PmU k)) ⊓
      linksF (fun c c' => e1At c c' fun _ => (Sum.inl i : PmU k)))

/-- The unifiability part: among `k + 1` distinct positive atoms, one does not unify. -/
noncomputable def unifBody : (L' k).Formula (V (PmU k)) :=
  (Formula.iInf fun i : Fin (k + 1) => isPosF (.inl (.inl i))).imp
    ((Formula.iInf fun i : Fin (k + 1) => Formula.iInf fun j : Fin (k + 1) =>
      boolF (decide (i = j)) ⊔ ∼(eqF (.inl (.inl i)) (.inl (.inl j)))).imp
      (Formula.iSup fun i => certUF i))

/-- The relabelling binding the parameters. -/
def gP {Q : Type} : V (Q ⊕ Unit) → V Empty ⊕ Q
  | .inl (.inl i) => .inr i
  | .inl (.inr _) => .inl (.inr 0)
  | .inr n => .inl (.inr n)

/-- Universal quantification of the parameters of `Q`; the negated atom is the variable `0`. -/
noncomputable def bindP {Q : Type} [Finite Q] (φ : (L' k).Formula (V (Q ⊕ Unit))) :
    (L' k).Formula (V Empty) :=
  Formula.iAlls Q (φ.relabel gP)

/-- Safety. -/
noncomputable def safeF : (L' k).Formula (V Empty) :=
  allN 1 (allN 2 ((isNegF (#1)).imp ((validF (#1) (#2)).imp ((isVarF (#1) (#2)).imp
    (exN 3 (exN 4 (isPosF (#3) ⊓ (validF (#3) (#4) ⊓ sameF (#3) (#4) (#1) (#2)))))))))

/-- At most one negated atom. -/
noncomputable def negUniqF : (L' k).Formula (V Empty) :=
  allN 1 (allN 2 ((isNegF (#1)).imp ((isNegF (#2)).imp (eqF (#1) (#2)))))

/-- The kernel, apart from well-formedness. -/
noncomputable def restF : (L' k).Formula (V Empty) :=
  safeF ⊓ (negUniqF ⊓ allN 0 ((isNegF (#0)).imp (bindP unifBody ⊓ bindP critBody)))

/-- The kernel sentence. -/
noncomputable def kernel (k : ℕ) : (L' k).Sentence :=
  LHom.sumInl.onSentence Spec.wfSent ⊓
    Formula.iAlls (Fin 1) ((restF (k := k)).relabel fun _ => Sum.inr 0)

end Kr

end Problem
