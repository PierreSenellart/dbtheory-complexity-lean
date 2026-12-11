import Proof.Interp
import DescriptiveComplexity.Problems.Wide.TilingHard
import DescriptiveComplexity.RelComposition
import DescriptiveComplexity.Exponential.Classes

/-!
# The hardness reduction and the hardness theorem
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Proof
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity

section Rels

variable {n : ℕ}

/-- The coordinates of the `i`-th argument. -/
def crd (i : Fin n) : Fin 8 → Fin n × Fin 8 := fun j => (i, j)

/-- The `i`-th argument is a canonical base element of tag `b` (the tag is checked
separately). -/
noncomputable def isBaseF (b : BT) (i : Fin n) : Lw.Formula (Fin n × Fin 8) :=
  canonF b (i, 0) (i, 1) ⊓ restF (crd i)

/-- The `i`-th argument is the base element with coordinates `s0, s1`. -/
noncomputable def baseAtF (i : Fin n) (s0 s1 : Fin n × Fin 8) : Lw.Formula (Fin n × Fin 8) :=
  eqF (i, 0) s0 ⊓ (eqF (i, 1) s1 ⊓ restF (crd i))

/-- Facts. -/
noncomputable def factF : OTag → OTag → Lw.Formula (Fin 2 × Fin 8)
  | te, .inr k => if te = .inl (ownerTag k) then validF k (crd 1) ⊓ baseAtF 0 (1, 0) (1, 1) else ⊥
  | _, .inl _ => ⊥

/-- Relation names. -/
noncomputable def relF : OTag → OTag → Lw.Formula (Fin 2 × Fin 8)
  | .inr k, tr => if tr = .inl (relTag k) then validF k (crd 0) ⊓ baseAtF 1 (0, 2) (0, 3) else ⊥
  | .inl _, _ => ⊥

/-- Arguments. -/
noncomputable def entryF : OTag → OTag → OTag → Lw.Formula (Fin 3 × Fin 8)
  | .inr k, tk, tv => validF k (crd 0) ⊓
      ((if tk = .inl .ix0 ∧ tv = .inl (v0Tag k) then isBaseF .ix0 1 ⊓ baseAtF 2 (0, 4) (0, 5)
        else ⊥) ⊔
      (if tk = .inl .ix1 ∧ tv = .inl (v1Tag k) then isBaseF .ix1 1 ⊓ baseAtF 2 (0, 6) (0, 7)
        else ⊥))
  | .inl _, _, _ => ⊥

/-- A unary tag test. -/
noncomputable def tagF (b : BT) (t : OTag) : Lw.Formula (Fin 1 × Fin 8) :=
  if t = .inl b then isBaseF b 0 else ⊥

end Rels

/-- **The interpretation.** -/
noncomputable def outInterp : FOInterpretation Lw Spec.L OTag 8 where
  relFormula {n} r :=
    match n, r with
    | _, .isHead => fun t => tagF .hd (t 0)
    | _, .isQAtom => fun _ => ⊥
    | _, .isPos => fun t => tagF .exD (t 0) ⊔ tagF .exU (t 0)
    | _, .isNeg => fun t => linF ⊓ tagF .exN (t 0)
    | _, .isIdx => fun t => tagF .ix0 (t 0) ⊔ tagF .ix1 (t 0)
    | _, .lt => fun t => if t 0 = .inl .ix0 ∧ t 1 = .inl .ix1 then isBaseF .ix0 0 ⊓ isBaseF .ix1 1
        else ⊥
    | _, .fact => fun t => factF (t 0) (t 1)
    | _, .rel => fun t => relF (t 0) (t 1)
    | _, .entry => fun t => entryF (t 0) (t 1) (t 2)

section Sem

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] {n : ℕ}

theorem isBase_iff' (b : BT) (z : OutT A) :
    IsBase b z ↔ z.1 = .inl b ∧ CanonB b (z.2 0) (z.2 1) ∧ ∀ j : Fin 8, 2 ≤ j.val → IsM (z.2 j) := by
  simp only [IsBase, BaseAt, true_and]
  tauto

variable (x : Fin n → OutT A)

theorem realize_isBaseF (b : BT) (i : Fin n) :
    (isBaseF b i).Realize (fun p => (x p.1).2 p.2) ↔
      CanonB b ((x i).2 0) ((x i).2 1) ∧ ∀ j : Fin 8, 2 ≤ j.val → IsM ((x i).2 j) := by
  simp [isBaseF, crd]

theorem realize_baseAtF (i : Fin n) (s0 s1 : Fin n × Fin 8) :
    (baseAtF i s0 s1).Realize (fun p => (x p.1).2 p.2) ↔
      (x i).2 0 = (x s0.1).2 s0.2 ∧ (x i).2 1 = (x s1.1).2 s1.2 ∧
        ∀ j : Fin 8, 2 ≤ j.val → IsM ((x i).2 j) := by
  simp [baseAtF, crd]

theorem realize_tagF (b : BT) (y : Fin 1 → OutT A) :
    (tagF b (y 0).1).Realize (fun p => (y p.1).2 p.2) ↔ IsBase b (y 0) := by
  rw [isBase_iff']
  unfold tagF
  split_ifs with h
  · rw [realize_isBaseF]; simp [h]
  · simp [h]

theorem realize_factF (y : Fin 2 → OutT A) :
    (factF (y 0).1 (y 1).1).Realize (fun p => (y p.1).2 p.2) ↔ FactS (y 0) (y 1) := by
  unfold FactS BaseAt
  rcases h1 : (y 1).1 with b | k
  · simp [factF]
  · simp only [factF]
    split_ifs with h0
    · rw [Formula.realize_inf, realize_validF, realize_baseAtF]
      simp only [crd]
      constructor
      · rintro ⟨hv, e0, e1, hr⟩
        exact ⟨k, rfl, hv, h0, e0, e1, hr⟩
      · rintro ⟨k', hk', hv, -, e0, e1, hr⟩
        cases hk'
        exact ⟨hv, e0, e1, hr⟩
    · simp only [Formula.realize_bot, false_iff]
      rintro ⟨k', hk', -, h0', -⟩
      cases hk'
      exact h0 h0'

theorem realize_relF (y : Fin 2 → OutT A) :
    (relF (y 0).1 (y 1).1).Realize (fun p => (y p.1).2 p.2) ↔ RelS (y 0) (y 1) := by
  unfold RelS BaseAt
  rcases h0 : (y 0).1 with b | k
  · simp [relF]
  · simp only [relF]
    split_ifs with h1
    · rw [Formula.realize_inf, realize_validF, realize_baseAtF]
      simp only [crd]
      constructor
      · rintro ⟨hv, e0, e1, hr⟩
        exact ⟨k, rfl, hv, h1, e0, e1, hr⟩
      · rintro ⟨k', hk', hv, -, e0, e1, hr⟩
        cases hk'
        exact ⟨hv, e0, e1, hr⟩
    · simp only [Formula.realize_bot, false_iff]
      rintro ⟨k', hk', -, h1', -⟩
      cases hk'
      exact h1 h1'

theorem realize_entryF (y : Fin 3 → OutT A) :
    (entryF (y 0).1 (y 1).1 (y 2).1).Realize (fun p => (y p.1).2 p.2) ↔
      EntryS (y 0) (y 1) (y 2) := by
  unfold EntryS BaseAt
  rcases h0 : (y 0).1 with b | k
  · simp [entryF]
  · simp only [entryF, Formula.realize_inf, Formula.realize_sup, realize_validF]
    simp only [crd]
    constructor
    · rintro ⟨hv, h⟩
      refine ⟨k, rfl, hv, ?_⟩
      rcases h with h | h
      · split_ifs at h with hc
        · rw [Formula.realize_inf, realize_isBaseF, realize_baseAtF] at h
          exact Or.inl ⟨(isBase_iff' _ _).mpr ⟨hc.1, h.1⟩, hc.2, h.2⟩
        · exact h.elim
      · split_ifs at h with hc
        · rw [Formula.realize_inf, realize_isBaseF, realize_baseAtF] at h
          exact Or.inr ⟨(isBase_iff' _ _).mpr ⟨hc.1, h.1⟩, hc.2, h.2⟩
        · exact h.elim
    · rintro ⟨k', hk', hv, h⟩
      cases hk'
      refine ⟨hv, ?_⟩
      rcases h with ⟨hb, e, r⟩ | ⟨hb, e, r⟩
      · left
        rw [isBase_iff'] at hb
        rw [if_pos ⟨hb.1, e⟩, Formula.realize_inf, realize_isBaseF, realize_baseAtF]
        exact ⟨hb.2, r⟩
      · right
        rw [isBase_iff'] at hb
        rw [if_pos ⟨hb.1, e⟩, Formula.realize_inf, realize_isBaseF, realize_baseAtF]
        exact ⟨hb.2, r⟩

theorem realize_ltF' (y : Fin 2 → OutT A) :
    (if (y 0).1 = .inl .ix0 ∧ (y 1).1 = .inl .ix1 then
        (isBaseF .ix0 0 ⊓ isBaseF .ix1 1 : Lw.Formula (Fin 2 × Fin 8)) else ⊥).Realize
      (fun p => (y p.1).2 p.2) ↔ IsBase .ix0 (y 0) ∧ IsBase .ix1 (y 1) := by
  rw [isBase_iff', isBase_iff']
  split_ifs with h
  · rw [Formula.realize_inf, realize_isBaseF, realize_isBaseF]
    simp [h]
  · simp only [Formula.realize_bot, false_iff]
    rintro ⟨⟨h0, -⟩, ⟨h1, -⟩⟩
    exact h ⟨h0, h1⟩

variable (A) in
/-- **The interpreted structure is the semantic one.** -/
noncomputable def outEquiv : outInterp.Map A ≃[Spec.L] OutT A where
  toEquiv := Equiv.refl _
  map_fun' := fun f => isEmptyElim f
  map_rel' := fun {n} r x => by
    rw [FOInterpretation.relMap_map]
    cases r with
    | isHead => exact (realize_tagF .hd x).symm
    | isQAtom => exact Iff.rfl
    | isPos =>
      change IsBase .exD (x 0) ∨ IsBase .exU (x 0) ↔ _
      simp only [outInterp, Formula.realize_sup]
      rw [realize_tagF .exD x, realize_tagF .exU x]
    | isNeg =>
      change Lin A ∧ IsBase .exN (x 0) ↔ _
      simp only [outInterp, Formula.realize_inf, realize_linF]
      rw [realize_tagF .exN x]
    | isIdx =>
      change IsBase .ix0 (x 0) ∨ IsBase .ix1 (x 0) ↔ _
      simp only [outInterp, Formula.realize_sup]
      rw [realize_tagF .ix0 x, realize_tagF .ix1 x]
    | lt => exact (realize_ltF' x).symm
    | fact => exact (realize_factF x).symm
    | rel => exact (realize_relF x).symm
    | entry => exact (realize_entryF x).symm

end Sem

end Proof
