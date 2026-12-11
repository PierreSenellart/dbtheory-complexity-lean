import Proof.Hardness
import DescriptiveComplexity.Problems.Qbf.Defs

/-!
# From the library's `QBFPi 2` to `QData`

A finite structure of the vocabulary `qbf 2`, enumerated by `e : A ≃ Fin n`, gives a
`QData` (`qdataOf`), and `QBFPi 2` holds of the structure iff the `QData` formula holds
(`qbfPi_two_iff`). Together with `ProofHardness.QData.isYes_iff`, this is a (mathematical,
polynomial-size) many-one reduction from `QBFPi 2` to `Problem.IsYes`.
-/

namespace ProofHardness

open FirstOrder Language Structure DescriptiveComplexity

variable {A : Type} [(Language.qbf 2).Structure A] {n : ℕ} (e : A ≃ Fin n)

open Classical in
/-- Read an element index back, with a default outside the range. -/
noncomputable def lift1 (P : A → Prop) (i : ℕ) : Bool :=
  if h : i < n then decide (P (e.symm ⟨i, h⟩)) else false

open Classical in
noncomputable def lift2 (P : A → A → Prop) (i j : ℕ) : Bool :=
  if h : i < n ∧ j < n then decide (P (e.symm ⟨i, h.1⟩) (e.symm ⟨j, h.2⟩)) else false

/-- The `QData` of an enumerated `qbf 2` structure. -/
noncomputable def qdataOf : QData where
  n := n
  cl := lift1 e fun c => RelMap (qbfIsClause (k := 2)) ![c]
  pos := lift2 e fun c x => RelMap (qbfPosIn (k := 2)) ![c, x]
  neg := lift2 e fun c x => RelMap (qbfNegIn (k := 2)) ![c, x]
  b0 := lift1 e fun x => RelMap (qbfBlock (k := 2) 0) ![x]
  b1 := lift1 e fun x => RelMap (qbfBlock (k := 2) 1) ![x]

theorem lift1_e (P : A → Prop) (a : A) : lift1 e P (e a) = true ↔ P a := by
  classical
  simp [lift1]

theorem lift2_e (P : A → A → Prop) (a b : A) :
    lift2 e P (e a) (e b) = true ↔ P a b := by
  classical
  simp [lift2]

theorem qbfVal_two (νs : Fin 2 → A → Prop) (x : A) :
    qbfVal νs x ↔ (RelMap (qbfBlock (k := 2) 0) ![x] ∧ νs 0 x) ∨
      (RelMap (qbfBlock (k := 2) 1) ![x] ∧ νs 1 x) := by
  simp only [qbfVal, Fin.exists_fin_two]

theorem val_qdataOf (x : A) (p r : Bool) :
    (qdataOf e).val (e x) p r = true ↔
      (RelMap (qbfBlock (k := 2) 0) ![x] ∧ p = true) ∨
        (RelMap (qbfBlock (k := 2) 1) ![x] ∧ r = true) := by
  simp [QData.val, qdataOf, lift1_e]

theorem litOk_qdataOf (c x : A) (v : Bool) :
    (qdataOf e).litOk (e c) (e x) v = true ↔
      (RelMap (qbfPosIn (k := 2)) ![c, x] ∧ v = true) ∨
        (RelMap (qbfNegIn (k := 2)) ![c, x] ∧ v = false) := by
  simp [QData.litOk, qdataOf, lift2_e]

theorem qbfPi_two_iff [Finite A] : (QBFPi 2) A ↔ (qdataOf e).Holds := by
  classical
  show altQuant A 2 (fun νs => QbfMatrix true νs) false ↔ _
  simp only [altQuant, QbfMatrix, CnfSat, CnfSatWith, if_false, Bool.false_eq_true]
  simp only [QData.Holds, QData.Sat]
  have hcons0 : ∀ (ν ν' : A → Prop), (Fin.cons ν (Fin.cons ν' Fin.elim0 : Fin 1 → A → Prop) :
      Fin 2 → A → Prop) 0 = ν := fun _ _ => rfl
  have hcons1 : ∀ (ν ν' : A → Prop), (Fin.cons ν (Fin.cons ν' Fin.elim0 : Fin 1 → A → Prop) :
      Fin 2 → A → Prop) 1 = ν' := fun _ _ => rfl
  simp only [qbfVal_two, hcons0, hcons1]
  constructor
  · intro h α
    obtain ⟨ν', hν'⟩ := h (fun a => α (e a) = true)
    refine ⟨fun i => if hi : i < n then decide (ν' (e.symm ⟨i, hi⟩)) else false, ?_⟩
    intro c hc hcl
    let c' := e.symm ⟨c, hc⟩
    have hcc : c = (e c' : ℕ) := by simp [c']
    rw [hcc] at hcl ⊢
    simp only [qdataOf, lift1_e] at hcl
    obtain ⟨x', hx'⟩ := hν' c' hcl
    refine ⟨e x', (e x').isLt, ?_⟩
    rw [litOk_qdataOf]
    have hv : (qdataOf e).val (e x') (α (e x')) (if hi : (e x' : ℕ) < n then
        decide (ν' (e.symm ⟨e x', hi⟩)) else false) = true ↔
        (RelMap (qbfBlock (k := 2) 0) ![x'] ∧ α (e x') = true) ∨
          (RelMap (qbfBlock (k := 2) 1) ![x'] ∧ ν' x') := by
      rw [val_qdataOf]
      simp
    rcases hx' with ⟨hp, hval⟩ | ⟨hn, hval⟩
    · exact Or.inl ⟨hp, hv.mpr hval⟩
    · refine Or.inr ⟨hn, ?_⟩
      by_contra hne
      exact hval (hv.mp (by simpa using hne))
  · intro h ν
    obtain ⟨ν', hν'⟩ := h (fun i => if hi : i < n then decide (ν (e.symm ⟨i, hi⟩)) else false)
    refine ⟨fun a => ν' (e a) = true, ?_⟩
    intro c hcl
    have hcl' : (qdataOf e).cl (e c) = true := by
      simp only [qdataOf, lift1_e]; exact hcl
    obtain ⟨x, hx, hl⟩ := hν' (e c) (e c).isLt hcl'
    let x' := e.symm ⟨x, hx⟩
    have hxx : x = (e x' : ℕ) := by simp [x']
    rw [hxx, litOk_qdataOf] at hl
    refine ⟨x', ?_⟩
    have hv : ∀ v : Bool, (qdataOf e).val (e x') (if hi : (e x' : ℕ) < n then
        decide (ν (e.symm ⟨e x', hi⟩)) else false) (ν' (e x')) = v ↔
        (((RelMap (qbfBlock (k := 2) 0) ![x'] ∧ ν x') ∨
          (RelMap (qbfBlock (k := 2) 1) ![x'] ∧ ν' (e x') = true)) ↔ v = true) := by
      intro v
      cases v
      · rw [Bool.eq_false_iff, ne_eq, val_qdataOf]; simp
      · rw [val_qdataOf]; simp
    rcases hl with ⟨hp, hval⟩ | ⟨hn, hval⟩
    · exact Or.inl ⟨hp, ((hv _).mp hval).mpr rfl⟩
    · exact Or.inr ⟨hn, fun h' => by simpa using ((hv _).mp hval).mp h'⟩

/-- The verified mathematical reduction: `QBFPi 2` on an enumerated finite structure is
equivalent to the instance `(qdataOf e).inst` being a yes-instance. -/
theorem qbfPi_two_iff_isYes [Finite A] : (QBFPi 2) A ↔ Problem.IsYes (qdataOf e).inst :=
  (qbfPi_two_iff e).trans (QData.isYes_iff _).symm

end ProofHardness
