import Proof.OutHom

/-!
# The grid inside the product: shared definitions
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Proof
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity
open Spec (IsHead IsQAtom IsPos IsNeg IsIdx Lt Fact Rel Entry)

open Classical in
/-- The value of the digit examples at the bits `p`, `q`. -/
noncomputable def vAt {A : Type} (m : A) (p q : Prop) : OutT A := mkB m (.vA (decide p) (decide q)) m m

section

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]

/-- The positive examples, as elements of the product's index set. -/
abbrev PT (A : Type) [Language.wtile.Structure A] [LinearOrder A] : Type := PosT (OutT A)

open Classical in
/-- **The product element of the cell `(x, y)` of the grid.** -/
noncomputable def Pxy (m : A) (x y : A → Prop) : PT A → OutT A := fun e =>
  if e.1.1 = .inl .exD then vAt m (x (e.1.2 0)) (y (e.1.2 0)) else mkB m .vU m m

variable {m : A} (hm : IsM m)
include hm

theorem isPos_mkB_exD {d : A} (hd : WTDig d) : IsPos (mkB m .exD d m) :=
  (isPos_iff _).mpr (Or.inl ((isBase_iff hm _ _).mpr ⟨d, m, ⟨hd, hm⟩, rfl⟩))

theorem isPos_mkB_exU : IsPos (mkB m .exU m m) :=
  (isPos_iff _).mpr (Or.inr ((isBase_m_iff hm (by simp) _).mpr rfl))

/-- The digit example of `d`. -/
def eD {d : A} (hd : WTDig d) : PT A := ⟨mkB m .exD d m, isPos_mkB_exD hm hd⟩

/-- The unit example. -/
def eU : PT A := ⟨mkB m .exU m m, isPos_mkB_exU hm⟩

theorem pt_cases (e : PT A) : (∃ d, ∃ hd : WTDig d, e = eD hm hd) ∨ e = eU hm := by
  obtain ⟨z, hz⟩ := e
  rcases (isPos_iff z).mp hz with h | h
  · obtain ⟨x0, x1, ⟨hd, hx1⟩, rfl⟩ := (isBase_iff hm _ _).mp h
    left
    refine ⟨x0, hd, ?_⟩
    simp only [eD, isM_unique hx1 hm]
  · right
    rw [isBase_m_iff hm (by simp)] at h
    subst h; rfl

theorem pxy_eD (x y : A → Prop) {d : A} (hd : WTDig d) :
    Pxy m x y (eD hm hd) = vAt m (x d) (y d) := by
  simp [Pxy, eD, mkB]

theorem pxy_eU (x y : A → Prop) : Pxy m x y (eU hm) = mkB m .vU m m := by
  simp [Pxy, eU, mkB]; rfl

theorem vAt_inj {p q p' q' : Prop} (h : vAt m p q = vAt m p' q') : (p ↔ p') ∧ (q ↔ q') := by
  have := (mkB_inj hm h).1
  simp only [BT.vA.injEq, decide_eq_decide] at this
  exact this

theorem pxy_inj {x y x' y' : A → Prop} (hx : IsDigSet x) (hy : IsDigSet y) (hx' : IsDigSet x')
    (hy' : IsDigSet y') (h : Pxy m x y = Pxy m x' y') : x = x' ∧ y = y' := by
  have key : ∀ z, WTDig z → (x z ↔ x' z) ∧ (y z ↔ y' z) := fun z hz => by
    have := congrFun h (eD hm hz)
    rw [pxy_eD, pxy_eD] at this
    exact vAt_inj hm this
  refine ⟨set_ext fun z => ?_, set_ext fun z => ?_⟩
  · by_cases hz : WTDig z
    · exact (key z hz).1
    · exact iff_of_false (fun h => hz (hx z h)) (fun h => hz (hx' z h))
  · by_cases hz : WTDig z
    · exact (key z hz).2
    · exact iff_of_false (fun h => hz (hy z h)) (fun h => hz (hy' z h))

/-- The facts of an atom. -/
theorem ft_of_valid {k : AK} {c : Fin 8 → A} (hv : AValid k c) :
    FT m (mkB m (ownerTag k) (c 0) (c 1)) (relTag k) (c 2) (c 3)
      (mkB m (v0Tag k) (c 4) (c 5)) (mkB m (v1Tag k) (c 6) (c 7)) :=
  ⟨k, c, hv, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Facts of all positive examples at once**: the digit examples and the unit example. -/
theorem ft_all {ρt : BT} {ρ2 ρ3 : A} (φ0 φ1 : PT A → OutT A)
    (hD : ∀ d (hd : WTDig d), FT m (mkB m .exD d m) ρt ρ2 ρ3 (φ0 (eD hm hd)) (φ1 (eD hm hd)))
    (hU : FT m (mkB m .exU m m) ρt ρ2 ρ3 (φ0 (eU hm)) (φ1 (eU hm))) :
    ∀ e : PT A, FT m e.1 ρt ρ2 ρ3 (φ0 e) (φ1 e) := by
  intro e
  rcases pt_cases hm e with ⟨d, hd, rfl⟩ | rfl
  · exact hD d hd
  · exact hU

/-- The coordinates of an atom, in order. -/
abbrev cc (m o0 r2 r3 a4 a5 a6 a7 : A) : Fin 8 → A := ![o0, m, r2, r3, a4, a5, a6, a7]

theorem ft_owner_exN {ρt : BT} {ρ2 ρ3 : A} {w0 w1 : OutT A}
    (h : FT m (mkB m .exN m m) ρt ρ2 ρ3 w0 w1) :
    ∃ k c, AValid k c ∧ ownerTag k = .exN ∧ relTag k = ρt ∧ c 2 = ρ2 ∧ c 3 = ρ3 ∧
      w0 = mkB m (v0Tag k) (c 4) (c 5) ∧ w1 = mkB m (v1Tag k) (c 6) (c 7) := by
  obtain ⟨k, c, hv, he, h1, h2, h3, h4, h5⟩ := h
  exact ⟨k, c, hv, (mkB_inj hm he).1.symm, h1, h2, h3, h4, h5⟩

theorem ft_owner_exD {d : A} {ρt : BT} {ρ2 ρ3 : A} {w0 w1 : OutT A}
    (h : FT m (mkB m .exD d m) ρt ρ2 ρ3 w0 w1) :
    ∃ k c, AValid k c ∧ ownerTag k = .exD ∧ c 0 = d ∧ relTag k = ρt ∧ c 2 = ρ2 ∧ c 3 = ρ3 ∧
      w0 = mkB m (v0Tag k) m m ∧ w1 = mkB m (v1Tag k) m m := by
  obtain ⟨k, c, hv, he, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨e1, e2, -⟩ := mkB_inj hm he
  have hk : ownerTag k = .exD := e1.symm
  have hv0 : IsM (c 4) ∧ IsM (c 5) := by
    have := hv.2.2.1
    cases k <;> simp [ownerTag] at hk <;> exact this
  have hv1 : IsM (c 6) ∧ IsM (c 7) := by
    have := hv.2.2.2.1
    cases k <;> simp [ownerTag] at hk <;> exact this
  refine ⟨k, c, hv, hk, e2.symm, h1, h2, h3, ?_, ?_⟩
  · rw [h4, isM_unique hv0.1 hm, isM_unique hv0.2 hm]
  · rw [h5, isM_unique hv1.1 hm, isM_unique hv1.2 hm]

theorem ft_owner_exU {ρt : BT} {ρ2 ρ3 : A} {w0 w1 : OutT A}
    (h : FT m (mkB m .exU m m) ρt ρ2 ρ3 w0 w1) :
    ∃ k c, AValid k c ∧ ownerTag k = .exU ∧ relTag k = ρt ∧ c 2 = ρ2 ∧ c 3 = ρ3 ∧
      w0 = mkB m .vU m m ∧ w1 = mkB m .vU m m := by
  obtain ⟨k, c, hv, he, h1, h2, h3, h4, h5⟩ := h
  have hk : ownerTag k = .exU := (mkB_inj hm he).1.symm
  have hv0 : IsM (c 4) ∧ IsM (c 5) := by
    have := hv.2.2.1
    cases k <;> simp [ownerTag] at hk <;> exact this
  have hv1 : IsM (c 6) ∧ IsM (c 7) := by
    have := hv.2.2.2.1
    cases k <;> simp [ownerTag] at hk <;> exact this
  have e0 : v0Tag k = .vU := by cases k <;> simp [ownerTag] at hk <;> rfl
  have e1 : v1Tag k = .vU := by cases k <;> simp [ownerTag] at hk <;> rfl
  refine ⟨k, c, hv, hk, h1, h2, h3, ?_, ?_⟩
  · rw [h4, e0, isM_unique hv0.1 hm, isM_unique hv0.2 hm]
  · rw [h5, e1, isM_unique hv1.1 hm, isM_unique hv1.2 hm]

end

end Proof
