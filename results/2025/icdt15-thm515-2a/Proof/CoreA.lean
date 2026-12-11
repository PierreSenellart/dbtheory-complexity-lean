import Proof.CoreBase

/-!
# A product homomorphism is a tiling
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Proof
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity
open Spec (IsHead IsQAtom IsPos IsNeg IsIdx Lt Fact Rel Entry)

section

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]
variable {m : A} (hm : IsM m)
include hm

theorem ft_D (k : AK) (hk : ownerTag k = .exD) {d ρ2 ρ3 : A} (hd : WTDig d)
    (hc : CanonB (relTag k) ρ2 ρ3) (h0 : CanonB (v0Tag k) m m) (h1 : CanonB (v1Tag k) m m)
    (hR : Rule k (cc m d ρ2 ρ3 m m m m)) :
    FT m (mkB m .exD d m) (relTag k) ρ2 ρ3 (mkB m (v0Tag k) m m) (mkB m (v1Tag k) m m) := by
  have hv : AValid k (cc m d ρ2 ρ3 m m m m) := by
    refine ⟨?_, hc, h0, h1, hR⟩
    rw [hk]; exact ⟨hd, hm⟩
  have := ft_of_valid hm hv
  simpa [hk] using this

theorem valid_U (k : AK) (hk : ownerTag k = .exU) {ρ2 ρ3 : A} (hc : CanonB (relTag k) ρ2 ρ3) :
    AValid k (cc m m ρ2 ρ3 m m m m) := by
  refine ⟨?_, hc, ?_, ?_, ?_⟩
  · rw [hk]; exact ⟨hm, hm⟩
  · cases k <;> simp [ownerTag] at hk <;> exact ⟨hm, hm⟩
  · cases k <;> simp [ownerTag] at hk <;> exact ⟨hm, hm⟩
  · cases k <;> simp [ownerTag] at hk <;> trivial

theorem ft_U (k : AK) (hk : ownerTag k = .exU) {ρ2 ρ3 : A} (hc : CanonB (relTag k) ρ2 ρ3) :
    FT m (mkB m .exU m m) (relTag k) ρ2 ρ3 (mkB m .vU m m) (mkB m .vU m m) := by
  have := ft_of_valid hm (valid_U hm k hk hc)
  have e0 : v0Tag k = .vU := by cases k <;> simp [ownerTag] at hk <;> rfl
  have e1 : v1Tag k = .vU := by cases k <;> simp [ownerTag] at hk <;> rfl
  simpa [hk, e0, e1] using this

theorem relOk_U (k : AK) (hk : ownerTag k = .exU) {ρ2 ρ3 : A} (hc : CanonB (relTag k) ρ2 ρ3) :
    RelOk (relTag k) ρ2 ρ3 :=
  ⟨k, _, valid_U hm k hk hc, rfl, rfl, rfl, Or.inl (by rw [hk]; simp)⟩

theorem vAt_eq {p q : Prop} {a b : Bool} (ha : p ↔ a = true) (hb : q ↔ b = true) :
    vAt m p q = mkB m (.vA a b) m m := by
  classical
  unfold vAt
  congr 3
  · cases a <;> simp_all
  · cases b <;> simp_all

/-- The tile of a value. -/
def tOf (z : OutT A) : A := z.2 0
/-- The mode coordinate of a value. -/
def uOf (z : OutT A) : A := z.2 1
/-- The row flag of a value. -/
def rOf (z : OutT A) : Prop := ∃ c s, z.1 = .inl (.vB true c s)
/-- The column flag of a value. -/
def cOf (z : OutT A) : Prop := ∃ r s, z.1 = .inl (.vB r true s)
/-- The mode flag of a value. -/
def sOf (z : OutT A) : Prop := ∃ r c, z.1 = .inl (.vB r c true)

omit hm in
@[simp] theorem tOf_mkB (b : BT) (x0 x1 : A) : tOf (mkB m b x0 x1) = x0 := by simp [tOf, mkB]
omit hm in
@[simp] theorem uOf_mkB (b : BT) (x0 x1 : A) : uOf (mkB m b x0 x1) = x1 := by simp [uOf, mkB]
omit hm in
@[simp] theorem rOf_mkB (r c s : Bool) (x0 x1 : A) : rOf (mkB m (.vB r c s) x0 x1) ↔ r = true := by
  simp [rOf, mkB]
omit hm in
@[simp] theorem cOf_mkB (r c s : Bool) (x0 x1 : A) : cOf (mkB m (.vB r c s) x0 x1) ↔ c = true := by
  simp [cOf, mkB]
omit hm in
@[simp] theorem sOf_mkB (r c s : Bool) (x0 x1 : A) : sOf (mkB m (.vB r c s) x0 x1) ↔ s = true := by
  simp [sOf, mkB]

open Classical in
theorem hpat_of_carry (hL : Lin A) {x x' : A → Prop} {d0 d : A} (hc : Carry x x' d0)
    (hd : WTDig d) : HPat d d0 (decide (x d)) (decide (x' d)) := by
  obtain ⟨hd0, hx0, hx'0, hbelow, habove⟩ := hc
  rcases lt_trichotomy' hL d d0 with h | rfl | h
  · exact Or.inl ⟨h, decide_eq_decide.mpr (hbelow d hd h)⟩
  · exact Or.inr (Or.inl ⟨rfl, by simpa using hx0, by simpa using hx'0⟩)
  · obtain ⟨h1, h2⟩ := habove d hd h
    exact Or.inr (Or.inr ⟨h, by simpa using h1, by simpa using h2⟩)

variable (g : (PT A → OutT A) → OutT A) (hg : PHomX m g)
include hg

/-- **Applying the homomorphism** to a family of facts of the grid. -/
theorem use_phom {ρt : BT} {ρ2 ρ3 : A} (hok : RelOk ρt ρ2 ρ3) {x y x' y' : A → Prop}
    (hD : ∀ d, WTDig d → FT m (mkB m .exD d m) ρt ρ2 ρ3 (vAt m (x d) (y d)) (vAt m (x' d) (y' d)))
    (hU : FT m (mkB m .exU m m) ρt ρ2 ρ3 (mkB m .vU m m) (mkB m .vU m m)) :
    ∃ k c, AValid k c ∧ ownerTag k = .exN ∧ relTag k = ρt ∧ c 2 = ρ2 ∧ c 3 = ρ3 ∧
      g (Pxy m x y) = mkB m (v0Tag k) (c 4) (c 5) ∧ g (Pxy m x' y') = mkB m (v1Tag k) (c 6) (c 7) :=
  ft_owner_exN hm (hg ρt ρ2 ρ3 hok _ _ (ft_all hm _ _ (fun d hd => by
    rw [pxy_eD, pxy_eD]; exact hD d hd) (by rw [pxy_eU, pxy_eU]; exact hU)))

open Classical in
theorem cell_fact (x y : A → Prop) : ∃ r c s t u, g (Pxy m x y) = mkB m (.vB r c s) t u ∧
    WTTile t ∧ (s = true → Good u) ∧ (s = false → IsM u) := by
  obtain ⟨k, c, hv, hk1, hk2, -, -, h0, -⟩ := use_phom hm g hg (ρt := .rCell) (ρ2 := m) (ρ3 := m)
    (relOk_U hm .uCell rfl ⟨hm, hm⟩) (x := x) (y := y) (x' := x) (y' := y)
    (fun d hd => by
      rw [vAt_eq hm (decide_eq_true_iff.symm) (decide_eq_true_iff.symm)]
      exact ft_D hm (.dCell (decide (x d)) (decide (y d))) rfl hd ⟨hm, hm⟩ ⟨hm, hm⟩ ⟨hm, hm⟩
        trivial)
    (ft_U hm .uCell rfl ⟨hm, hm⟩)
  cases k <;> simp [ownerTag, relTag] at hk1 hk2
  case nCell r cc s =>
    obtain ⟨-, -, ⟨ht, hs1, hs2⟩, -⟩ := hv
    exact ⟨r, cc, s, _, _, h0, ht, hs1, hs2⟩

/-- The empty position. -/
abbrev E0 : A → Prop := fun _ => False
/-- The full position. -/
abbrev DD : A → Prop := fun z => WTDig z

theorem start_fact : WTStart (tOf (g (Pxy m E0 E0))) := by
  obtain ⟨k, c, hv, hk1, hk2, -, -, h0, -⟩ := use_phom hm g hg (ρt := .rStart) (ρ2 := m) (ρ3 := m)
    (relOk_U hm .uStart rfl ⟨hm, hm⟩) (x := E0) (y := E0) (x' := E0) (y' := E0)
    (fun d hd => by
      rw [vAt_eq hm (a := false) (b := false) (by simp) (by simp)]
      exact ft_D hm .dStart rfl hd ⟨hm, hm⟩ ⟨hm, hm⟩ ⟨hm, hm⟩ trivial)
    (ft_U hm .uStart rfl ⟨hm, hm⟩)
  cases k <;> simp [ownerTag, relTag] at hk1 hk2
  case nStart r cc s =>
    obtain ⟨-, -, -, -, -, -, hs⟩ := hv
    rw [h0]; simpa [v0Tag, v1Tag] using hs

open Classical in
theorem edgeL_fact (y : A → Prop) :
    WTEdgeL (tOf (g (Pxy m E0 y))) ∧ (rOf (g (Pxy m E0 y)) → WTAcc (tOf (g (Pxy m E0 y)))) := by
  obtain ⟨k, c, hv, hk1, hk2, -, -, h0, -⟩ := use_phom hm g hg (ρt := .rEL) (ρ2 := m) (ρ3 := m)
    (relOk_U hm .uEL rfl ⟨hm, hm⟩) (x := E0) (y := y) (x' := E0) (y' := y)
    (fun d hd => by
      rw [vAt_eq hm (a := false) (b := decide (y d)) (by simp) (decide_eq_true_iff.symm)]
      exact ft_D hm (.dEL (decide (y d))) rfl hd ⟨hm, hm⟩ ⟨hm, hm⟩ ⟨hm, hm⟩ trivial)
    (ft_U hm .uEL rfl ⟨hm, hm⟩)
  cases k <;> simp [ownerTag, relTag] at hk1 hk2
  case nEL r cc s =>
    obtain ⟨-, -, -, -, -, -, he, hr⟩ := hv
    rw [h0]; simpa [v0Tag, v1Tag] using ⟨he, hr⟩

open Classical in
theorem edgeR_fact (y : A → Prop) : WTEdgeR (tOf (g (Pxy m DD y))) := by
  obtain ⟨k, c, hv, hk1, hk2, -, -, h0, -⟩ := use_phom hm g hg (ρt := .rER) (ρ2 := m) (ρ3 := m)
    (relOk_U hm .uER rfl ⟨hm, hm⟩) (x := DD) (y := y) (x' := DD) (y' := y)
    (fun d hd => by
      rw [vAt_eq hm (a := true) (b := decide (y d)) (by simpa using hd) (decide_eq_true_iff.symm)]
      exact ft_D hm (.dER (decide (y d))) rfl hd ⟨hm, hm⟩ ⟨hm, hm⟩ ⟨hm, hm⟩ trivial)
    (ft_U hm .uER rfl ⟨hm, hm⟩)
  cases k <;> simp [ownerTag, relTag] at hk1 hk2
  case nER r cc s =>
    obtain ⟨-, -, -, -, -, -, he⟩ := hv
    rw [h0]; simpa [v0Tag, v1Tag] using he

open Classical in
theorem horiz_fact (hL : Lin A) {x x' : A → Prop} (y : A → Prop) {d0 : A} (hc : Carry x x' d0) :
    WTHoriz (tOf (g (Pxy m x y))) (tOf (g (Pxy m x' y))) ∧
      (rOf (g (Pxy m x' y)) → rOf (g (Pxy m x y)) ∨ WTAcc (tOf (g (Pxy m x' y)))) := by
  obtain ⟨k, c, hv, hk1, hk2, -, -, h0, h1⟩ := use_phom hm g hg (ρt := .rH) (ρ2 := d0) (ρ3 := m)
    (relOk_U hm .uH rfl ⟨hc.1, hm⟩) (x := x) (y := y) (x' := x') (y' := y)
    (fun d hd => by
      rw [vAt_eq hm (decide_eq_true_iff.symm) (decide_eq_true_iff.symm),
        vAt_eq hm (a := decide (x' d)) (b := decide (y d)) (decide_eq_true_iff.symm)
          (decide_eq_true_iff.symm)]
      exact ft_D hm (.dH (decide (x d)) (decide (y d)) (decide (x' d))) rfl hd ⟨hc.1, hm⟩
        ⟨hm, hm⟩ ⟨hm, hm⟩ (hpat_of_carry hm hL hc hd))
    (ft_U hm .uH rfl ⟨hc.1, hm⟩)
  cases k <;> simp [ownerTag, relTag] at hk1 hk2
  case nH r cc s r' c' s' =>
    obtain ⟨-, -, -, -, he, hr⟩ := hv
    rw [h0, h1]; simpa [v0Tag, v1Tag] using ⟨he, hr⟩

open Classical in
theorem vert_fact (hL : Lin A) (x : A → Prop) {y y' : A → Prop} {d0 : A} (hc : Carry y y' d0) :
    WTVert (tOf (g (Pxy m x y))) (tOf (g (Pxy m x y'))) ∧
      (cOf (g (Pxy m x y')) → cOf (g (Pxy m x y)) ∨ rOf (g (Pxy m x y'))) := by
  obtain ⟨k, c, hv, hk1, hk2, -, -, h0, h1⟩ := use_phom hm g hg (ρt := .rV) (ρ2 := d0) (ρ3 := m)
    (relOk_U hm .uV rfl ⟨hc.1, hm⟩) (x := x) (y := y) (x' := x) (y' := y')
    (fun d hd => by
      rw [vAt_eq hm (decide_eq_true_iff.symm) (decide_eq_true_iff.symm),
        vAt_eq hm (a := decide (x d)) (b := decide (y' d)) (decide_eq_true_iff.symm)
          (decide_eq_true_iff.symm)]
      exact ft_D hm (.dV (decide (x d)) (decide (y d)) (decide (y' d))) rfl hd ⟨hc.1, hm⟩
        ⟨hm, hm⟩ ⟨hm, hm⟩ (hpat_of_carry hm hL hc hd))
    (ft_U hm .uV rfl ⟨hc.1, hm⟩)
  cases k <;> simp [ownerTag, relTag] at hk1 hk2
  case nV r cc s r' c' s' =>
    obtain ⟨-, -, -, -, he, hr⟩ := hv
    rw [h0, h1]; simpa [v0Tag, v1Tag] using ⟨he, hr⟩

open Classical in
theorem bot_fact (x : A → Prop) : cOf (g (Pxy m x E0)) → rOf (g (Pxy m x E0)) := by
  obtain ⟨k, c, hv, hk1, hk2, -, -, h0, -⟩ := use_phom hm g hg (ρt := .rBot) (ρ2 := m) (ρ3 := m)
    (relOk_U hm .uBot rfl ⟨hm, hm⟩) (x := x) (y := E0) (x' := x) (y' := E0)
    (fun d hd => by
      rw [vAt_eq hm (a := decide (x d)) (b := false) (decide_eq_true_iff.symm) (by simp)]
      exact ft_D hm (.dBot (decide (x d))) rfl hd ⟨hm, hm⟩ ⟨hm, hm⟩ ⟨hm, hm⟩ trivial)
    (ft_U hm .uBot rfl ⟨hm, hm⟩)
  cases k <;> simp [ownerTag, relTag] at hk1 hk2
  case nBot r cc s =>
    obtain ⟨-, -, -, -, -, -, he⟩ := hv
    rw [h0]; simpa [v0Tag, v1Tag] using he

theorem top_fact : cOf (g (Pxy m DD DD)) := by
  obtain ⟨k, c, hv, hk1, hk2, -, -, h0, -⟩ := use_phom hm g hg (ρt := .rTop) (ρ2 := m) (ρ3 := m)
    (relOk_U hm .uTop rfl ⟨hm, hm⟩) (x := DD) (y := DD) (x' := DD) (y' := DD)
    (fun d hd => by
      rw [vAt_eq hm (a := true) (b := true) (by simpa using hd) (by simpa using hd)]
      exact ft_D hm .dTop rfl hd ⟨hm, hm⟩ ⟨hm, hm⟩ ⟨hm, hm⟩ trivial)
    (ft_U hm .uTop rfl ⟨hm, hm⟩)
  cases k <;> simp [ownerTag, relTag] at hk1 hk2
  case nTop r cc s =>
    obtain ⟨-, -, -, -, -, -, he⟩ := hv
    rw [h0]; simpa [v0Tag, v1Tag] using he

open Classical in
theorem seg_fact (x : A → Prop) {u : A} (hu : Good u) (hseg : ∀ z, x z ↔ InSeg z u) :
    WTFirst u (tOf (g (Pxy m x E0))) := by
  obtain ⟨k, c, hv, hk1, hk2, hc2, -, h0, -⟩ := use_phom hm g hg (ρt := .rSeg) (ρ2 := u) (ρ3 := m)
    (relOk_U hm .uSeg rfl ⟨hu, hm⟩) (x := x) (y := E0) (x' := x) (y' := E0)
    (fun d hd => by
      rw [vAt_eq hm (a := decide (x d)) (b := false) (decide_eq_true_iff.symm) (by simp)]
      exact ft_D hm (.dSeg (decide (x d))) rfl hd ⟨hu, hm⟩ ⟨hm, hm⟩ ⟨hm, hm⟩
        (by simpa [Rule] using hseg d))
    (ft_U hm .uSeg rfl ⟨hu, hm⟩)
  cases k <;> simp [ownerTag, relTag] at hk1 hk2
  case nSeg r cc =>
    obtain ⟨-, -, -, -, -, -, -, he⟩ := hv
    rw [h0]; rw [← hc2]; simpa [v0Tag] using he

open Classical in
theorem ns_fact (x : A → Prop) {u j : A} (hu : Good u) (hj : WTDig j)
    (hne : ¬(x j ↔ InSeg j u)) : ¬(sOf (g (Pxy m x E0)) ∧ uOf (g (Pxy m x E0)) = u) := by
  obtain ⟨k, c, hv, hk1, hk2, hc2, -, h0, -⟩ := use_phom hm g hg (ρt := .rNS) (ρ2 := u) (ρ3 := j)
    (relOk_U hm .uNS rfl ⟨hu, hj⟩) (x := x) (y := E0) (x' := x) (y' := E0)
    (fun d hd => by
      rw [vAt_eq hm (a := decide (x d)) (b := false) (decide_eq_true_iff.symm) (by simp)]
      refine ft_D hm (.dNS (decide (x d))) rfl hd ⟨hu, hj⟩ ⟨hm, hm⟩ ⟨hm, hm⟩ ?_
      simp only [Rule, cc, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.tail_cons, Matrix.head_cons, decide_eq_true_eq]
      rintro rfl
      tauto)
    (ft_U hm .uNS rfl ⟨hu, hj⟩)
  cases k <;> simp [ownerTag, relTag] at hk1 hk2
  case nNS r cc s =>
    obtain ⟨-, -, -, -, -, -, he⟩ := hv
    rw [h0]; rw [← hc2]; simpa [v0Tag] using he

open Classical in
theorem br_fact (x : A → Prop) {j : A} (hj : WTDig j) (hxj : x j) :
    sOf (g (Pxy m x E0)) ∨ WTBase (tOf (g (Pxy m x E0))) := by
  obtain ⟨k, c, hv, hk1, hk2, -, -, h0, -⟩ := use_phom hm g hg (ρt := .rBR) (ρ2 := j) (ρ3 := m)
    (relOk_U hm .uBR rfl ⟨hj, hm⟩) (x := x) (y := E0) (x' := x) (y' := E0)
    (fun d hd => by
      rw [vAt_eq hm (a := decide (x d)) (b := false) (decide_eq_true_iff.symm) (by simp)]
      refine ft_D hm (.dBR (decide (x d))) rfl hd ⟨hj, hm⟩ ⟨hm, hm⟩ ⟨hm, hm⟩ ?_
      simp only [Rule, cc, Matrix.cons_val_zero, Matrix.cons_val_two, decide_eq_true_eq]
      rintro rfl; exact hxj)
    (ft_U hm .uBR rfl ⟨hj, hm⟩)
  cases k <;> simp [ownerTag, relTag] at hk1 hk2
  case nBR r cc s =>
    obtain ⟨-, -, -, -, -, -, he⟩ := hv
    rw [h0]; simpa [v0Tag, v1Tag] using he

/-- **A product homomorphism is a tiling.** -/
theorem tileable_of_phom [Finite A] (hL : Lin A) : (wideTileData A).Tileable := by
  classical
  let T : (A → Prop) → (A → Prop) → A := fun x y => tOf (g (Pxy m x y))
  let τ : WPoint A → WPoint A → WPoint A := fun p q => match p, q with
    | .inl x, .inl y => .inr (T x y)
    | p, _ => p
  have hτ : ∀ x y, τ (.inl x) (.inl y) = .inr (T x y) := fun _ _ => rfl
  have hDD : IsDigSet (DD (A := A)) := fun _ h => h
  have hE0 : IsDigSet (E0 (A := A)) := fun _ h => h.elim
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q hp hq
    obtain ⟨x, rfl, -⟩ := (wtpPosn_iff p).mp hp
    obtain ⟨y, rfl, -⟩ := (wtpPosn_iff q).mp hq
    rw [hτ]
    obtain ⟨r, c, s, t, u, h, ht, -⟩ := cell_fact hm g hg x y
    show WTTile (T x y)
    simp only [T, h, tOf_mkB]; exact ht
  · intro p q hp hq
    obtain ⟨x, rfl, hx⟩ := (wtpPosn_iff p).mp hp
    rw [minPos_iff hL] at hq
    subst hq
    rw [hτ]
    refine ⟨fun hmin => ?_, fun hmin => ?_⟩
    · rw [minPos_iff hL] at hmin
      cases hmin
      exact start_fact hm g hg
    · have hne : ∃ j, x j := by
        by_contra hno
        push Not at hno
        apply hmin
        rw [minPos_iff hL]
        exact congrArg Sum.inl (set_ext fun z => iff_of_false (hno z) id)
      obtain ⟨j, hxj⟩ := hne
      by_cases hseg : ∃ u, Good u ∧ ∀ z, x z ↔ InSeg z u
      · obtain ⟨u, hu, hs⟩ := hseg
        exact Or.inl ⟨u, hs, seg_fact hm g hg x hu hs⟩
      · right
        refine ⟨fun u' hu' => ?_, ?_⟩
        · rcases u' with u' | t'
          · exact hu'
          · obtain ⟨u, hs, hf⟩ := hu'
            exact hseg ⟨u, ⟨⟨t', hf⟩, fun y hy => hx y ((hs y).mpr hy)⟩, hs⟩
        · obtain ⟨r, c, s, t, u0, h, -, hs1, -⟩ := cell_fact hm g hg x E0
          have hsf : s = false := by
            by_contra hst
            have hst' : s = true := by simpa using hst
            have hgood := hs1 hst'
            have hne : ∃ z, ¬(x z ↔ InSeg z u0) := by
              by_contra hall
              push Not at hall
              exact hseg ⟨u0, hgood, hall⟩
            obtain ⟨z, hz⟩ := hne
            have hzd : WTDig z := by
              by_cases hxz : x z
              · exact hx z hxz
              · by_cases hsz : InSeg z u0
                · exact hgood.2 z hsz
                · exact absurd (iff_of_false hxz hsz) hz
            apply ns_fact hm g hg x hgood hzd hz
            rw [h, sOf_mkB, uOf_mkB]
            exact ⟨hst', rfl⟩
          rcases br_fact hm g hg x (hx j hxj) hxj with h' | h'
          · rw [h, sOf_mkB] at h'; rw [hsf] at h'; cases h'
          · exact h'
  · intro p q hq hp
    rw [minPos_iff hL] at hp
    subst hp
    obtain ⟨y, rfl, -⟩ := (wtpPosn_iff q).mp hq
    rw [hτ]
    exact (edgeL_fact hm g hg y).1
  · intro p q hq hp
    rw [maxPos_iff hL] at hp
    subst hp
    obtain ⟨y, rfl, -⟩ := (wtpPosn_iff q).mp hq
    rw [hτ]
    exact edgeR_fact hm g hg y
  · intro p p' q hs hq
    obtain ⟨x, rfl, hx⟩ := (wtpPosn_iff p).mp hs.1
    obtain ⟨x', rfl, hx'⟩ := (wtpPosn_iff p').mp hs.2.1
    obtain ⟨y, rfl, -⟩ := (wtpPosn_iff q).mp hq
    obtain ⟨d, hc⟩ := (succPos_iff hL hx hx').mp hs
    rw [hτ, hτ]
    exact (horiz_fact hm g hg hL y hc).1
  · intro p q q' hp hs
    obtain ⟨x, rfl, -⟩ := (wtpPosn_iff p).mp hp
    obtain ⟨y, rfl, hy⟩ := (wtpPosn_iff q).mp hs.1
    obtain ⟨y', rfl, hy'⟩ := (wtpPosn_iff q').mp hs.2.1
    obtain ⟨d, hc⟩ := (succPos_iff hL hy hy').mp hs
    rw [hτ, hτ]
    exact (vert_fact hm g hg hL x hc).1
  · by_contra hno
    have hacc : ∀ x y, IsDigSet x → IsDigSet y → ¬ WTAcc (T x y) := fun x y hx hy h =>
      hno ⟨.inl x, .inl y, hx, hy, by rw [hτ]; exact h⟩
    have hr : ∀ y, IsDigSet y → ∀ x, IsDigSet x → ¬ rOf (g (Pxy m x y)) := by
      intro y hy
      refine pos_induction hL (fun x => ¬ rOf (g (Pxy m x y))) ?_ ?_
      · intro h
        exact hacc _ _ hE0 hy ((edgeL_fact hm g hg y).2 h)
      · rintro s s' hs hs' ⟨d, hc⟩ ih h
        rcases (horiz_fact hm g hg hL y hc).2 h with h1 | h1
        · exact ih h1
        · exact hacc _ _ hs' hy h1
    have hc : ∀ y, IsDigSet y → ¬ cOf (g (Pxy m DD y)) := by
      refine pos_induction hL (fun y => ¬ cOf (g (Pxy m DD y))) ?_ ?_
      · intro h
        exact hr _ hE0 _ hDD (bot_fact hm g hg DD h)
      · rintro s s' hs hs' ⟨d, hcar⟩ ih h
        rcases (vert_fact hm g hg hL DD hcar).2 h with h1 | h1
        · exact ih h1
        · exact hr _ hs' _ hDD h1
    exact hc _ hDD (top_fact hm g hg)

end

end Proof
