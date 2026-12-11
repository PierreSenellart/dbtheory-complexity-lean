import Proof.CoreA

/-!
# A tiling is a product homomorphism
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace Proof
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity
open Spec (IsHead IsQAtom IsPos IsNeg IsIdx Lt Fact Rel Entry)

section

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Finite A]
variable (hL : Lin A)
include hL

theorem wmSetLe_refl' (x : A → Prop) : WMSetLe WTLe x x := (isLinOrd_wmSetLe hL).1 x

theorem le_succ_cases {x x1 x' : A → Prop}
    (hs : SuccPos (wideTileData A).Le (wideTileData A).Posn (.inl x) (.inl x1))
    (hx' : IsDigSet x') (h : WMSetLe WTLe x' x1) : WMSetLe WTLe x' x ∨ x' = x1 := by
  rcases (isLinOrd_wmSetLe hL).2.2.2 x' x with h1 | h1
  · exact Or.inl h1
  · rcases hs.2.2.2.2 (.inl x') hx' h1 h with h2 | h2
    · cases h2; exact Or.inl (wmSetLe_refl' hL _)
    · cases h2; exact Or.inr rfl

theorem le_E0 {x' : A → Prop} (h : WMSetLe WTLe x' E0) : x' = E0 :=
  (isLinOrd_wmSetLe hL).2.2.1 _ _ h (wmSetLe_of_empty hL (fun _ h => h) x')

theorem le_DD {x' : A → Prop} (hx' : IsDigSet x') : WMSetLe WTLe x' DD :=
  wmSetLe_of_subset' hL hx'

/-! ### The data read off a tiling -/

variable (m : A) (τ : WPoint A → WPoint A → WPoint A)

/-- The tile of a cell. -/
def tl (x y : A → Prop) : A :=
  match τ (.inl x) (.inl y) with
  | .inr t => t
  | .inl _ => m

/-- The row flag: an accepting tile at or left of the cell. -/
def rf (x y : A → Prop) : Prop :=
  ∃ x', IsDigSet x' ∧ WMSetLe WTLe x' x ∧ WTAcc (tl m τ x' y)

/-- The column flag: a row flag at or below the cell. -/
def cf (x y : A → Prop) : Prop := ∃ y', IsDigSet y' ∧ WMSetLe WTLe y' y ∧ rf m τ x y'

/-- The mode: the cell is a bottom-row cell of the file. -/
def md (x y : A → Prop) : Prop := (∀ z, ¬ y z) ∧ ∃ u, Good u ∧ ∀ z, x z ↔ InSeg z u

open Classical in
/-- The element of the file the cell belongs to. -/
noncomputable def uu (x y : A → Prop) : A := if h : md x y then h.2.choose else m

open Classical in
/-- The value of a cell. -/
noncomputable def val (x y : A → Prop) : OutT A :=
  mkB m (.vB (decide (rf m τ x y)) (decide (cf m τ x y)) (decide (md x y))) (tl m τ x y) (uu m x y)

open Classical in
/-- The homomorphism. -/
noncomputable def gT (p : PT A → OutT A) : OutT A :=
  if h : ∃ q : (A → Prop) × (A → Prop), IsDigSet q.1 ∧ IsDigSet q.2 ∧ p = Pxy m q.1 q.2 then
    val m τ h.choose.1 h.choose.2 else mkB m .vU m m

variable {m} (hm : IsM m) {τ} (ht : (wideTileData A).IsTiling τ)
include hm

theorem gT_pxy {x y : A → Prop} (hx : IsDigSet x) (hy : IsDigSet y) :
    gT m τ (Pxy m x y) = val m τ x y := by
  have h : ∃ q : (A → Prop) × (A → Prop), IsDigSet q.1 ∧ IsDigSet q.2 ∧
      Pxy m x y = Pxy m q.1 q.2 := ⟨(x, y), hx, hy, rfl⟩
  simp only [gT, h, dite_true]
  obtain ⟨hx', hy', he⟩ := h.choose_spec
  obtain ⟨e1, e2⟩ := pxy_inj hm hx hy hx' hy' he
  have : h.choose = (x, y) := Prod.ext e1.symm e2.symm
  rw [this]

include ht

theorem tau_eq {x y : A → Prop} (hx : IsDigSet x) (hy : IsDigSet y) :
    τ (.inl x) (.inl y) = .inr (tl m τ x y) ∧ WTTile (tl m τ x y) := by
  have h := ht.1 (.inl x) (.inl y) hx hy
  unfold tl
  revert h
  rcases τ (.inl x) (.inl y) with s | t
  · intro h; exact h.elim
  · intro h; exact ⟨rfl, h⟩

theorem uu_spec {x y : A → Prop} (h : md x y) : Good (uu m x y) ∧ ∀ z, x z ↔ InSeg z (uu m x y) := by
  classical
  simp only [uu, h, dite_true]
  exact h.2.choose_spec

theorem uu_eq {x : A → Prop} {u : A} (hx : IsDigSet x) (hu : Good u)
    (hs : ∀ z, x z ↔ InSeg z u) : md x E0 ∧ uu m x E0 = u := by
  have hmd : md x E0 := ⟨fun _ h => h, u, hu, hs⟩
  refine ⟨hmd, ?_⟩
  obtain ⟨hg, hs'⟩ := uu_spec hL hm ht hmd
  exact fileSeg_inj hL hs' hs hg.1 hu.1

open Classical in
theorem canon_val {x y : A → Prop} (hx : IsDigSet x) (hy : IsDigSet y) :
    CanonB (.vB (decide (rf m τ x y)) (decide (cf m τ x y)) (decide (md x y)))
      (tl m τ x y) (uu m x y) := by
  classical
  refine ⟨(tau_eq hL hm ht hx hy).2, fun h => (uu_spec hL hm ht (by simpa using h)).1,
    fun h => ?_⟩
  have : ¬ md x y := by simpa using h
  simp only [uu, this, dite_false]; exact hm

/-- The facts of the bottom row: the file's cell carries the file's tiles. -/
theorem first_of_seg {x : A → Prop} {u : A} (hx : IsDigSet x) (hu : Good u)
    (hs : ∀ z, x z ↔ InSeg z u) : WTFirst u (tl m τ x E0) := by
  have hE0 : IsDigSet (E0 (A := A)) := fun _ h => h.elim
  have hne : ¬ MinPos (wideTileData A).Le (wideTileData A).Posn (.inl x) := by
    rw [minPos_iff hL]
    intro h
    have := congrFun (Sum.inl_injective h) u
    simp only [eq_iff_iff, iff_false] at this
    exact this ((hs u).mpr ⟨hL.1 u, hu.1⟩)
  have hf := (ht.2.1 (.inl x) (.inl E0) hx ((minPos_iff hL _).mpr rfl)).2 hne
  rw [(tau_eq hL hm ht hx hE0).1] at hf
  rcases hf with ⟨u', hs', hf'⟩ | ⟨hno, -⟩
  · have := fileSeg_inj hL hs hs' hu.1 ⟨_, hf'⟩
    subst this; exact hf'
  · obtain ⟨t', ht'⟩ := hu.1
    exact absurd ⟨u, hs, ht'⟩ (hno (.inr t'))

theorem base_of_not_md {x : A → Prop} (hx : IsDigSet x) {j : A} (hxj : x j)
    (hmd : ¬ md x E0) : WTBase (tl m τ x E0) := by
  have hE0 : IsDigSet (E0 (A := A)) := fun _ h => h.elim
  have hne : ¬ MinPos (wideTileData A).Le (wideTileData A).Posn (.inl x) := by
    rw [minPos_iff hL]
    intro h
    have := congrFun (Sum.inl_injective h) j
    simp only [eq_iff_iff, iff_false] at this
    exact this hxj
  have hf := (ht.2.1 (.inl x) (.inl E0) hx ((minPos_iff hL _).mpr rfl)).2 hne
  rw [(tau_eq hL hm ht hx hE0).1] at hf
  rcases hf with ⟨u', hs', hf'⟩ | ⟨-, hb⟩
  · exact absurd ⟨fun _ h => h, u', ⟨⟨_, hf'⟩, fun y hy => hx y ((hs' y).mpr hy)⟩, hs'⟩ hmd
  · exact hb

end

section Fam

/-- The first bit of a value of a digit example. -/
def aOf : BT → Bool
  | .vA a _ => a
  | _ => false

/-- The second bit of a value of a digit example. -/
def bOf : BT → Bool
  | .vA _ b => b
  | _ => false

theorem v0_shape {k : AK} (h : ownerTag k = .exD) : v0Tag k = .vA (aOf (v0Tag k)) (bOf (v0Tag k)) := by
  cases k <;> simp [ownerTag] at h <;> rfl

theorem v1_shape {k : AK} (h : ownerTag k = .exD) : v1Tag k = .vA (aOf (v1Tag k)) (bOf (v1Tag k)) := by
  cases k <;> simp [ownerTag] at h <;> rfl

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] {k : AK} (h1 : ownerTag k = .exD)
  {c : Fin 8 → A}
include h1

theorem famCell (h2 : relTag k = .rCell) : v0Tag k = v1Tag k := by
  cases k <;> simp [ownerTag, relTag] at h1 h2 <;> rfl

theorem famH (h2 : relTag k = .rH) (hR : Rule k c) :
    HPat (c 0) (c 2) (aOf (v0Tag k)) (aOf (v1Tag k)) ∧ bOf (v0Tag k) = bOf (v1Tag k) := by
  cases k <;> simp [ownerTag, relTag] at h1 h2 <;> exact ⟨hR, rfl⟩

theorem famV (h2 : relTag k = .rV) (hR : Rule k c) :
    HPat (c 0) (c 2) (bOf (v0Tag k)) (bOf (v1Tag k)) ∧ aOf (v0Tag k) = aOf (v1Tag k) := by
  cases k <;> simp [ownerTag, relTag] at h1 h2 <;> exact ⟨hR, rfl⟩

theorem famStart (h2 : relTag k = .rStart) :
    aOf (v0Tag k) = false ∧ bOf (v0Tag k) = false ∧ v0Tag k = v1Tag k := by
  cases k <;> simp [ownerTag, relTag] at h1 h2 <;> simp [v0Tag, v1Tag, aOf, bOf]

theorem famEL (h2 : relTag k = .rEL) : aOf (v0Tag k) = false ∧ v0Tag k = v1Tag k := by
  cases k <;> simp [ownerTag, relTag] at h1 h2 <;> simp [v0Tag, v1Tag, aOf]

theorem famER (h2 : relTag k = .rER) : aOf (v0Tag k) = true ∧ v0Tag k = v1Tag k := by
  cases k <;> simp [ownerTag, relTag] at h1 h2 <;> simp [v0Tag, v1Tag, aOf]

theorem famBot (h2 : relTag k = .rBot) : bOf (v0Tag k) = false ∧ v0Tag k = v1Tag k := by
  cases k <;> simp [ownerTag, relTag] at h1 h2 <;> simp [v0Tag, v1Tag, bOf]

theorem famTop (h2 : relTag k = .rTop) :
    aOf (v0Tag k) = true ∧ bOf (v0Tag k) = true ∧ v0Tag k = v1Tag k := by
  cases k <;> simp [ownerTag, relTag] at h1 h2 <;> simp [v0Tag, v1Tag, aOf, bOf]

theorem famSeg (h2 : relTag k = .rSeg) (hR : Rule k c) :
    bOf (v0Tag k) = false ∧ v0Tag k = v1Tag k ∧ (aOf (v0Tag k) = true ↔ InSeg (c 0) (c 2)) := by
  cases k <;> simp [ownerTag, relTag] at h1 h2
  exact ⟨rfl, rfl, hR⟩

theorem famNS (h2 : relTag k = .rNS) (hR : Rule k c) :
    bOf (v0Tag k) = false ∧ v0Tag k = v1Tag k ∧
      (c 0 = c 3 → (aOf (v0Tag k) = true ↔ ¬ InSeg (c 3) (c 2))) := by
  cases k <;> simp [ownerTag, relTag] at h1 h2
  exact ⟨rfl, rfl, hR⟩

theorem famBR (h2 : relTag k = .rBR) (hR : Rule k c) :
    bOf (v0Tag k) = false ∧ v0Tag k = v1Tag k ∧ (c 0 = c 2 → aOf (v0Tag k) = true) := by
  cases k <;> simp [ownerTag, relTag] at h1 h2
  exact ⟨rfl, rfl, hR⟩

end Fam

section Sets

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]

theorem set_eq_of {x x' : A → Prop} (hx : IsDigSet x) (hx' : IsDigSet x')
    (h : ∀ d, WTDig d → (x d ↔ x' d)) : x = x' := set_ext fun z => by
  by_cases hz : WTDig z
  · exact h z hz
  · exact iff_of_false (fun h => hz (hx z h)) (fun h => hz (hx' z h))

theorem carry_of_hpat [Finite A] (hL : Lin A) {x x' : A → Prop} {d0 : A} (hd0 : WTDig d0)
    (hx : IsDigSet x) (hx' : IsDigSet x')
    (h : ∀ d, WTDig d → ∃ a a', (x d ↔ a = true) ∧ (x' d ↔ a' = true) ∧ HPat d d0 a a') :
    Carry x x' d0 := by
  obtain ⟨a, a', ha, ha', hp⟩ := h d0 hd0
  have hd : a = false ∧ a' = true := by
    rcases hp with ⟨h, -⟩ | ⟨-, h1, h2⟩ | ⟨h, -⟩
    · exact absurd h (wmLt_irrefl _)
    · exact ⟨h1, h2⟩
    · exact absurd h (wmLt_irrefl _)
  refine ⟨hd0, fun hx0 => ?_, ha'.mpr hd.2, fun y hy hlt => ?_, fun y hy hlt => ?_⟩
  · have := ha.mp hx0; rw [hd.1] at this; cases this
  · obtain ⟨b, b', hb, hb', hp'⟩ := h y hy
    rcases hp' with ⟨-, e⟩ | ⟨e, -⟩ | ⟨h', -⟩
    · rw [hb, hb', e]
    · exact absurd (e ▸ hlt) (wmLt_irrefl _)
    · exact (wmLt_asymm hlt h').elim
  · obtain ⟨b, b', hb, hb', hp'⟩ := h y hy
    rcases hp' with ⟨h', -⟩ | ⟨e, -⟩ | ⟨-, e1, e2⟩
    · exact (wmLt_asymm hlt h').elim
    · exact absurd (e ▸ hlt) (wmLt_irrefl _)
    · exact ⟨hb.mpr e1, fun h => by have := hb'.mp h; rw [e2] at this; cases this⟩

variable {m : A} (hm : IsM m)
include hm

theorem ft_exN (k : AK) (hk : ownerTag k = .exN) {ρ2 ρ3 t0 u0 t1 u1 : A}
    (hv : AValid k ![m, m, ρ2, ρ3, t0, u0, t1, u1]) :
    FT m (mkB m .exN m m) (relTag k) ρ2 ρ3 (mkB m (v0Tag k) t0 u0) (mkB m (v1Tag k) t1 u1) := by
  have := ft_of_valid hm hv
  simpa [hk] using this

end Sets

section Main

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Finite A] (hL : Lin A)
  {m : A} (hm : IsM m) {τ : WPoint A → WPoint A → WPoint A} (ht : (wideTileData A).IsTiling τ)
include hL hm ht

open Classical in
/-- **A tiling is a product homomorphism.** -/
theorem phom_of_tiling : PHomX m (gT m τ) := by
  intro ρt ρ2 ρ3 hok φ0 φ1 hφ
  obtain ⟨kU, cU, hvU, hkU, hrU, h2U, h3U, hU0, hU1⟩ := ft_owner_exU hm (hφ (eU hm))
  have hcan : CanonB ρt ρ2 ρ3 := by rw [← hrU, ← h2U, ← h3U]; exact hvU.2.1
  have hD := fun d (hd : WTDig d) => ft_owner_exD hm (hφ (eD hm hd))
  choose K C hv hko hc0 hrel hc2 hc3 h0 h1 using hD
  obtain ⟨x0, ex0'⟩ : ∃ x0 : A → Prop, ∀ d, x0 d ↔ ∃ hd : WTDig d, aOf (v0Tag (K d hd)) = true :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨y0, ey0'⟩ : ∃ y0 : A → Prop, ∀ d, y0 d ↔ ∃ hd : WTDig d, bOf (v0Tag (K d hd)) = true :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨x1, ex1'⟩ : ∃ x1 : A → Prop, ∀ d, x1 d ↔ ∃ hd : WTDig d, aOf (v1Tag (K d hd)) = true :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨y1, ey1'⟩ : ∃ y1 : A → Prop, ∀ d, y1 d ↔ ∃ hd : WTDig d, bOf (v1Tag (K d hd)) = true :=
    ⟨_, fun _ => Iff.rfl⟩
  have hx0 : IsDigSet x0 := fun d h => ((ex0' d).mp h).1
  have hy0 : IsDigSet y0 := fun d h => ((ey0' d).mp h).1
  have hx1 : IsDigSet x1 := fun d h => ((ex1' d).mp h).1
  have hy1 : IsDigSet y1 := fun d h => ((ey1' d).mp h).1
  have ex0 : ∀ d (hd : WTDig d), x0 d ↔ aOf (v0Tag (K d hd)) = true := fun d hd =>
    (ex0' d).trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨hd, h⟩⟩
  have ey0 : ∀ d (hd : WTDig d), y0 d ↔ bOf (v0Tag (K d hd)) = true := fun d hd =>
    (ey0' d).trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨hd, h⟩⟩
  have ex1 : ∀ d (hd : WTDig d), x1 d ↔ aOf (v1Tag (K d hd)) = true := fun d hd =>
    (ex1' d).trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨hd, h⟩⟩
  have ey1 : ∀ d (hd : WTDig d), y1 d ↔ bOf (v1Tag (K d hd)) = true := fun d hd =>
    (ey1' d).trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨hd, h⟩⟩
  have hφ0 : φ0 = Pxy m x0 y0 := by
    funext e
    rcases pt_cases hm e with ⟨d, hd, rfl⟩ | rfl
    · rw [h0 d hd, pxy_eD, vAt_eq hm (ex0 d hd) (ey0 d hd), ← v0_shape (hko d hd)]
    · rw [hU0, pxy_eU]
  have hφ1 : φ1 = Pxy m x1 y1 := by
    funext e
    rcases pt_cases hm e with ⟨d, hd, rfl⟩ | rfl
    · rw [h1 d hd, pxy_eD, vAt_eq hm (ex1 d hd) (ey1 d hd), ← v1_shape (hko d hd)]
    · rw [hU1, pxy_eU]
  rw [hφ0, hφ1, gT_pxy hL hm hx0 hy0, gT_pxy hL hm hx1 hy1]
  have hR : ∀ d (hd : WTDig d), Rule (K d hd) (C d hd) := fun d hd => (hv d hd).2.2.2.2
  have hval : ∀ x y, IsDigSet x → IsDigSet y → _ := fun x y hx hy =>
    canon_val hL hm ht (x := x) (y := y) hx hy
  have hE0 : IsDigSet (E0 (A := A)) := fun _ h => h.elim
  have hDD : IsDigSet (DD (A := A)) := fun _ h => h
  -- the two arguments agree for the unary relations
  have same : (∀ d (hd : WTDig d), v0Tag (K d hd) = v1Tag (K d hd)) → x1 = x0 ∧ y1 = y0 := by
    intro hs
    exact ⟨set_eq_of hx1 hx0 fun d hd => by rw [ex1 d hd, ex0 d hd, hs d hd],
      set_eq_of hy1 hy0 fun d hd => by rw [ey1 d hd, ey0 d hd, hs d hd]⟩
  cases kU <;> simp [ownerTag] at hkU <;> simp only [relTag] at hrU <;> subst hrU
  case uCell =>
    obtain ⟨rfl, rfl⟩ := same fun d hd => famCell (hko d hd) (hrel d hd)
    exact ft_exN hm (.nCell (decide (rf m τ x1 y1)) (decide (cf m τ x1 y1)) (decide (md x1 y1))) rfl
      ⟨⟨hm, hm⟩, hcan, hval _ _ hx1 hy1, hval _ _ hx1 hy1, rfl, rfl⟩
  case uH =>
    have hpat := fun d hd => famH (hko d hd) (hrel d hd) (hR d hd)
    have hy : y1 = y0 := set_eq_of hy1 hy0 fun d hd => by rw [ey1 d hd, ey0 d hd, (hpat d hd).2]
    subst hy
    have hcar : Carry x0 x1 ρ2 := carry_of_hpat hL hcan.1 hx0 hx1 fun d hd =>
      ⟨_, _, ex0 d hd, ex1 d hd, by have := (hpat d hd).1; rwa [hc0, hc2] at this⟩
    have hsucc := (succPos_iff hL hx0 hx1).mpr ⟨ρ2, hcar⟩
    have hhor := ht.2.2.2.2.1 (.inl x0) (.inl x1) (.inl y1) hsucc hy1
    rw [(tau_eq hL hm ht hx0 hy1).1, (tau_eq hL hm ht hx1 hy1).1] at hhor
    have hflag : rf m τ x1 y1 → rf m τ x0 y1 ∨ WTAcc (tl m τ x1 y1) := by
      rintro ⟨x', hx', hle, hacc⟩
      rcases le_succ_cases hL hsucc hx' hle with h | rfl
      · exact Or.inl ⟨x', hx', h, hacc⟩
      · exact Or.inr hacc
    exact ft_exN hm (.nH (decide (rf m τ x0 y1)) (decide (cf m τ x0 y1)) (decide (md x0 y1))
      (decide (rf m τ x1 y1)) (decide (cf m τ x1 y1)) (decide (md x1 y1))) rfl
      ⟨⟨hm, hm⟩, hcan, hval _ _ hx0 hy1, hval _ _ hx1 hy1, hhor, by simpa using hflag⟩
  case uV =>
    have hpat := fun d hd => famV (hko d hd) (hrel d hd) (hR d hd)
    have hx : x1 = x0 := set_eq_of hx1 hx0 fun d hd => by rw [ex1 d hd, ex0 d hd, (hpat d hd).2]
    subst hx
    have hcar : Carry y0 y1 ρ2 := carry_of_hpat hL hcan.1 hy0 hy1 fun d hd =>
      ⟨_, _, ey0 d hd, ey1 d hd, by have := (hpat d hd).1; rwa [hc0, hc2] at this⟩
    have hsucc := (succPos_iff hL hy0 hy1).mpr ⟨ρ2, hcar⟩
    have hver := ht.2.2.2.2.2.1 (.inl x1) (.inl y0) (.inl y1) hx1 hsucc
    rw [(tau_eq hL hm ht hx1 hy0).1, (tau_eq hL hm ht hx1 hy1).1] at hver
    have hflag : cf m τ x1 y1 → cf m τ x1 y0 ∨ rf m τ x1 y1 := by
      rintro ⟨y', hy', hle, hrf⟩
      rcases le_succ_cases hL hsucc hy' hle with h | rfl
      · exact Or.inl ⟨y', hy', h, hrf⟩
      · exact Or.inr hrf
    exact ft_exN hm (.nV (decide (rf m τ x1 y0)) (decide (cf m τ x1 y0)) (decide (md x1 y0))
      (decide (rf m τ x1 y1)) (decide (cf m τ x1 y1)) (decide (md x1 y1))) rfl
      ⟨⟨hm, hm⟩, hcan, hval _ _ hx1 hy0, hval _ _ hx1 hy1, hver, by simpa using hflag⟩
  case uStart =>
    obtain ⟨rfl, rfl⟩ := same fun d hd => (famStart (hko d hd) (hrel d hd)).2.2
    have e1 : x1 = E0 := set_eq_of hx1 hE0 fun d hd => by
      rw [ex1 d hd, ← (famStart (hko d hd) (hrel d hd)).2.2, (famStart (hko d hd) (hrel d hd)).1]
      simp
    have e2 : y1 = E0 := set_eq_of hy1 hE0 fun d hd => by
      rw [ey1 d hd, ← (famStart (hko d hd) (hrel d hd)).2.2, (famStart (hko d hd) (hrel d hd)).2.1]
      simp
    subst e1 e2
    have hst := (ht.2.1 (.inl E0) (.inl E0) hE0 ((minPos_iff hL _).mpr rfl)).1
      ((minPos_iff hL _).mpr rfl)
    rw [(tau_eq hL hm ht hE0 hE0).1] at hst
    exact ft_exN hm (.nStart (decide (rf m τ E0 E0)) (decide (cf m τ E0 E0)) (decide (md E0 E0)))
      rfl ⟨⟨hm, hm⟩, hcan, hval _ _ hE0 hE0, hval _ _ hE0 hE0, rfl, rfl, hst⟩
  case uEL =>
    obtain ⟨rfl, rfl⟩ := same fun d hd => (famEL (hko d hd) (hrel d hd)).2
    have e1 : x1 = E0 := set_eq_of hx1 hE0 fun d hd => by
      rw [ex1 d hd, ← (famEL (hko d hd) (hrel d hd)).2, (famEL (hko d hd) (hrel d hd)).1]; simp
    subst e1
    have hel := ht.2.2.1 (.inl E0) (.inl y1) hy1 ((minPos_iff hL _).mpr rfl)
    rw [(tau_eq hL hm ht hE0 hy1).1] at hel
    have hflag : rf m τ E0 y1 → WTAcc (tl m τ E0 y1) := by
      rintro ⟨x', hx', hle, hacc⟩
      rw [le_E0 hL hle] at hacc; exact hacc
    exact ft_exN hm (.nEL (decide (rf m τ E0 y1)) (decide (cf m τ E0 y1)) (decide (md E0 y1)))
      rfl ⟨⟨hm, hm⟩, hcan, hval _ _ hE0 hy1, hval _ _ hE0 hy1, rfl, rfl, hel, by simpa using hflag⟩
  case uER =>
    obtain ⟨rfl, rfl⟩ := same fun d hd => (famER (hko d hd) (hrel d hd)).2
    have e1 : x1 = DD := set_eq_of hx1 hDD fun d hd => by
      rw [ex1 d hd, ← (famER (hko d hd) (hrel d hd)).2, (famER (hko d hd) (hrel d hd)).1]
      simpa using hd
    subst e1
    have her := ht.2.2.2.1 (.inl DD) (.inl y1) hy1 ((maxPos_iff hL _).mpr rfl)
    rw [(tau_eq hL hm ht hDD hy1).1] at her
    exact ft_exN hm (.nER (decide (rf m τ DD y1)) (decide (cf m τ DD y1)) (decide (md DD y1)))
      rfl ⟨⟨hm, hm⟩, hcan, hval _ _ hDD hy1, hval _ _ hDD hy1, rfl, rfl, her⟩
  case uBot =>
    obtain ⟨rfl, rfl⟩ := same fun d hd => (famBot (hko d hd) (hrel d hd)).2
    have e2 : y1 = E0 := set_eq_of hy1 hE0 fun d hd => by
      rw [ey1 d hd, ← (famBot (hko d hd) (hrel d hd)).2, (famBot (hko d hd) (hrel d hd)).1]; simp
    subst e2
    have hflag : cf m τ x1 E0 → rf m τ x1 E0 := by
      rintro ⟨y', hy', hle, hrf⟩
      rw [le_E0 hL hle] at hrf; exact hrf
    exact ft_exN hm (.nBot (decide (rf m τ x1 E0)) (decide (cf m τ x1 E0)) (decide (md x1 E0)))
      rfl ⟨⟨hm, hm⟩, hcan, hval _ _ hx1 hE0, hval _ _ hx1 hE0, rfl, rfl, by simpa using hflag⟩
  case uTop =>
    obtain ⟨rfl, rfl⟩ := same fun d hd => (famTop (hko d hd) (hrel d hd)).2.2
    have e1 : x1 = DD := set_eq_of hx1 hDD fun d hd => by
      rw [ex1 d hd, ← (famTop (hko d hd) (hrel d hd)).2.2, (famTop (hko d hd) (hrel d hd)).1]
      simpa using hd
    have e2 : y1 = DD := set_eq_of hy1 hDD fun d hd => by
      rw [ey1 d hd, ← (famTop (hko d hd) (hrel d hd)).2.2, (famTop (hko d hd) (hrel d hd)).2.1]
      simpa using hd
    subst e1 e2
    obtain ⟨p, q, hp, hq, hacc⟩ := ht.2.2.2.2.2.2
    obtain ⟨xs, rfl, hxs⟩ := (wtpPosn_iff p).mp hp
    obtain ⟨ys, rfl, hys⟩ := (wtpPosn_iff q).mp hq
    rw [(tau_eq hL hm ht hxs hys).1] at hacc
    have hc : cf m τ DD DD := ⟨ys, hys, le_DD hL hys, xs, hxs, le_DD hL hxs, hacc⟩
    exact ft_exN hm (.nTop (decide (rf m τ DD DD)) (decide (cf m τ DD DD)) (decide (md DD DD)))
      rfl ⟨⟨hm, hm⟩, hcan, hval _ _ hDD hDD, hval _ _ hDD hDD, rfl, rfl, by simpa using hc⟩
  case uSeg =>
    have hf := fun d hd => famSeg (hko d hd) (hrel d hd) (hR d hd)
    obtain ⟨rfl, rfl⟩ := same fun d hd => (hf d hd).2.1
    have e2 : y1 = E0 := set_eq_of hy1 hE0 fun d hd => by
      rw [ey1 d hd, ← (hf d hd).2.1, (hf d hd).1]; simp
    subst e2
    have hgood : Good ρ2 := hcan.1
    have hs : ∀ z, x1 z ↔ InSeg z ρ2 := fun z => by
      by_cases hz : WTDig z
      · rw [ex1 z hz, ← (hf z hz).2.1]
        have := (hf z hz).2.2
        rwa [hc0, hc2] at this
      · exact iff_of_false (fun h => hz (hx1 z h)) (fun h => hz (hgood.2 z h))
    obtain ⟨hmd, hu⟩ := uu_eq hL hm ht hx1 hgood hs
    have hfirst := first_of_seg hL hm ht hx1 hgood hs
    have hcv := hval _ _ hx1 hE0
    unfold val
    rw [decide_eq_true hmd] at hcv ⊢
    exact ft_exN hm (.nSeg (decide (rf m τ x1 E0)) (decide (cf m τ x1 E0))) rfl
      ⟨⟨hm, hm⟩, hcan, hcv, hcv, rfl, rfl, hu, by rw [hu]; exact hfirst⟩
  case uNS =>
    have hf := fun d hd => famNS (hko d hd) (hrel d hd) (hR d hd)
    obtain ⟨rfl, rfl⟩ := same fun d hd => (hf d hd).2.1
    have e2 : y1 = E0 := set_eq_of hy1 hE0 fun d hd => by
      rw [ey1 d hd, ← (hf d hd).2.1, (hf d hd).1]; simp
    subst e2
    have hj : x1 ρ3 ↔ ¬ InSeg ρ3 ρ2 := by
      rw [ex1 ρ3 hcan.2, ← (hf ρ3 hcan.2).2.1]
      have := (hf ρ3 hcan.2).2.2
      rw [hc0, hc2, hc3] at this
      exact this rfl
    have hrule : ¬ (decide (md x1 E0) = true ∧ uu m x1 E0 = ρ2) := by
      rintro ⟨hmd, hu⟩
      have hmd' : md x1 E0 := by simpa using hmd
      have := ((uu_spec hL hm ht hmd').2 ρ3)
      rw [hu] at this
      exact absurd (this.symm.trans hj) (by tauto)
    exact ft_exN hm (.nNS (decide (rf m τ x1 E0)) (decide (cf m τ x1 E0)) (decide (md x1 E0)))
      rfl ⟨⟨hm, hm⟩, hcan, hval _ _ hx1 hE0, hval _ _ hx1 hE0, rfl, rfl, hrule⟩
  case uBR =>
    have hf := fun d hd => famBR (hko d hd) (hrel d hd) (hR d hd)
    obtain ⟨rfl, rfl⟩ := same fun d hd => (hf d hd).2.1
    have e2 : y1 = E0 := set_eq_of hy1 hE0 fun d hd => by
      rw [ey1 d hd, ← (hf d hd).2.1, (hf d hd).1]; simp
    subst e2
    have hj : x1 ρ2 := by
      rw [ex1 ρ2 hcan.1, ← (hf ρ2 hcan.1).2.1]
      have := (hf ρ2 hcan.1).2.2
      rw [hc0, hc2] at this
      exact this rfl
    have hrule : decide (md x1 E0) = true ∨ WTBase (tl m τ x1 E0) := by
      by_cases hmd : md x1 E0
      · exact Or.inl (decide_eq_true hmd)
      · exact Or.inr (base_of_not_md hL hm ht hx1 hj hmd)
    exact ft_exN hm (.nBR (decide (rf m τ x1 E0)) (decide (cf m τ x1 E0)) (decide (md x1 E0)))
      rfl ⟨⟨hm, hm⟩, hcan, hval _ _ hx1 hE0, hval _ _ hx1 hE0, rfl, rfl, hrule⟩

end Main

end Proof
