import Proof.SemRows

/-!
# Semantics of the built instance: the machine side

The good `W`-atoms (`goodSet`), the candidate least model `M0 = Dfacts ∪ goodSet`,
assignments built from a valuation of the variables (`mkσ`), and facts on the moves.
-/

namespace Proof

open DescriptiveComplexity Problem

set_option linter.unusedSectionVars false

section Mach

variable {A : Type} [LinearOrder A] [Fintype A]
variable (M : ATMData A) (m0 : A) (gOK : Prop) (N : BT → (Fin 4 → A) → ℕ)

/-- The `W`-atom of a tuple. -/
noncomputable def gAtom (x : Mode × A × A × (A → A)) : GAtom :=
  wAtom m0 N (cM m0 N x.1) (cE m0 N x.2.1) (cE m0 N x.2.2.1) (fun p => cE m0 N (x.2.2.2 p))

/-- The good tuples. -/
def goodT : Mode → A → A → (A → A) → Prop
  | .top, q, h, t => q = m0 ∧ h = m0 ∧ t = fun _ => m0
  | .cfg, q, h, t => M.AltWin true ⟨q, h, t⟩
  | .ini, _, _, _ => M.AltAcceptsSpace true
  | .g1, _, _, _ => True
  | .g2, _, _, _ => True

/-- The good atoms. -/
noncomputable def goodSet : Finset GAtom := by
  classical
  exact (Finset.univ.filter fun x : Mode × A × A × (A → A) =>
    goodT M m0 x.1 x.2.1 x.2.2.1 x.2.2.2).image (gAtom m0 N)

/-- The candidate least model. -/
noncomputable def M0 : Database := Dfacts M m0 gOK N ∪ goodSet M m0 N

theorem gAtom_mem_goodSet {x : Mode × A × A × (A → A)} (h : goodT M m0 x.1 x.2.1 x.2.2.1 x.2.2.2) :
    gAtom m0 N x ∈ goodSet M m0 N := by
  classical
  unfold goodSet
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

theorem pred_of_mem_goodSet {g : GAtom} (h : g ∈ goodSet M m0 N) : g.pred = pN m0 N .W := by
  classical
  unfold goodSet at h
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp h
  rfl

/-- Building an assignment from a valuation of the variables. -/
noncomputable def mkσ (V : VN → (Fin 4 → A) → ℕ) : ℕ → ℕ := fun k => by
  classical
  exact if h : ∃ p : VN × (Fin 4 → A), N (.var p.1) p.2 = k then V h.choose.1 h.choose.2 else 0

section Inj

variable (hN : ∀ b c b' c', N b c = N b' c' → b = b' ∧ c = c')
include hN

theorem mkσ_var (V : VN → (Fin 4 → A) → ℕ) (v : VN) (c : Fin 4 → A) :
    mkσ N V (N (.var v) c) = V v c := by
  classical
  have hex : ∃ p : VN × (Fin 4 → A), N (.var p.1) p.2 = N (.var v) c := ⟨(v, c), rfl⟩
  unfold mkσ
  simp only [dif_pos hex]
  obtain ⟨h1, h2⟩ := hN _ _ _ _ hex.choose_spec
  have h1' : hex.choose.1 = v := BT.var.inj h1
  rw [h1', h2]

@[simp] theorem vz_mk (V : VN → (Fin 4 → A) → ℕ) (v : VN) :
    vz m0 N (mkσ N V) v = V v (zc m0) := mkσ_var N hN V v _
@[simp] theorem v1_mk (V : VN → (Fin 4 → A) → ℕ) (v : VN) (p : A) :
    v1 m0 N (mkσ N V) v p = V v (c1 m0 p) := mkσ_var N hN V v _
@[simp] theorem v3_mk (V : VN → (Fin 4 → A) → ℕ) (v : VN) (x y z : A) :
    v3 m0 N (mkσ N V) v x y z = V v (c3 m0 x y z) := mkσ_var N hN V v _
@[simp] theorem v4_mk (V : VN → (Fin 4 → A) → ℕ) (v : VN) (x y z w : A) :
    v4 N (mkσ N V) v x y z w = V v (c4 x y z w) := mkσ_var N hN V v _

theorem gAtom_inj {x y : Mode × A × A × (A → A)} : gAtom m0 N x = gAtom m0 N y ↔ x = y := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4⟩ := (wAtom_inj m0 N).mp h
    obtain ⟨m, q, hh, t⟩ := x
    obtain ⟨m', q', hh', t'⟩ := y
    simp only [cM_inj m0 N hN, cE_inj m0 N hN] at h1 h2 h3
    subst h1 h2 h3
    have : t = t' := funext fun p => (cE_inj m0 N hN).mp (congrFun h4 p)
    subst this
    rfl
  · rintro rfl; rfl

theorem mem_goodSet {x : Mode × A × A × (A → A)} :
    gAtom m0 N x ∈ goodSet M m0 N ↔ goodT M m0 x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  classical
  constructor
  · intro h
    unfold goodSet at h
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
    rw [gAtom_inj m0 N hN] at he
    subst he
    exact (Finset.mem_filter.mp hy).2
  · exact gAtom_mem_goodSet M m0 N

omit hN in
theorem topG_eq : topG m0 N = gAtom m0 N (.top, m0, m0, fun _ => m0) := rfl

/-- A `W`-atom of the candidate least model is good. -/
theorem good_of_mem_M0 {x : Mode × A × A × (A → A)} (h : gAtom m0 N x ∈ M0 M m0 gOK N) :
    goodT M m0 x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rcases Finset.mem_union.mp h with h | h
  · have := mem_Dfacts_W M m0 gOK N hN h rfl
    rw [topG_eq, gAtom_inj m0 N hN] at this
    subst this
    exact ⟨rfl, rfl, rfl⟩
  · exact (mem_goodSet M m0 N hN).mp h

/-- An atom of another predicate in the candidate least model is a fact. -/
theorem fact_of_mem_M0 {g : GAtom} (h : g ∈ M0 M m0 gOK N) (hp : g.pred ≠ pN m0 N .W) :
    g ∈ Dfacts M m0 gOK N := by
  rcases Finset.mem_union.mp h with h | h
  · exact h
  · exact absurd (pred_of_mem_goodSet M m0 N h) hp

end Inj

/-! ### Moves -/

theorem succPos_unique (hlin : IsLinOrd M.Le) {h w w' : A}
    (h1 : SuccPos M.Le M.Posn h w) (h2 : SuccPos M.Le M.Posn h w') : w = w' := by
  obtain ⟨hp, hw, hle, hne, hb⟩ := h1
  obtain ⟨-, hw', hle', hne', hb'⟩ := h2
  rcases hlin.2.2.2 w w' with hww | hww
  · rcases hb' w hw hle hww with e | e
    · exact absurd e.symm hne
    · exact e
  · rcases hb w' hw' hle' hww with e | e
    · exact absurd e.symm hne'
    · exact e.symm

theorem succPos_unique' (hlin : IsLinOrd M.Le) {h w w' : A}
    (h1 : SuccPos M.Le M.Posn w h) (h2 : SuccPos M.Le M.Posn w' h) : w = w' := by
  obtain ⟨hw, hp, hle, hne, hb⟩ := h1
  obtain ⟨hw', -, hle', hne', hb'⟩ := h2
  rcases hlin.2.2.2 w w' with hww | hww
  · rcases hb w' hw' hww hle' with e | e
    · exact e.symm
    · exact absurd e hne'
  · rcases hb' w hw hww hle with e | e
    · exact e
    · exact absurd e hne

theorem move_unique (hlin : IsLinOrd M.Le) {τ h w w' : A}
    (h1 : Move M τ h w) (h2 : Move M τ h w') : w = w' := by
  rcases h1 with ⟨hr, h1⟩ | ⟨hr, h1⟩ <;> rcases h2 with ⟨hr', h2⟩ | ⟨hr', h2⟩
  · exact succPos_unique M hlin h1 h2
  · exact absurd hr hr'
  · exact absurd hr' hr
  · exact succPos_unique' M hlin h1 h2

theorem exists_mb (τ h : A) : ∃ b : Bool, ∃ w : A,
    if b then Move M τ h w else ¬∃ w', Move M τ h w' := by
  by_cases hm : ∃ w, Move M τ h w
  · obtain ⟨w, hw⟩ := hm
    exact ⟨true, w, hw⟩
  · exact ⟨false, h, hm⟩

/-- The bit of the move choice. -/
noncomputable def mbB (τ h : A) : Bool := (exists_mb M τ h).choose
/-- The target of the move choice. -/
noncomputable def mbW (τ h : A) : A := (exists_mb M τ h).choose_spec.choose

theorem mb_spec (τ h : A) :
    if mbB M τ h then Move M τ h (mbW M τ h) else ¬∃ w', Move M τ h w' :=
  (exists_mb M τ h).choose_spec.choose_spec

theorem mbB_true (τ h w : A) (hm : Move M τ h w) : mbB M τ h = true := by
  have := mb_spec M τ h
  cases hb : mbB M τ h
  · rw [hb] at this; exact absurd ⟨w, hm⟩ this
  · rfl

theorem mbW_eq (hlin : IsLinOrd M.Le) (τ h w : A) (hm : Move M τ h w) : mbW M τ h = w := by
  have := mb_spec M τ h
  rw [mbB_true M τ h w hm] at this
  exact move_unique M hlin this hm

end Mach

end Proof
