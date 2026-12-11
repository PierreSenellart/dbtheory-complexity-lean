import Proof.Lang2
import Proof.Addr2
import Proof.KIdx

/-! # Facts about the corridor and block contents -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

variable {B : Type} [Language.wtile.Structure B]

/-! ### Well-formedness -/

theorem wf_imp_lin (h : (wideTileData B).WellFormed) : IsLinOrd (WTLe (A := B)) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := h
  refine ⟨fun a => h1 (Sum.inr a), fun a b c hab hbc => h2 (Sum.inr a) (Sum.inr b) (Sum.inr c) hab hbc,
    fun a b hab hba => Sum.inr.inj (h3 (Sum.inr a) (Sum.inr b) hab hba), fun a b => h4 (Sum.inr a) (Sum.inr b)⟩

theorem lin_imp_wf [Finite B] (hlin : IsLinOrd (WTLe (A := B))) : (wideTileData B).WellFormed := by
  have hs := isLinOrd_wmSetLe hlin
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨Sum.inl fun _ => False, fun _ h => h.elim⟩⟩
  · rintro (s | x)
    · exact hs.1 s
    · exact hlin.1 x
  · rintro (s | x) (t | y) (u | z) h1 h2 <;>
      first
        | exact trivial
        | exact False.elim h1
        | exact False.elim h2
        | exact hs.2.1 _ _ _ h1 h2
        | exact hlin.2.1 _ _ _ h1 h2
  · rintro (s | x) (t | y) h1 h2 <;>
      first
        | exact False.elim h1
        | exact False.elim h2
        | exact congrArg Sum.inl (hs.2.2.1 _ _ h1 h2)
        | exact congrArg Sum.inr (hlin.2.2.1 _ _ h1 h2)
  · rintro (s | x) (t | y)
    · exact hs.2.2.2 s t
    · exact Or.inl trivial
    · exact Or.inr trivial
    · exact hlin.2.2.2 x y

theorem wf_iff [Finite B] : (wideTileData B).WellFormed ↔ IsLinOrd (WTLe (A := B)) :=
  ⟨wf_imp_lin, lin_imp_wf⟩

/-! ### The bottom row -/

theorem exists_max_bit {es : List B} (hs : IsScan es) (hlin : IsLinOrd (WTLe (A := B)))
    (b : B → Prop) (hb : ∃ y, b y) :
    ∃ x, b x ∧ ∀ y, b y → WTLe y x := by
  have key : ∀ l : List B, l.Pairwise (fun a b => WTLe b a) → IsLinOrd (WTLe (A := B)) →
      (∃ y ∈ l, b y) → ∃ x ∈ l, b x ∧ ∀ y ∈ l, b y → WTLe y x := by
    intro l
    induction l with
    | nil => simp
    | cons d l ih =>
      intro hp hlin hex
      by_cases hd : b d
      · refine ⟨d, List.mem_cons_self, hd, fun y hy _ => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hlin.1 _
        · exact (List.pairwise_cons.mp hp).1 y hy
      · obtain ⟨y, hy, hby⟩ := hex
        have hy' : y ∈ l := by
          rcases List.mem_cons.mp hy with rfl | hy
          · exact absurd hby hd
          · exact hy
        obtain ⟨x, hx, hbx, hmax⟩ := ih (List.pairwise_cons.mp hp).2 hlin ⟨y, hy', hby⟩
        refine ⟨x, List.mem_cons_of_mem _ hx, hbx, fun z hz hbz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd hbz hd
        · exact hmax z hz hbz
  obtain ⟨y, hy⟩ := hb
  obtain ⟨x, -, hbx, hmax⟩ := key es hs.sorted hlin ⟨y, hs.mem y, hy⟩
  exact ⟨x, hbx, fun z hz => hmax z (hs.mem z) hz⟩

/-- The violation of branch B of the bottom-row gadget. -/
def Viol (c : B → Bool × Bool) : Prop :=
  (∃ z, (c z).1 = true ∧ ¬ WTHasFirst z) ∨
    ∃ z y, WTLe y z ∧ y ≠ z ∧ (c z).1 = true ∧ (c y).1 = false ∧ WTHasFirst y

theorem fileSeg_has_iff_not_viol {es : List B} (hs : IsScan es) (hlin : IsLinOrd (WTLe (A := B)))
    (c : B → Bool × Bool) (hne : ∃ y, (c y).1 = true) :
    (∃ x, WMFileSeg WTLe WTHasFirst (fun y => (c y).1 = true) x ∧ WTHasFirst x) ↔ ¬ Viol c := by
  constructor
  · rintro ⟨x, hseg, hHx⟩ (⟨z, hbz, hHz⟩ | ⟨z, y, h1, h2, hbz, hby, hHy⟩)
    · exact hHz ((hseg z).mp hbz).2
    · have hz := ((hseg z).mp hbz).1
      have : (c y).1 = true := (hseg y).mpr ⟨hlin.2.1 _ _ _ h1 hz, hHy⟩
      simp [hby] at this
  · intro hv
    obtain ⟨x, hbx, hmax⟩ := exists_max_bit hs hlin (fun y => (c y).1 = true) hne
    have hHx : WTHasFirst x := by
      by_contra h
      exact hv (Or.inl ⟨x, hbx, h⟩)
    refine ⟨x, fun y => ⟨fun hy => ⟨hmax y hy, ?_⟩, fun ⟨hle, hH⟩ => ?_⟩, hHx⟩
    · by_contra h
      exact hv (Or.inl ⟨y, hy, h⟩)
    · by_cases hyx : y = x
      · rw [hyx]; exact hbx
      · by_contra h
        exact hv (Or.inr ⟨x, y, hle, hyx, hbx, by simpa using h, hH⟩)

theorem fileSeg_unique (hlin : IsLinOrd (WTLe (A := B))) {s : B → Prop} {x x' : B}
    (h : WMFileSeg WTLe WTHasFirst s x) (hx : WTHasFirst x)
    (h' : WMFileSeg WTLe WTHasFirst s x') (hx' : WTHasFirst x') : x = x' := by
  have h1 := ((h' x).mp ((h x).mpr ⟨hlin.1 x, hx⟩)).1
  have h2 := ((h x').mp ((h' x').mpr ⟨hlin.1 x', hx'⟩)).1
  exact hlin.2.2.1 _ _ h1 h2

/-- **The bottom row**: a cell (address not empty, one mark) is described exactly when the
bottom-row gadget finds no error in it. -/
theorem firstTile_iff {es : List B} (hs : IsScan es) (hlin : IsLinOrd (WTLe (A := B)))
    (c : B → Bool × Bool) (hne : ∃ y, (c y).1 = true) (t : B) (ht : OneMark c t) :
    (wideTileData B).FirstTile (Sum.inl fun y => (c y).1 = true) (Sum.inr t) ↔
      ¬ (FBadA c ∨ FBadB c) := by
  have hfirst : ∀ u, (wideTileData B).First (Sum.inl fun y => (c y).1 = true) u ↔
      ∃ x t', u = Sum.inr t' ∧ WMFileSeg WTLe WTHasFirst (fun y => (c y).1 = true) x ∧
        WTFirst x t' := by
    rintro (u | u)
    · simp [wideTileData, wtpFirst]
    · simp [wideTileData, wtpFirst]
  have hmark : ∀ t', OneMark c t' ↔ t' = t := fun t' =>
    ⟨fun h => ht.2 t' h.1, by rintro rfl; exact ht⟩
  have hbase : (wideTileData B).Base (Sum.inr t) ↔ WTBase t := by simp [wideTileData, wpMark]
  unfold TileData.FirstTile
  rw [hfirst, hbase]
  simp only [hfirst, Sum.inr.injEq, exists_eq_left', not_exists, not_and]
  have hA : FBadA c ↔ ∃ x, WMFileSeg WTLe WTHasFirst (fun y => (c y).1 = true) x ∧ WTHasFirst x ∧
      ¬ WTFirst x t := by
    unfold FBadA
    simp only [hmark, exists_eq_left]
    rfl
  have hB : FBadB c ↔ Viol c ∧ ¬ WTBase t := by
    unfold FBadB
    simp only [hmark, exists_eq_left]
    rfl
  rw [hA, hB]
  by_cases hP : ∃ x, WMFileSeg WTLe WTHasFirst (fun y => (c y).1 = true) x ∧ WTHasFirst x
  · obtain ⟨x0, hseg0, hH0⟩ := hP
    have hnv : ¬ Viol c := (fileSeg_has_iff_not_viol hs hlin c hne).mp ⟨x0, hseg0, hH0⟩
    have huniq : ∀ x, WMFileSeg WTLe WTHasFirst (fun y => (c y).1 = true) x → WTHasFirst x →
        x = x0 := fun x h hx => fileSeg_unique hlin h hx hseg0 hH0
    constructor
    · rintro (⟨x, hseg, hf⟩ | ⟨hno, -⟩) (⟨x', hseg', hH', hnf⟩ | ⟨hv, -⟩)
      · have e1 := huniq x hseg ⟨t, hf⟩
        have e2 := huniq x' hseg' hH'
        subst e1 e2
        exact hnf hf
      · exact hnv hv
      · obtain ⟨u, hu⟩ := hH0
        exact hno (Sum.inr u) x0 u rfl hseg0 hu
      · exact hnv hv
    · intro h
      left
      refine ⟨x0, hseg0, ?_⟩
      by_contra hf
      exact h (Or.inl ⟨x0, hseg0, hH0, hf⟩)
  · have hv : Viol c := by
      by_contra hv
      exact hP ((fileSeg_has_iff_not_viol hs hlin c hne).mpr hv)
    constructor
    · rintro (⟨x, hseg, hf⟩ | ⟨-, hb⟩) (⟨x', hseg', hH', -⟩ | ⟨-, hnb⟩)
      · exact hP ⟨x, hseg, ⟨t, hf⟩⟩
      · exact hP ⟨x, hseg, ⟨t, hf⟩⟩
      · exact hP ⟨x', hseg', hH'⟩
      · exact hnb hb
    · intro h
      right
      refine ⟨fun _ x u _ hseg hf => hP ⟨x, hseg, ⟨u, hf⟩⟩, ?_⟩
      by_contra hb
      exact h (Or.inr ⟨hv, hb⟩)

/-! ### Addresses of block contents -/

/-- The value of the address of a block. -/
noncomputable def vC (es : List B) (c : B → Bool × Bool) : ℕ := vS es fun y => (c y).1 = true

section Vals

variable {es : List B} (hs : IsScan es) (hlin : IsLinOrd (WTLe (A := B)))
include hs hlin

theorem vC_eq (c : B → Bool × Bool) : vC es c = valL (fun y => (c y).1) (digs es) := by
  classical
  unfold vC vS
  exact valL_congr _ fun d _ => by simp

theorem allOnes_iff (c : B → Bool × Bool) :
    AllOnes c ↔ vC es c = 2 ^ (digs es).length - 1 := by
  rw [vC_eq hs hlin, valL_max_iff]
  unfold AllOnes
  exact ⟨fun h d hd => h d (((digs_scan hs hlin).mem d).mp hd),
    fun h d hd => h d (((digs_scan hs hlin).mem d).mpr hd)⟩

theorem zero_iff (c : B → Bool × Bool) (hb : ∀ y, (c y).1 = true → WTDig y) :
    (∀ y, (c y).1 = false) ↔ vC es c = 0 := by
  rw [vC_eq hs hlin, valL_zero_iff]
  constructor
  · exact fun h d _ => h d
  · intro h y
    cases hy : (c y).1
    · rfl
    · have := h y (((digs_scan hs hlin).mem y).mpr (hb y hy))
      rw [hy] at this; exact this

theorem vC_lt (c : B → Bool × Bool) : vC es c < 2 ^ (digs es).length := vS_lt hs hlin _

theorem vC_inj {c c' : B → Bool × Bool} (hb : ∀ y, (c y).1 = true → WTDig y)
    (hb' : ∀ y, (c' y).1 = true → WTDig y) (h : vC es c = vC es c') : ∀ y, (c y).1 = (c' y).1 := by
  intro y
  have := (vS_eq_iff hs hlin hb hb').mp h y
  cases h1 : (c y).1 <;> cases h2 : (c' y).1 <;> simp_all

open Classical in
theorem incErr_iff (c1 c2 : B → Bool × Bool) :
    ¬ IncErr c1 c2 ↔
      vC es c2 + 2 ^ (digs es).length * (if AllOnes c1 then 1 else 0) = vC es c1 + 1 := by
  classical
  have hds := digs_scan hs hlin
  have hall : (digs es).all (fun y => (c1 y).1) = true ↔ AllOnes c1 := by
    rw [List.all_eq_true]
    exact ⟨fun h d hd => h d ((hds.mem d).mpr hd), fun h d hd => h d ((hds.mem d).mp hd)⟩
  rw [vC_eq hs hlin, vC_eq hs hlin]
  have := incL_iff (fun y => (c1 y).1) (fun y => (c2 y).1) (digs es) true
  simp only [Bool.true_and] at this
  have e : ((digs es).all fun y => (c1 y).1).toNat = if AllOnes c1 then 1 else 0 := by
    split_ifs with h
    · rw [hall.mpr h]; rfl
    · cases h' : (digs es).all fun y => (c1 y).1
      · rfl
      · exact absurd (hall.mp h') h
  rw [e, show true.toNat = 1 from rfl] at this
  rw [← this, incL_iff_forall]
  unfold IncErr
  constructor
  · intro h p r q hpq
    have hr : WTDig r := (hds.mem r).mp (by rw [hpq]; simp)
    by_contra hne
    apply h
    refine ⟨r, hr, p.all fun y => (c1 y).1, ?_, by simpa using hne⟩
    rw [List.all_eq_true]
    constructor
    · intro hp z hz hrz hne'
      exact hp z ((hds.prefix_iff hlin hpq z).mpr ⟨hz, hrz, hne'⟩)
    · intro hz z hzp
      obtain ⟨h1, h2, h3⟩ := (hds.prefix_iff hlin hpq z).mp hzp
      exact hz z h1 h2 h3
  · rintro h ⟨r, hr, cb, hcb, hne⟩
    obtain ⟨p, q, hpq⟩ := List.append_of_mem ((hds.mem r).mpr hr)
    apply hne
    rw [h p r q hpq]
    congr 1
    simp only [Bool.true_and]
    rw [Bool.eq_iff_iff, hcb, List.all_eq_true]
    constructor
    · intro hz z hz' hrz hne'
      exact hz z ((hds.prefix_iff hlin hpq z).mpr ⟨hz', hrz, hne'⟩)
    · intro hp z hzp
      obtain ⟨h1, h2, h3⟩ := (hds.prefix_iff hlin hpq z).mp hzp
      exact hp z h1 h2 h3

end Vals

end Proof
