import Proof.Core
import Proof.Char

/-!
# Correctness of the reduction
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

namespace KMSR

open FirstOrder Language Structure DescriptiveComplexity Spec

theorem fun2_eq_iff {A : Type} (w : Fin 2 → A) (a b : A) : w = ![a, b] ↔ w 0 = a ∧ w 1 = b := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [h0, h1]

variable {m : ℕ} {A : Type} [Language.graph.Structure A] [LinearOrder A]

section Setup

variable (o : A)

/-- The constant tuple. -/
def cst : Fin 2 → A := ![o, o]

variable (m) in
/-- Positive point. -/
def posP (h : Fin m) : (interp m).Map A := (KT.pos h, cst o)
variable (m) in
/-- Mirror point. -/
def mirP (h : Fin m) : (interp m).Map A := (KT.mir h, cst o)
variable (m) in
/-- Switch coordinate. -/
def swC : (interp m).Map A := (KT.sw, cst o)
variable (m) in
/-- Positive-distinguishing coordinate. -/
def fC (h : Fin m) : (interp m).Map A := (KT.fco h, cst o)

variable {o}

end Setup

variable (m) in
/-- Negative clone. -/
def negP (g : NK) (i : Fin m) (w : Fin 2 → A) : (interp m).Map A := (KT.neg g i, w)
variable (m) in
/-- Private coordinate. -/
def eC (g : NK) (i : Fin m) (w : Fin 2 → A) : (interp m).Map A := (KT.eco g i, w)
variable (m) in
/-- Rail coordinate. -/
def railC (v : A) (col : Fin 3) (b : Bool) : (interp m).Map A := (KT.rail col b, ![v, v])

omit [Language.graph.Structure A] in
theorem isC_iff {o : A} (ho : IsMin' o) (w : Fin 2 → A) : IsC w ↔ w 0 = o ∧ w 1 = o := by
  unfold IsC IsMin'
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨le_antisymm (h0 o) (ho _), le_antisymm (h1 o) (ho _)⟩
  · rintro ⟨h0, h1⟩
    rw [h0, h1]
    exact ⟨ho, ho⟩

/-! ### Well-formedness -/

omit [Language.graph.Structure A] [LinearOrder A] in
theorem map_eq_iff (t t' : KT m) (w w' : Fin 2 → A) :
    @Eq ((interp m).Map A) (t, w) (t', w') ↔ t = t' ∧ w = w' :=
  Prod.mk.injEq _ _ _ _ ▸ Iff.rfl

theorem noLoop_of_dim {c : (interp m).Map A} (h : MSDim c) : NoLoop A := by
  rw [msDim_iff] at h
  obtain ⟨t, w⟩ := c
  cases t <;> simp only [DimS] at h
  all_goals exact h.1

theorem isPoint_iff (p : (interp m).Map A) : IsPoint p ↔ PosS p.1 p.2 ∨ NegS p.1 p.2 := by
  unfold IsPoint
  rw [msPos_iff, msNeg_iff]

section WF

variable {o : A} (ho : IsMin' o)
include ho

theorem wf_of_noLoop (hL : NoLoop A) : WFCond ((interp m).Map A) := by
  refine ⟨⟨railC m o 0 true, ?_⟩, ?_, ?_, ?_⟩
  · rw [msDim_iff]
    exact ⟨hL, rfl⟩
  · intro c h
    rw [msInX_iff] at h
    rw [msDim_iff]
    obtain ⟨t, w⟩ := c
    cases t <;> simp only [InXS] at h
    · exact h
  · intro p c _
    rw [msLen_iff, msDim_iff]
  · intro p p' hp hp' hb
    rw [isPoint_iff] at hp hp'
    obtain ⟨t, w⟩ := p
    obtain ⟨t', w'⟩ := p'
    -- negative clones are pinned by their private coordinate
    have key : ∀ (g : NK) (i : Fin m) (w : Fin 2 → A) (t' : KT m) (w' : Fin 2 → A),
        NegEx g w → (∀ c : (interp m).Map A, MSDim c →
          (MSBit (A := (interp m).Map A) (KT.neg g i, w) c ↔
            MSBit (A := (interp m).Map A) (t', w') c)) → t' = KT.neg g i ∧ w' = w := by
      intro g i w t' w' hg hb
      have hd : MSDim (eC m g i w) := by
        rw [msDim_iff]
        exact ⟨hL, hg⟩
      have := (hb _ hd).mp (by rw [eC, msBit_iff']; simp [BitS])
      rw [eC, msBit_iff'] at this
      cases t' <;> simp [BitS] at this
      obtain ⟨rfl, rfl, h0, h1⟩ := this
      refine ⟨rfl, ?_⟩
      ext j
      fin_cases j
      · exact h0.symm
      · exact h1.symm
    have pm : ∀ (t : KT m) (w : Fin 2 → A), (∀ g i, t ≠ KT.neg g i) →
        (PosS t w ∨ NegS t w) → w 0 = o ∧ w 1 = o ∧ ((∃ h, t = .pos h) ∨ (∃ h, t = .mir h)) := by
      intro t w hn hp
      cases t <;> simp_all [PosS, NegS, isC_iff ho]
    by_cases hn : ∃ g i, t = KT.neg g i
    · obtain ⟨g, i, rfl⟩ := hn
      have hg : NegEx g w := by simpa [PosS, NegS] using hp
      obtain ⟨rfl, rfl⟩ := key g i w t' w' hg hb
      rfl
    by_cases hn' : ∃ g i, t' = KT.neg g i
    · obtain ⟨g, i, rfl⟩ := hn'
      have hg : NegEx g w' := by simpa [PosS, NegS] using hp'
      obtain ⟨rfl, rfl⟩ := key g i w' t w hg fun c hc => (hb c hc).symm
      rfl
    push Not at hn hn'
    obtain ⟨h0, h1, ht⟩ := pm t w hn hp
    obtain ⟨h0', h1', ht'⟩ := pm t' w' hn' hp'
    have hw : w = w' := by
      ext j
      fin_cases j
      · exact h0.trans h0'.symm
      · exact h1.trans h1'.symm
    subst hw
    have hcst : w = cst o := (fun2_eq_iff _ _ _).mpr ⟨h0, h1⟩
    subst hcst
    have hsw := hb (swC m o) (by rw [msDim_iff]; exact ⟨hL, (isC_iff ho _).mpr ⟨rfl, rfl⟩⟩)
    have hrail := hb (railC m o 0 true) (by rw [msDim_iff]; exact ⟨hL, rfl⟩)
    have hf : ∀ h₀ : Fin m, 2 ≤ h₀.val →
        (MSBit (A := (interp m).Map A) (t, cst o) (fC m o h₀) ↔
          MSBit (A := (interp m).Map A) (t', cst o) (fC m o h₀)) := fun h₀ h2 =>
      hb _ (by rw [msDim_iff]; exact ⟨hL, h2, (isC_iff ho _).mpr ⟨rfl, rfl⟩⟩)
    have fin_eq : ∀ h h' : Fin m, (∀ h₀ : Fin m, 2 ≤ h₀.val → (h₀ = h ↔ h₀ = h')) →
        (h.val = 1 ↔ h'.val = 1) → h = h' := by
      intro h h' hf hr
      by_contra hne
      by_cases h2 : 2 ≤ h.val
      · exact hne ((hf h h2).mp rfl)
      by_cases h2' : 2 ≤ h'.val
      · exact hne ((hf h' h2').mpr rfl).symm
      apply hne
      apply Fin.ext
      omega
    rcases ht with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rcases ht' with ⟨h', rfl⟩ | ⟨h', rfl⟩ <;>
      simp only [swC, railC, fC, msBit_iff', BitS] at hsw hrail hf <;>
      first
        | (obtain rfl := fin_eq h h' hf hrail; rfl)
        | (exfalso; simpa using hsw)

end WF

/-! ### Distances -/

instance instFintypeMap [Fintype A] : Fintype ((interp m).Map A) :=
  inferInstanceAs (Fintype (KT m × (Fin 2 → A)))

instance instFiniteMap [Finite A] : Finite ((interp m).Map A) :=
  inferInstanceAs (Finite (KT m × (Fin 2 → A)))

open Classical in
theorem ind_of_dim {z : (interp m).Map A → Prop} {p c : (interp m).Map A} (hd : MSDim c) :
    ind z p c = if (z c ↔ MSBit p c) then 0 else 1 := by
  classical
  unfold ind
  by_cases h : (z c ↔ MSBit p c) <;> simp [hd, h]

open Classical in
theorem ind_sub_of_dim {z : (interp m).Map A → Prop} {p q c : (interp m).Map A}
    (hd : MSDim c) : ind z p c - ind z q c =
      (if (z c ↔ MSBit p c) then 0 else 1) - (if (z c ↔ MSBit q c) then 0 else 1) := by
  rw [ind_of_dim hd, ind_of_dim hd]

section Pts

variable {o : A} (ho : IsMin' o)

/-- The positive points. -/
def fpP (h : Fin m) : {a : (interp m).Map A // IsPoint a} :=
  ⟨posP m o h, by rw [isPoint_iff]; left; exact (isC_iff ho _).mpr ⟨rfl, rfl⟩⟩

/-- The mirror points. -/
def mpP (h : Fin m) : {a : (interp m).Map A // IsPoint a} :=
  ⟨mirP m o h, by rw [isPoint_iff]; right; exact (isC_iff ho _).mpr ⟨rfl, rfl⟩⟩

theorem fpP_injective : Function.Injective (fpP (m := m) ho) := by
  intro h h' e
  have := congrArg Subtype.val e
  simp only [fpP, posP, map_eq_iff, KT.pos.injEq] at this
  exact this.1

theorem mpP_injective : Function.Injective (mpP (m := m) ho) := by
  intro h h' e
  have := congrArg Subtype.val e
  simp only [mpP, mirP, map_eq_iff, KT.mir.injEq] at this
  exact this.1

theorem hpos_iff (p : {a : (interp m).Map A // IsPoint a}) :
    MSPos p.1 ↔ ∃ h, fpP ho h = p := by
  obtain ⟨⟨t, w⟩, hp⟩ := p
  rw [msPos_iff']
  constructor
  · intro h
    cases t <;> simp only [PosS] at h
    rename_i h'
    refine ⟨h', Subtype.ext ?_⟩
    simp only [fpP, posP, map_eq_iff, true_and]
    rw [isC_iff ho] at h
    rw [cst, eq_comm, fun2_eq_iff]
    exact h
  · rintro ⟨h, e⟩
    have := congrArg Subtype.val e
    simp only [fpP, posP, map_eq_iff] at this
    obtain ⟨rfl, rfl⟩ := this
    exact (isC_iff ho _).mpr ⟨rfl, rfl⟩

omit ho in
/-- The clones of a bad pattern. -/
def gpP (g : NK) (w : Fin 2 → A) (hw : NegEx g w) (i : Fin m) :
    {a : (interp m).Map A // IsPoint a} :=
  ⟨negP m g i w, by rw [isPoint_iff]; right; exact hw⟩

omit ho in
theorem gpP_injective (g : NK) (w : Fin 2 → A) (hw : NegEx g w) :
    Function.Injective (gpP (m := m) g w hw) := by
  intro h h' e
  have := congrArg Subtype.val e
  simp only [gpP, negP, map_eq_iff, KT.neg.injEq] at this
  exact this.1.2

theorem not_pos_mpP (h : Fin m) : ¬ MSPos (mpP (m := m) ho h).1 := by
  simp [mpP, mirP, msPos_iff', PosS]

omit ho in
theorem not_pos_gpP (g : NK) (w : Fin 2 → A) (hw : NegEx g w) (i : Fin m) :
    ¬ MSPos (gpP (m := m) g w hw i).1 := by
  simp [gpP, negP, msPos_iff', PosS]


theorem negEx_vc_cst (o : A) : NegEx (A := A) .vc ![o, o] := by simp [NegEx]

/-- The witness set `T`. -/
def fT (hm : 2 ≤ m) : Fin m ⊕ Fin (m - 2) ⊕ Unit → {a : (interp m).Map A // IsPoint a}
  | .inl h => fpP ho h
  | .inr (.inl j) => mpP ho ⟨j.val + 2, by omega⟩
  | .inr (.inr _) => gpP .vc ![o, o] (negEx_vc_cst o) ⟨0, by omega⟩

theorem fT_injective (hm : 2 ≤ m) : Function.Injective (fT (A := A) ho hm) := by
  intro a b e
  have e' := congrArg Subtype.val e
  rcases a with h | j | u <;> rcases b with h' | j' | u' <;>
    simp [fT, fpP, mpP, gpP, posP, mirP, negP, map_eq_iff] at e'
  · rw [e']
  · rw [Fin.ext e']
  · rfl

end Pts

section Cls

variable {o : A} (ho : IsMin' o) (hL : NoLoop A)
include ho hL

theorem dim_swC : MSDim (swC m o) := by
  rw [swC, msDim_iff']
  exact ⟨hL, (isC_iff ho _).mpr ⟨rfl, rfl⟩⟩

omit ho in
theorem dim_railC (v : A) (col : Fin 3) (b : Bool) : MSDim (railC m v col b) := by
  rw [railC, msDim_iff']
  exact ⟨hL, rfl⟩

omit ho in
theorem dim_eC (g : NK) (i : Fin m) (w : Fin 2 → A) (hg : NegEx g w) : MSDim (eC m g i w) := by
  rw [eC, msDim_iff']
  exact ⟨hL, hg⟩

theorem dim_fC (h : Fin m) (h2 : 2 ≤ h.val) : MSDim (fC m o h) := by
  rw [fC, msDim_iff']
  exact ⟨hL, h2, (isC_iff ho _).mpr ⟨rfl, rfl⟩⟩

variable [Fintype A]

open Classical in
theorem dist_mir_pos (z : (interp m).Map A → Prop) (h : Fin m) :
    (Spec.dist z (mirP m o h) : ℤ) - Spec.dist z (posP m o h) = if z (swC m o) then 1 else -1 := by
  classical
  rw [dist_sub z _ _ {swC m o}]
  · rw [Finset.sum_singleton, ind_of_dim (dim_swC ho hL), ind_of_dim (dim_swC ho hL)]
    simp only [mirP, posP, swC, msBit_iff', BitS]
    by_cases hz : z (swC m o) <;> simp [swC] at hz ⊢ <;> simp [hz]
  · intro c hc hd
    simp only [Finset.mem_singleton] at hc
    obtain ⟨t, w⟩ := c
    rw [msDim_iff'] at hd
    simp only [swC, map_eq_iff] at hc
    cases t <;> simp_all [mirP, posP, msBit_iff', BitS, DimS, isC_iff ho, fun2_eq_iff, cst]

theorem not_cls_of_sw (hm : 1 ≤ m) (z : (interp m).Map A → Prop) (hz : ¬ z (swC m o)) :
    ¬ Classifies (2 * m - 1) z := by
  intro hc
  obtain ⟨i, hi⟩ := gcls_pigeon m hm _ _ z (fpP ho) (fpP_injective ho) (hpos_iff ho) hc
    (mpP ho) (mpP_injective ho) (not_pos_mpP ho)
  have h1 := hi i
  have h2 := dist_mir_pos ho hL z i
  rw [if_neg hz] at h2
  simp only [fpP, mpP] at h1
  omega

theorem no_close_clones (hm : 1 ≤ m) (z : (interp m).Map A → Prop)
    (hc : Classifies (2 * m - 1) z) (g : NK) (w : Fin 2 → A) (hw : NegEx g w) (j : Fin m) :
    ¬ ∀ i, Spec.dist z (negP m g i w) < Spec.dist z (posP m o j) := by
  intro hall
  obtain ⟨i, hi⟩ := gcls_pigeon m hm _ _ z (fpP ho) (fpP_injective ho) (hpos_iff ho) hc
    (gpP g w hw) (gpP_injective g w hw) (not_pos_gpP g w hw)
  have h1 := hi j
  have h2 := hall i
  simp only [fpP, gpP] at h1
  omega

open Classical in
theorem viol_b11 (hm : 2 ≤ m) (z : (interp m).Map A → Prop) (v : A) (col : Fin 3)
    (hT : z (railC m v col true)) (hF : z (railC m v col false)) (i : Fin m) :
    Spec.dist z (negP m (.b11 col) i ![v, v]) < Spec.dist z (posP m o ⟨0, by omega⟩) := by
  have hS := dist_sub z (negP m (.b11 col) i ![v, v]) (posP m o ⟨0, by omega⟩)
    {railC m v col true, railC m v col false, eC m (.b11 col) i ![v, v]} ?_
  · rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; simp [railC, eC, map_eq_iff]),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; simp [railC, eC, map_eq_iff]),
      Finset.sum_singleton,
      ind_sub_of_dim (dim_railC hL v col true), ind_sub_of_dim (dim_railC hL v col false),
      ind_sub_of_dim (dim_eC hL (.b11 col) i ![v, v] (by simp [NegEx]))] at hS
    simp only [negP, posP, railC, eC, msBit_iff', BitS, RailPat] at hS
    simp only [railC] at hT hF
    simp [hT, hF] at hS
    simp only [negP, posP]
    split_ifs at hS <;> omega
  · intro c hc hd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    obtain ⟨t, wc⟩ := c
    rw [msDim_iff'] at hd
    simp only [railC, eC, map_eq_iff] at hc
    cases t with
    | rail col' b =>
      cases b <;> simp_all [negP, posP, msBit_iff', BitS, DimS, RailPat, fun2_eq_iff] <;> first | tauto | omega
    | _ => simp_all [negP, posP, msBit_iff', BitS, DimS, RailPat, fun2_eq_iff, Fin.ext_iff] <;>
      omega

open Classical in
theorem viol_b00 (hm : 2 ≤ m) (z : (interp m).Map A → Prop) (v : A) (col : Fin 3)
    (hT : ¬ z (railC m v col true)) (hF : ¬ z (railC m v col false)) (i : Fin m) :
    Spec.dist z (negP m (.b00 col) i ![v, v]) < Spec.dist z (posP m o ⟨1, by omega⟩) := by
  have hS := dist_sub z (negP m (.b00 col) i ![v, v]) (posP m o ⟨1, by omega⟩)
    {railC m v col true, railC m v col false, eC m (.b00 col) i ![v, v]} ?_
  · rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; simp [railC, eC, map_eq_iff]),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; simp [railC, eC, map_eq_iff]),
      Finset.sum_singleton,
      ind_sub_of_dim (dim_railC hL v col true), ind_sub_of_dim (dim_railC hL v col false),
      ind_sub_of_dim (dim_eC hL (.b00 col) i ![v, v] (by simp [NegEx]))] at hS
    simp only [negP, posP, railC, eC, msBit_iff', BitS, RailPat] at hS
    simp only [railC] at hT hF
    simp [hT, hF] at hS
    simp only [negP, posP]
    split_ifs at hS <;> omega
  · intro c hc hd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    obtain ⟨t, wc⟩ := c
    rw [msDim_iff'] at hd
    simp only [railC, eC, map_eq_iff] at hc
    cases t with
    | rail col' b =>
      cases b <;> simp_all [negP, posP, msBit_iff', BitS, DimS, RailPat, fun2_eq_iff] <;> first | tauto | omega
    | _ => simp_all [negP, posP, msBit_iff', BitS, DimS, RailPat, fun2_eq_iff, Fin.ext_iff] <;>
      omega

open Classical in
theorem viol_vc (hm : 2 ≤ m) (z : (interp m).Map A → Prop) (v : A)
    (hF : ∀ col, z (railC m v col false)) (i : Fin m) :
    Spec.dist z (negP m .vc i ![v, v]) < Spec.dist z (posP m o ⟨0, by omega⟩) := by
  have hS := dist_sub z (negP m .vc i ![v, v]) (posP m o ⟨0, by omega⟩)
    {railC m v 0 false, railC m v 1 false, railC m v 2 false, eC m .vc i ![v, v]} ?_
  · rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; simp [railC, eC, map_eq_iff]),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; simp [railC, eC, map_eq_iff]),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; simp [railC, eC, map_eq_iff]),
      Finset.sum_singleton,
      ind_sub_of_dim (dim_railC hL v 0 false), ind_sub_of_dim (dim_railC hL v 1 false),
      ind_sub_of_dim (dim_railC hL v 2 false),
      ind_sub_of_dim (dim_eC hL .vc i ![v, v] (by simp [NegEx]))] at hS
    have h0 := hF 0
    have h1 := hF 1
    have h2 := hF 2
    simp only [negP, posP, railC, eC, msBit_iff', BitS, RailPat] at hS
    simp only [railC] at h0 h1 h2
    simp [h0, h1, h2] at hS
    simp only [negP, posP]
    split_ifs at hS <;> omega
  · intro c hc hd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    obtain ⟨t, wc⟩ := c
    rw [msDim_iff'] at hd
    simp only [railC, eC, map_eq_iff] at hc
    cases t with
    | rail col' b =>
      cases b <;> fin_cases col' <;>
        simp_all [negP, posP, msBit_iff', BitS, DimS, RailPat, fun2_eq_iff] <;> first | tauto | omega
    | _ => simp_all [negP, posP, msBit_iff', BitS, DimS, RailPat, fun2_eq_iff, Fin.ext_iff] <;>
      omega

open Classical in
theorem viol_ec (hm : 2 ≤ m) (z : (interp m).Map A → Prop) (u v : A) (col : Fin 3)
    (hadj : Adj u v) (hu : z (railC m u col true)) (hv : z (railC m v col true)) (i : Fin m) :
    Spec.dist z (negP m (.ec col) i ![u, v]) < Spec.dist z (posP m o ⟨0, by omega⟩) := by
  have huv : u ≠ v := by
    rintro rfl
    exact hL u hadj
  have hS := dist_sub z (negP m (.ec col) i ![u, v]) (posP m o ⟨0, by omega⟩)
    {railC m u col true, railC m v col true, eC m (.ec col) i ![u, v]} ?_
  · rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; simp [railC, eC, map_eq_iff, fun2_eq_iff, huv]),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; simp [railC, eC, map_eq_iff]),
      Finset.sum_singleton,
      ind_sub_of_dim (dim_railC hL u col true), ind_sub_of_dim (dim_railC hL v col true),
      ind_sub_of_dim (dim_eC hL (.ec col) i ![u, v] (by simpa [NegEx] using hadj))] at hS
    simp only [negP, posP, railC, eC, msBit_iff', BitS, RailPat] at hS
    simp only [railC] at hu hv
    simp [hu, hv] at hS
    simp only [negP, posP]
    split_ifs at hS <;> omega
  · intro c hc hd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    obtain ⟨t, wc⟩ := c
    rw [msDim_iff'] at hd
    simp only [railC, eC, map_eq_iff] at hc
    cases t with
    | rail col' b =>
      cases b <;> simp_all [negP, posP, msBit_iff', BitS, DimS, RailPat, fun2_eq_iff] <;> first | tauto | omega
    | _ => simp_all [negP, posP, msBit_iff', BitS, DimS, RailPat, fun2_eq_iff, Fin.ext_iff] <;>
      omega

theorem colorable_of_cls (hm : 2 ≤ m) (z : (interp m).Map A → Prop)
    (hc : Classifies (2 * m - 1) z) : ThreeColorable A := by
  have hm1 : 1 ≤ m := by omega
  have c1 : ∀ v col, ¬ (z (railC m v col true) ∧ z (railC m v col false)) := by
    rintro v col ⟨hT, hF⟩
    exact no_close_clones ho hL hm1 z hc (.b11 col) ![v, v] (by simp [NegEx]) ⟨0, by omega⟩
      (viol_b11 ho hL hm z v col hT hF)
  have c2 : ∀ v col, z (railC m v col true) ∨ z (railC m v col false) := by
    intro v col
    by_contra h
    push Not at h
    exact no_close_clones ho hL hm1 z hc (.b00 col) ![v, v] (by simp [NegEx]) ⟨1, by omega⟩
      (viol_b00 ho hL hm z v col h.1 h.2)
  have c3 : ∀ v, ∃ col, z (railC m v col true) := by
    intro v
    by_contra h
    push Not at h
    exact no_close_clones ho hL hm1 z hc .vc ![v, v] (by simp [NegEx]) ⟨0, by omega⟩
      (viol_vc ho hL hm z v (fun col => (c2 v col).resolve_left (h col)))
  choose χ hχ using c3
  refine ⟨χ, fun u v huv he => ?_⟩
  have hu := hχ u
  have hv := hχ v
  rw [he] at hu
  exact no_close_clones ho hL hm1 z hc (.ec (χ v)) ![u, v] huv ⟨0, by omega⟩
    (viol_ec ho hL hm z u v (χ v) huv hu hv)

end Cls

/-! ### The witness vector of a coloring -/

/-- The witness vector, by tag. -/
def WS (χ : A → Fin 3) : KT m → (Fin 2 → A) → Prop
  | .rail col b, w => (χ (w 0) = col ↔ b = true)
  | .sw, _ => True
  | .fco _, _ => True
  | _, _ => False

/-- The witness vector. -/
def zW (χ : A → Fin 3) : (interp m).Map A → Prop := fun c => WS χ c.1 c.2

/-- Swapping the two rails. -/
def swapT : KT m → KT m
  | .rail col b => .rail col (!b)
  | t => t

theorem swapT_swapT (t : KT m) : swapT (swapT t) = t := by
  cases t <;> simp [swapT]

/-- Swapping the two rails, on the interpreted universe. -/
def swapE : (interp m).Map A ≃ (interp m).Map A where
  toFun c := (swapT c.1, c.2)
  invFun c := (swapT c.1, c.2)
  left_inv c := by
    obtain ⟨t, w⟩ := c
    show (swapT (swapT t), w) = (t, w)
    rw [swapT_swapT]
  right_inv c := by
    obtain ⟨t, w⟩ := c
    show (swapT (swapT t), w) = (t, w)
    rw [swapT_swapT]

section Witness

variable {o : A} (ho : IsMin' o) (hL : NoLoop A) [Fintype A] (hm : 2 ≤ m) (χ : A → Fin 3)
include ho hL hm

theorem w_pos1 : Spec.dist (zW χ) (posP m o ⟨1, by omega⟩) =
    Spec.dist (zW χ) (posP m o ⟨0, by omega⟩) := by
  classical
  have h : ∀ c, ind (zW χ) (posP m o ⟨0, by omega⟩) c =
      ind (zW χ) (posP m o ⟨1, by omega⟩) (swapE c) := by
    intro c
    obtain ⟨t, w⟩ := c
    show ind (zW χ) (posP m o ⟨0, by omega⟩) (t, w) =
      ind (zW χ) (posP m o ⟨1, by omega⟩) (swapT t, w)
    unfold ind
    cases t with
    | rail col b =>
      cases b <;> simp [swapT, posP, zW, WS, msDim_iff', msBit_iff', BitS, DimS]
    | fco h =>
      simp only [swapT, posP, zW, WS, msDim_iff', msBit_iff', BitS, DimS]
      by_cases h2 : 2 ≤ h.val
      · have h0 : h ≠ ⟨0, by omega⟩ := fun e => by rw [e] at h2; simp at h2
        have h1 : h ≠ ⟨1, by omega⟩ := fun e => by rw [e] at h2; simp at h2
        simp [h0, h1]
      · simp [h2]
    | _ => simp [swapT, posP, zW, WS, msDim_iff', msBit_iff', BitS, DimS]
  have := Equiv.sum_comp (swapE (m := m) (A := A)) (ind (zW χ) (posP m o ⟨1, by omega⟩))
  have e1 := dist_eq_sum (zW χ) (posP m o ⟨1, by omega⟩)
  have e0 := dist_eq_sum (zW χ) (posP m o ⟨0, by omega⟩)
  simp only [← h] at this
  omega

theorem w_posh (h : Fin m) (h2 : 2 ≤ h.val) :
    (Spec.dist (zW χ) (posP m o h) : ℤ) + 1 = Spec.dist (zW χ) (posP m o ⟨0, by omega⟩) := by
  classical
  have hS := dist_sub (zW χ) (posP m o h) (posP m o ⟨0, by omega⟩) {fC m o h} ?_
  · rw [Finset.sum_singleton, ind_sub_of_dim (dim_fC ho hL h h2)] at hS
    have h0 : (⟨0, by omega⟩ : Fin m) ≠ h := fun e => by rw [← e] at h2; simp at h2
    simp only [posP, fC, msBit_iff', BitS, zW, WS] at hS
    simp [h0] at hS
    simp only [posP]
    omega
  · intro c hc hd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    obtain ⟨t, wc⟩ := c
    rw [msDim_iff'] at hd
    simp only [railC, eC, fC, map_eq_iff] at hc
    cases t with
    | rail col' b =>
      cases b <;> simp_all [negP, posP, msBit_iff', BitS, DimS, RailPat, fun2_eq_iff] <;> first | tauto | omega
    | _ => simp_all [negP, posP, msBit_iff', BitS, DimS, RailPat, fun2_eq_iff, Fin.ext_iff, isC_iff ho, cst] <;>
      omega

theorem w_mir (h : Fin m) :
    (Spec.dist (zW χ) (mirP m o h) : ℤ) = Spec.dist (zW χ) (posP m o h) + 1 := by
  have := dist_mir_pos ho hL (zW χ) h
  rw [if_pos (by simp [zW, WS, swC])] at this
  omega

theorem w_b11 (v : A) (col : Fin 3) (i : Fin m) :
    (Spec.dist (zW χ) (negP m (.b11 col) i ![v, v]) : ℤ) =
      Spec.dist (zW χ) (posP m o ⟨0, by omega⟩) + 1 := by
  classical
  have hS := dist_sub (zW χ) (negP m (.b11 col) i ![v, v]) (posP m o ⟨0, by omega⟩)
    {railC m v col true, railC m v col false, eC m (.b11 col) i ![v, v]} ?_
  · rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; simp [railC, eC, map_eq_iff]),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; simp [railC, eC, map_eq_iff]),
      Finset.sum_singleton,
      ind_sub_of_dim (dim_railC hL v col true), ind_sub_of_dim (dim_railC hL v col false),
      ind_sub_of_dim (dim_eC hL (.b11 col) i ![v, v] (by simp [NegEx]))] at hS
    simp only [negP, posP, railC, eC, msBit_iff', BitS, RailPat, zW, WS] at hS
    simp at hS
    simp only [negP, posP]
    split_ifs at hS <;> omega
  · intro c hc hd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    obtain ⟨t, wc⟩ := c
    rw [msDim_iff'] at hd
    simp only [railC, eC, fC, map_eq_iff] at hc
    cases t with
    | rail col' b =>
      cases b <;> simp_all [negP, posP, msBit_iff', BitS, DimS, RailPat, fun2_eq_iff] <;> first | tauto | omega
    | _ => simp_all [negP, posP, msBit_iff', BitS, DimS, RailPat, fun2_eq_iff, Fin.ext_iff, isC_iff ho, cst] <;>
      omega

theorem w_b00 (v : A) (col : Fin 3) (i : Fin m) :
    (Spec.dist (zW χ) (negP m (.b00 col) i ![v, v]) : ℤ) =
      Spec.dist (zW χ) (posP m o ⟨1, by omega⟩) + 1 := by
  classical
  have hS := dist_sub (zW χ) (negP m (.b00 col) i ![v, v]) (posP m o ⟨1, by omega⟩)
    {railC m v col true, railC m v col false, eC m (.b00 col) i ![v, v]} ?_
  · rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; simp [railC, eC, map_eq_iff]),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; simp [railC, eC, map_eq_iff]),
      Finset.sum_singleton,
      ind_sub_of_dim (dim_railC hL v col true), ind_sub_of_dim (dim_railC hL v col false),
      ind_sub_of_dim (dim_eC hL (.b00 col) i ![v, v] (by simp [NegEx]))] at hS
    simp only [negP, posP, railC, eC, msBit_iff', BitS, RailPat, zW, WS] at hS
    simp at hS
    simp only [negP, posP]
    split_ifs at hS <;> omega
  · intro c hc hd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    obtain ⟨t, wc⟩ := c
    rw [msDim_iff'] at hd
    simp only [railC, eC, fC, map_eq_iff] at hc
    cases t with
    | rail col' b =>
      cases b <;> simp_all [negP, posP, msBit_iff', BitS, DimS, RailPat, fun2_eq_iff] <;> first | tauto | omega
    | _ => simp_all [negP, posP, msBit_iff', BitS, DimS, RailPat, fun2_eq_iff, Fin.ext_iff, isC_iff ho, cst] <;>
      omega

theorem w_vc (v : A) (i : Fin m) :
    (Spec.dist (zW χ) (negP m .vc i ![v, v]) : ℤ) =
      Spec.dist (zW χ) (posP m o ⟨0, by omega⟩) := by
  classical
  have hS := dist_sub (zW χ) (negP m .vc i ![v, v]) (posP m o ⟨0, by omega⟩)
    {railC m v 0 false, railC m v 1 false, railC m v 2 false, eC m .vc i ![v, v]} ?_
  · rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; simp [railC, eC, map_eq_iff]),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; simp [railC, eC, map_eq_iff]),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; simp [railC, eC, map_eq_iff]),
      Finset.sum_singleton,
      ind_sub_of_dim (dim_railC hL v 0 false), ind_sub_of_dim (dim_railC hL v 1 false),
      ind_sub_of_dim (dim_railC hL v 2 false),
      ind_sub_of_dim (dim_eC hL .vc i ![v, v] (by simp [NegEx]))] at hS
    simp only [negP, posP, railC, eC, msBit_iff', BitS, RailPat, zW, WS] at hS
    simp at hS
    simp only [negP, posP]
    generalize χ v = cv at hS
    fin_cases cv <;> simp at hS <;> omega
  · intro c hc hd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    obtain ⟨t, wc⟩ := c
    rw [msDim_iff'] at hd
    simp only [railC, eC, fC, map_eq_iff] at hc
    cases t with
    | rail col' b =>
      cases b <;> fin_cases col' <;> simp_all [negP, posP, msBit_iff', BitS, DimS, RailPat, fun2_eq_iff] <;> first | tauto | omega
    | _ => simp_all [negP, posP, msBit_iff', BitS, DimS, RailPat, fun2_eq_iff, Fin.ext_iff, isC_iff ho, cst] <;>
      omega

theorem w_ec (u v : A) (col : Fin 3) (hadj : Adj u v) (hχ : χ u ≠ χ v) (i : Fin m) :
    (Spec.dist (zW χ) (posP m o ⟨0, by omega⟩) : ℤ) + 1 ≤
      Spec.dist (zW χ) (negP m (.ec col) i ![u, v]) := by
  classical
  have huv : u ≠ v := by
    rintro rfl
    exact hL u hadj
  have hS := dist_sub (zW χ) (negP m (.ec col) i ![u, v]) (posP m o ⟨0, by omega⟩)
    {railC m u col true, railC m v col true, eC m (.ec col) i ![u, v]} ?_
  · rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; simp [railC, eC, map_eq_iff, huv]),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; simp [railC, eC, map_eq_iff]),
      Finset.sum_singleton,
      ind_sub_of_dim (dim_railC hL u col true), ind_sub_of_dim (dim_railC hL v col true),
      ind_sub_of_dim (dim_eC hL (.ec col) i ![u, v] (by simpa [NegEx] using hadj))] at hS
    simp only [negP, posP, railC, eC, msBit_iff', BitS, RailPat, zW, WS] at hS
    simp at hS
    simp only [negP, posP]
    split_ifs at hS <;> first | omega | (exfalso; apply hχ; simp_all)
  · intro c hc hd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    obtain ⟨t, wc⟩ := c
    rw [msDim_iff'] at hd
    simp only [railC, eC, fC, map_eq_iff] at hc
    cases t with
    | rail col' b =>
      cases b <;> simp_all [negP, posP, msBit_iff', BitS, DimS, RailPat, fun2_eq_iff] <;> first | tauto | omega
    | _ => simp_all [negP, posP, msBit_iff', BitS, DimS, RailPat, fun2_eq_iff, Fin.ext_iff, isC_iff ho, cst] <;>
      omega

theorem cls_of_colorable (hχ : ∀ x y : A, Adj x y → χ x ≠ χ y) :
    Classifies (2 * m - 1) (zW (m := m) χ) := by
  classical
  set D := Spec.dist (zW (m := m) χ) (posP m o ⟨0, by omega⟩) with hD
  have up : ∀ j, Spec.dist (zW χ) (fT ho hm j).1 ≤ D := by
    intro j
    rcases j with h | j | u
    · simp only [fT, fpP]
      by_cases h2 : 2 ≤ h.val
      · have := w_posh ho hL hm χ h h2
        omega
      · have hh : h = ⟨0, by omega⟩ ∨ h = ⟨1, by omega⟩ := by
          have : h.val = 0 ∨ h.val = 1 := by omega
          rcases this with e | e
          · exact Or.inl (Fin.ext e)
          · exact Or.inr (Fin.ext e)
        rcases hh with e | e <;> rw [e]
        · exact (w_pos1 ho hL hm χ).le
    · simp only [fT, mpP]
      have := w_mir ho hL hm χ ⟨j.val + 2, by omega⟩
      have := w_posh ho hL hm χ ⟨j.val + 2, by omega⟩ (by simp)
      omega
    · simp only [fT, gpP]
      have := w_vc ho hL hm χ o ⟨0, by omega⟩
      omega
  have down : ∀ p : {a : (interp m).Map A // IsPoint a}, p ∉ Set.range (fT ho hm) →
      D ≤ Spec.dist (zW χ) p.1 := by
    rintro ⟨p, hp⟩ hnot
    show D ≤ Spec.dist (zW χ) p
    rw [isPoint_iff] at hp
    obtain ⟨t, wv⟩ := p
    cases t with
    | pos h =>
      exfalso
      apply hnot
      refine ⟨.inl h, Subtype.ext ?_⟩
      simp only [PosS, NegS, or_false, isC_iff ho] at hp
      simp only [fT, fpP, posP, map_eq_iff, true_and]
      rw [cst, eq_comm, fun2_eq_iff]
      exact hp
    | mir h =>
      simp only [PosS, NegS, false_or, isC_iff ho] at hp
      have hw : wv = cst o := by rw [cst, fun2_eq_iff]; exact hp
      subst hw
      by_cases h2 : 2 ≤ h.val
      · exfalso
        apply hnot
        refine ⟨.inr (.inl ⟨h.val - 2, by omega⟩), Subtype.ext ?_⟩
        simp only [fT, mpP, mirP, map_eq_iff, and_true, KT.mir.injEq]
        ext
        simp
        omega
      · have hh : h = ⟨0, by omega⟩ ∨ h = ⟨1, by omega⟩ := by
          have : h.val = 0 ∨ h.val = 1 := by omega
          rcases this with e | e
          · exact Or.inl (Fin.ext e)
          · exact Or.inr (Fin.ext e)
        have hmir := w_mir ho hL hm χ h
        have h01 := w_pos1 ho hL hm χ
        have hpos : Spec.dist (zW χ) (posP m o h) = D := by
          rcases hh with e | e
          · rw [e]
          · rw [e, h01]
        simp only [mirP] at hmir
        omega
    | neg g i =>
      simp only [PosS, NegS, false_or] at hp
      cases g with
      | b11 col =>
        have hw : wv = ![wv 0, wv 0] := by rw [fun2_eq_iff]; exact ⟨rfl, hp.symm⟩
        generalize wv 0 = v at hw
        subst hw
        have := w_b11 ho hL hm χ v col i
        simp only [negP] at this
        omega
      | b00 col =>
        have hw : wv = ![wv 0, wv 0] := by rw [fun2_eq_iff]; exact ⟨rfl, hp.symm⟩
        generalize wv 0 = v at hw
        subst hw
        have := w_b00 ho hL hm χ v col i
        have := w_pos1 ho hL hm χ
        simp only [negP] at *
        omega
      | vc =>
        have hw : wv = ![wv 0, wv 0] := by rw [fun2_eq_iff]; exact ⟨rfl, hp.symm⟩
        generalize wv 0 = v at hw
        subst hw
        have := w_vc ho hL hm χ v i
        simp only [negP] at this
        omega
      | ec col =>
        have hw : wv = ![wv 0, wv 1] := by rw [fun2_eq_iff]; exact ⟨rfl, rfl⟩
        have hadj : Adj (wv 0) (wv 1) := hp
        generalize wv 0 = u at hw hadj
        generalize wv 1 = v at hw hadj
        subst hw
        have := w_ec ho hL hm χ u v col hadj (hχ u v hadj) i
        simp only [negP] at this
        omega
    | _ => simp [PosS, NegS] at hp
  refine ⟨Set.range (fT ho hm), ?_, ?_, ?_⟩
  · rw [Set.ncard_range_of_injective (fT_injective ho hm), Nat.card_sum, Nat.card_sum,
      Nat.card_fin, Nat.card_fin, Nat.card_unique]
    omega
  · have hsub : Set.range (fpP (m := m) ho) ⊆
        Set.range (fT ho hm) ∩ {p | MSPos p.1} := by
      rintro _ ⟨h, rfl⟩
      exact ⟨⟨.inl h, rfl⟩, (hpos_iff ho _).mpr ⟨h, rfl⟩⟩
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_range_of_injective (fpP_injective ho), Nat.card_fin] at this
    beta_reduce
    omega
  · rintro _ ⟨j, rfl⟩ w hw
    exact (up j).trans (down w hw)

end Witness

end KMSR
