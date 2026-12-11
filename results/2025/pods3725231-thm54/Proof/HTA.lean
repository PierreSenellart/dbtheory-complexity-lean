import Proof.HWF

/-!
# Hardness: the decoded timed CEA of the output
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSectionVars false

variable {A : Type} [Language.turing.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

open Classical

/-- The well-formedness of the output. -/
abbrev hO (A : Type) [Language.turing.Structure A] [LinearOrder A] [Fintype A] [Nonempty A] :
    WFP (OU A) := wfp_ou

/-! ### Particular elements -/

/-- The all-minimal tuple. -/
noncomputable abbrev mt (A : Type) [LinearOrder A] [Fintype A] [Nonempty A] : Fin 5 → A :=
  tup (amin A) (amin A) (amin A) (amin A) (amin A)

/-- The initial element. -/
noncomputable def eInit : OU A := mkO (.idx .init) (mt A) allMin_amin
/-- The accepting control. -/
noncomputable def eAcc : OU A := mkO (.idx .acc) (mt A) allMin_amin
/-- A control of the initial sweep. -/
noncomputable def eCI (p a : A) (hp : TMPosn p) : OU A :=
  mkO (.idx .ci) (tup p a (amin A) (amin A) (amin A)) ⟨hp, tail2_tup _ _⟩
/-- A control of a main sweep. -/
noncomputable def eCR (τ b hh p a : A) (h1 : TMTr τ) (h2 : TMPosn hh) (h3 : TMPosn p) : OU A :=
  mkO (.idx .cr) (tup τ b hh p a) ⟨h1, h2, h3⟩
/-- The bit clock of a slot. -/
noncomputable def eZ (p a : A) (hp : TMPosn p) : OU A :=
  mkO (.idx .z) (tup p a (amin A) (amin A) (amin A)) ⟨hp, tail2_tup _ _⟩
/-- The timing clock of a slot. -/
noncomputable def eW (p a : A) (hp : TMPosn p) : OU A :=
  mkO (.idx .w) (tup p a (amin A) (amin A) (amin A)) ⟨hp, tail2_tup _ _⟩

@[simp] theorem eW_1 (p a : A) (hp : TMPosn p) : (eW p a hp).1.1 = .idx .w := rfl
@[simp] theorem eW_2 (p a : A) (hp : TMPosn p) :
    (eW p a hp).1.2 = tup p a (amin A) (amin A) (amin A) := rfl
@[simp] theorem eZ_1 (p a : A) (hp : TMPosn p) : (eZ p a hp).1.1 = .idx .z := rfl
@[simp] theorem eZ_2 (p a : A) (hp : TMPosn p) :
    (eZ p a hp).1.2 = tup p a (amin A) (amin A) (amin A) := rfl

theorem eInit_least (u : OU A) : u = eInit ∨ Lt eInit u := by
  by_cases ht : u.1.1 = .idx .init
  · by_cases hx : u.1.2 = mt A
    · left; exact OU.ext' ht hx
    · right
      rw [ou_lt]
      right
      refine ⟨ht.symm, ?_⟩
      have hd : AllMin u.1.2 := by have := u.2; rw [ht] at this; exact this
      exact absurd ((allMin_tup _).mp hd) hx
  · right
    rw [ou_lt]
    left
    show 0 < htR u.1.1
    cases h : u.1.1 with
    | idx i => cases i <;> simp_all [htR, ikR]
    | tr k => simp [htR]
    | pn k => simp [htR]
    | gn k i => simp [htR]

theorem pos_eInit : (pos (hO A) eInit).val = 0 := by
  rw [← (isFirst_iff (hO A) eInit)]
  intro b hb
  rcases eInit_least b with rfl | h
  · exact ou_irrefl _ hb
  · exact ou_irrefl _ (ou_trans _ _ _ ⟨hb, h⟩)

/-! ### Guards -/

theorem numOf_one (n : OU A) (k : TK) (hk : isTM k = true) (hn : n.1.1 = .gn k 1 ∨ n.1.1 = .gn k 2)
    (R : L.Relations 2) (hR : ∀ b, R2 R n b ↔ R2 sNumBit n b) :
    numOf (CP (OU A)) R (pos (hO A) n) = 1 := by
  rw [numOf_eq']
  have : (Finset.univ.filter fun y => R2 R n y) = {eInit} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hR, ou_numBit]
    constructor
    · rintro ⟨k', -, -, h1, h2⟩
      exact OU.ext' h1 ((allMin_tup _).mp h2)
    · rintro rfl; exact ⟨k, hk, hn, rfl, allMin_amin⟩
  rw [this, Finset.sum_singleton, pos_eInit, pow_zero]

/-- The guard node of a transition. -/
noncomputable def gNode (t : OU A) (k : TK) (i : Fin 3) (hk : t.1.1 = .tr k) : OU A :=
  mkO (.gn k i) t.1.2 (by have := t.2; rw [hk] at this; exact this)

theorem uq_gRoot (t : OU A) (k : TK) (hk : t.1.1 = .tr k) :
    uq sGRoot t = gNode t k 0 hk := by
  have hu := gRoot_uniq t k hk
  exact ((uq_spec hu).2 _ ((ou_gRoot t (gNode t k 0 hk)).mpr ⟨k, hk, rfl, rfl⟩)).symm

theorem uq_left (t : OU A) (k : TK) (hk : t.1.1 = .tr k) :
    uq sLeft (gNode t k 0 hk) = gNode t k 1 hk := by
  have hu := ((hO A).children (gNode t k 0 hk)).1 (Or.inr (Or.inl rfl)) |>.1
  exact ((uq_spec hu).2 _ ((ou_left (gNode t k 0 hk) (gNode t k 1 hk)).mpr ⟨k, rfl, rfl, rfl⟩)).symm

theorem uq_right (t : OU A) (k : TK) (hk : t.1.1 = .tr k) :
    uq sRight (gNode t k 0 hk) = gNode t k 2 hk := by
  have hu := ((hO A).children (gNode t k 0 hk)).1 (Or.inr (Or.inl rfl)) |>.2
  exact ((uq_spec hu).2 _ ((ou_right (gNode t k 0 hk) (gNode t k 2 hk)).mpr ⟨k, rfl, rfl, rfl⟩)).symm

theorem treeG_child (t : OU A) (k : TK) (hk : t.1.1 = .tr k) (i : Fin 3) (hi : i ≠ 0) :
    treeG (OU A) (pos (hO A) (gNode t k i hk)) =
      if isTM k then .atom (pos (hO A) (uq sAclock (gNode t k i hk))).val
        (if i = 1 then .eq else if bit1 k then .eq else .gt) 1 1
      else .top := by
  by_cases htm : isTM k = true
  · rw [if_pos htm]
    have hat : Kd .cAtom (el (OU A) (pos (hO A) (gNode t k i hk))) := by
      rw [el_pos, ou_kind]; show kindT (.gn k i) = .cAtom; rw [kindT_gn12 k i hi, if_pos htm]
    rw [treeG_atom _ hat]
    have h12 : (gNode t k i hk).1.1 = .gn k 1 ∨ (gNode t k i hk).1.1 = .gn k 2 := by
      match i, hi with
      | ⟨1, _⟩, _ => exact Or.inl rfl
      | ⟨2, _⟩, _ => exact Or.inr rfl
    have hu := ((hO A).atoms (gNode t k i hk)).2 (by rwa [el_pos] at hat)
    rw [firstN_uq (hO A) hu, numOf_one _ k htm h12 sNumBit (fun _ => Iff.rfl),
      numOf_one _ k htm h12 sDenBit (fun b => by rw [ou_denBit, ou_numBit])]
    congr 1
    apply cmpOf_eq
    · rw [el_pos, ou_op]
      refine ⟨k, htm, ?_⟩
      match i, hi with
      | ⟨1, _⟩, _ => exact Or.inl ⟨rfl, by simp⟩
      | ⟨2, _⟩, _ => exact Or.inr ⟨rfl, by simp⟩
    · intro c' hc'
      rw [el_pos, ou_op] at hc'
      obtain ⟨k', -, hc'⟩ := hc'
      rcases hc' with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> cases e <;> simp
  · rw [if_neg htm]
    have hn : ¬ (Kd .cAtom (el (OU A) (pos (hO A) (gNode t k i hk))) ∨
        Kd .cAnd (el (OU A) (pos (hO A) (gNode t k i hk))) ∨
        Kd .cOr (el (OU A) (pos (hO A) (gNode t k i hk)))) := by
      rw [el_pos, ou_kind, ou_kind, ou_kind]
      show ¬ (kindT (.gn k i) = .cAtom ∨ kindT (.gn k i) = .cAnd ∨ kindT (.gn k i) = .cOr)
      rw [kindT_gn12 k i hi, if_neg htm]
      simp
    exact treeG_other _ hn

theorem uq_aclock_w (t : OU A) (k : TK) (hk : t.1.1 = .tr k) (htm : isTM k = true) (p a : A)
    (hp : TMPosn p) (hs : SlotOf k t.1.2 p a) :
    uq sAclock (gNode t k 1 hk) = eW p a hp := by
  have hat : Kd .cAtom (gNode t k 1 hk) := by
    rw [ou_kind]; show kindT (.gn k 1) = .cAtom; rw [kindT_gn12 k 1 (by decide), if_pos htm]
  have hu := ((hO A).atoms (gNode t k 1 hk)).2 hat
  exact ((uq_spec hu).2 _ ((ou_aclock (gNode t k 1 hk) (eW p a hp)).mpr
    ⟨k, htm, Or.inl ⟨rfl, rfl⟩, hs, tail2_tup _ _⟩)).symm

theorem uq_aclock_z (t : OU A) (k : TK) (hk : t.1.1 = .tr k) (htm : isTM k = true) (p a : A)
    (hp : TMPosn p) (hs : SlotOf k t.1.2 p a) :
    uq sAclock (gNode t k 2 hk) = eZ p a hp := by
  have hat : Kd .cAtom (gNode t k 2 hk) := by
    rw [ou_kind]; show kindT (.gn k 2) = .cAtom; rw [kindT_gn12 k 2 (by decide), if_pos htm]
  have hu := ((hO A).atoms (gNode t k 2 hk)).2 hat
  exact ((uq_spec hu).2 _ ((ou_aclock (gNode t k 2 hk) (eZ p a hp)).mpr
    ⟨k, htm, Or.inr ⟨rfl, rfl⟩, hs, tail2_tup _ _⟩)).symm

theorem guard_eq (t : OU A) (k : TK) (hk : t.1.1 = .tr k) :
    (trE (hO A) t).guard = .and (treeG (OU A) (pos (hO A) (gNode t k 1 hk)))
      (treeG (OU A) (pos (hO A) (gNode t k 2 hk))) := by
  show treeG (OU A) (pos (hO A) (uq sGRoot t)) = _
  have hand : Kd .cAnd (el (OU A) (pos (hO A) (gNode t k 0 hk))) := by
    rw [el_pos, ou_kind]; rfl
  rw [uq_gRoot t k hk, treeG_and (hO A) _ hand]
  simp only [lc, rc, el_pos, uq_left t k hk, uq_right t k hk]

theorem guard_sat_tm (t : OU A) (k : TK) (hk : t.1.1 = .tr k) (htm : isTM k = true)
    (V : Valuation) (p a : A) (hp : TMPosn p) (hs : SlotOf k t.1.2 p a) :
    ClockCond.Sat V (trE (hO A) t).guard ↔ V (pos (hO A) (eW p a hp)) = some 1 ∧
      ∃ v, V (pos (hO A) (eZ p a hp)) = some v ∧ (if bit1 k then v = 1 else 1 < v) := by
  rw [guard_eq t k hk, treeG_child t k hk 1 (by decide), treeG_child t k hk 2 (by decide),
    if_pos htm, if_pos htm, uq_aclock_w t k hk htm p a hp hs, uq_aclock_z t k hk htm p a hp hs]
  simp only [show ((2 : Fin 3) = 1) = False by decide, if_true, if_false]
  simp only [ClockCond.Sat, ClockCond.clocks, ClockCond.eval, Finset.mem_union,
    Finset.mem_singleton]
  constructor
  · rintro ⟨-, ⟨v, hv, hv1⟩, ⟨v', hv', hv2⟩⟩
    refine ⟨?_, v', hv', ?_⟩
    · rw [hv]; simp [Cmp.holds] at hv1; rw [hv1]
    · by_cases hb : bit1 k = true
      · rw [if_pos hb] at hv2 ⊢; simpa [Cmp.holds] using hv2
      · rw [if_neg hb] at hv2 ⊢; simpa [Cmp.holds] using hv2
  · rintro ⟨h1, v', hv', h2⟩
    refine ⟨?_, ⟨1, h1, by simp [Cmp.holds]⟩, ⟨v', hv', ?_⟩⟩
    · rintro z (hz | hz)
      · rw [hz, h1]; exact rfl
      · rw [hz, hv']; exact rfl
    · by_cases hb : bit1 k = true
      · rw [if_pos hb] at h2 ⊢; simpa [Cmp.holds] using h2
      · rw [if_neg hb] at h2 ⊢; simpa [Cmp.holds] using h2

theorem guard_sat_ntm (t : OU A) (k : TK) (hk : t.1.1 = .tr k) (htm : isTM k = false)
    (V : Valuation) : ClockCond.Sat V (trE (hO A) t).guard := by
  rw [guard_eq t k hk, treeG_child t k hk 1 (by decide), treeG_child t k hk 2 (by decide)]
  simp [htm, ClockCond.Sat, ClockCond.clocks, ClockCond.eval]

/-! ### Sources, targets, resets, labels -/

theorem posv_inj {u v : OU A} (h : (pos (hO A) u).val = (pos (hO A) v).val) : u = v := by
  have e : pos (hO A) u = pos (hO A) v := Fin.ext h
  rw [← el_pos (hO A) u, e, el_pos]

theorem uq_pos_iff {R : L.Relations 2} {t : OU A} (hu : Uniq R t) (u : OU A) :
    (pos (hO A) (uq R t)).val = (pos (hO A) u).val ↔ R2 R t u := by
  constructor
  · intro h; rw [← posv_inj h]; exact (uq_spec hu).1
  · intro h; rw [← (uq_spec hu).2 u h]

theorem src_iff (t : OU A) (k : TK) (hk : t.1.1 = .tr k) (u : OU A) :
    (trE (hO A) t).src = (pos (hO A) u).val ↔ SrcR k t.1.2 u.1.1 u.1.2 := by
  simp only [trE]
  rw [uq_pos_iff (src_uniq t k hk), ou_src]
  constructor
  · rintro ⟨k', h1, h2⟩; rw [hk] at h1; cases h1; exact h2
  · intro h2; exact ⟨k, hk, h2⟩

theorem dst_iff (t : OU A) (k : TK) (hk : t.1.1 = .tr k) (u : OU A) :
    (trE (hO A) t).dst = (pos (hO A) u).val ↔ DstR k t.1.2 u.1.1 u.1.2 := by
  simp only [trE]
  rw [uq_pos_iff (dst_uniq t k hk), ou_dst]
  constructor
  · rintro ⟨k', h1, h2⟩; rw [hk] at h1; cases h1; exact h2
  · intro h2; exact ⟨k, hk, h2⟩

theorem dst_exists (t : OU A) (k : TK) (hk : t.1.1 = .tr k) :
    ∃ u : OU A, (trE (hO A) t).dst = (pos (hO A) u).val :=
  ⟨uq sDst t, by simp only [trE]⟩

theorem reset_iff (t : OU A) (k : TK) (hk : t.1.1 = .tr k) (u : OU A) :
    (pos (hO A) u).val ∈ (trE (hO A) t).resets ↔ ResetR k t.1.2 u.1.1 u.1.2 := by
  simp only [trE, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, e⟩
    rw [posv_inj e, ou_reset] at hy
    obtain ⟨k', h1, h2⟩ := hy; rw [hk] at h1; cases h1; exact h2
  · intro h2; exact ⟨u, (ou_reset t u).mpr ⟨k, hk, h2⟩, rfl⟩

theorem label_iff (t : OU A) (n : ℕ) :
    n ∈ (trE (hO A) t).labels ↔ ∃ y : OU A, n = (pos (hO A) y).val ∧ R2 sLabel t y := by
  simp only [trE, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, e⟩; exact ⟨y, e.symm, hy⟩
  · rintro ⟨y, e, hy⟩; exact ⟨y, hy, e.symm⟩

theorem tdom_of (t : OU A) (k : TK) (hk : t.1.1 = .tr k) : TDom k t.1.2 := by
  have := t.2; rw [hk] at this; exact this

theorem trans_kind (t : OU A) (ht : Kd .trans t) : ∃ k, t.1.1 = .tr k := by
  rw [ou_kind] at ht; exact kindT_trans ht

theorem gadget_of (t t' : OU A) (k : TK) (hk : t.1.1 = .tr k) (k' : TK) (hk' : t'.1.1 = .tr k')
    (hl : (trE (hO A) t).labels = (trE (hO A) t').labels)
    (hr : (trE (hO A) t).resets ≠ (trE (hO A) t').resets) : k = .g1 ∨ k = .g2 := by
  by_contra hg
  simp only [not_or] at hg
  have hy : HDom (.idx (.v k)) t.1.2 := tdom_of t k hk
  obtain ⟨y, hy1, hy2⟩ : ∃ y : OU A, y.1.1 = .idx (.v k) ∧ y.1.2 = t.1.2 :=
    ⟨mkO (.idx (.v k)) t.1.2 hy, rfl, rfl⟩
  have hly : R2 sLabel t y := (ou_label t y).mpr ⟨k, hk, hg.1, hg.2, hy1, hy2⟩
  have hm : ∃ y' : OU A, (pos (hO A) y).val = (pos (hO A) y').val ∧ R2 sLabel t' y' := by
    rw [← label_iff, ← hl, label_iff]; exact ⟨y, rfl, hly⟩
  obtain ⟨y', e, hy'⟩ := hm
  have eyy : y = y' := posv_inj e
  rw [ou_label] at hy'
  obtain ⟨k'', h1, -, -, h3, h4⟩ := hy'
  rw [← eyy, hy1] at h3
  rw [← eyy, hy2] at h4
  cases h3
  have htt : t = t' := OU.ext' (hk.trans h1.symm) h4
  exact hr (by rw [htt])

end Proof
