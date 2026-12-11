import Proof.Rows

/-!
# Entries, zero rows, and ranks
-/

namespace Thm16

open FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

variable {q : Problem.Param} {A : Type} [Language.graph.Structure A] [LinearOrder A]

instance instFiniteB [Finite A] : Finite (B q A) := (interp q).mapRel_finite A

/-! ### Entries -/

section One

variable (e : Edge A) (a a' : A) (i : Fin 3)

theorem one_c_vx : Spec.One q (cRow (q := q) e) (vxCol a) ↔ a = e.hi ∨ a = e.lo := by
  rw [one_iff]; simp [cRow, vxCol]
theorem one_c_fy : Spec.One q (cRow (q := q) e) (fyCol i a a') := by
  rw [one_iff]; simp [cRow, fyCol]
theorem not_one_o (c : B q A) : ¬Spec.One q (oRow (q := q) e) c := by
  rw [one_iff]; simp [oRow]
theorem not_one_o2 (c : B q A) : ¬Spec.One q (o2Row (q := q) e) c := by
  rw [one_iff]; simp [o2Row]
theorem not_one_t_vx [Finite A] [Nonempty A] : ¬Spec.One q tRow (vxCol (q := q) a) := by
  rw [one_iff]; simp [tRow, vxCol]
theorem one_t_fy [Finite A] [Nonempty A] : Spec.One q tRow (fyCol (q := q) i a a') ↔ tFull q = true := by
  rw [one_iff]; simp [tRow, fyCol]

end One

/-- The vertex part of a weight vector. -/
def xOf (u : B q A → Bool) (a : A) : Bool := u (vxCol a)

/-- The fresh part of a weight vector is not zero. -/
def Ynz (u : B q A → Bool) : Prop := ∃ i a a', u (fyCol i a a') = true

theorem isRow_vxCol (a : A) : ¬Spec.IsRow q (vxCol (q := q) a) := by
  rw [isRow_iff]; simp [vxCol, isRowTag]
theorem isRow_fyCol (i : Fin 3) (a a' : A) : ¬Spec.IsRow q (fyCol (q := q) i a a') := by
  rw [isRow_iff]; simp [fyCol, isRowTag]

theorem exists_col (P : B q A → Prop) :
    (∃ c, ¬Spec.IsRow q c ∧ P c) ↔ (∃ a, P (vxCol a)) ∨ ∃ i a a', P (fyCol i a a') := by
  constructor
  · rintro ⟨c, hc, h⟩
    rw [isRow_iff] at hc
    rcases col_cases c (by simpa using hc) with ⟨a, rfl⟩ | ⟨i, a, a', rfl⟩
    · exact Or.inl ⟨a, h⟩
    · exact Or.inr ⟨i, a, a', h⟩
  · rintro (⟨a, h⟩ | ⟨i, a, a', h⟩)
    · exact ⟨_, isRow_vxCol a, h⟩
    · exact ⟨_, isRow_fyCol i a a', h⟩

theorem hasOne_c (u : B q A → Bool) (e : Edge A) :
    Spec.HasOne q u (cRow e) ↔ xOf u e.hi = true ∨ xOf u e.lo = true ∨ Ynz u := by
  unfold Spec.HasOne Spec.Wt
  rw [exists_col]
  simp only [one_c_vx, one_c_fy, true_and, Ynz, xOf]
  constructor
  · rintro (⟨a, rfl | rfl, h⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl ⟨_, Or.inl rfl, h⟩
    · exact Or.inl ⟨_, Or.inr rfl, h⟩
    · exact Or.inr h

theorem not_hasOne_o (u : B q A → Bool) (e : Edge A) : ¬Spec.HasOne q u (oRow e) := by
  rintro ⟨c, -, h, -⟩; exact not_one_o e c h

theorem not_hasOne_o2 (u : B q A → Bool) (e : Edge A) : ¬Spec.HasOne q u (o2Row e) := by
  rintro ⟨c, -, h, -⟩; exact not_one_o2 e c h

theorem hasOne_t [Finite A] [Nonempty A] (u : B q A → Bool) :
    Spec.HasOne q u tRow ↔ tFull q = true ∧ Ynz u := by
  unfold Spec.HasOne Spec.Wt
  rw [exists_col]
  simp only [not_one_t_vx, one_t_fy, false_and, exists_false, false_or, Ynz]
  constructor
  · rintro ⟨i, a, a', h1, h2⟩; exact ⟨h1, i, a, a', h2⟩
  · rintro ⟨h1, i, a, a', h2⟩; exact ⟨i, a, a', h1, h2⟩

/-! ### Zero rows come first -/

/-- A zero row of `M ◦ u`. -/
def Zero (u : B q A → Bool) (b : B q A) : Prop := ¬Spec.HasOne q u b

/-- The ranking functions that put the zero rows first. -/
def ZF (p : Problem.Param) : Prop := p = .maxAsc ∨ p = .sum ∨ p = .lex

section ZeroFirst

variable [Finite A] [Nonempty A]

/-- A nonzero row has a first column with a one. -/
theorem exists_first_col (u : B q A → Bool) (a : B q A) (ha : Spec.HasOne q u a) :
    ∃ c, ¬Spec.IsRow q c ∧ Spec.Wt q u a c ∧
      ∀ c', ¬Spec.IsRow q c' → Spec.ColLt q c' c → ¬Spec.Wt q u a c' := by
  classical
  have : Fintype (B q A) := Fintype.ofFinite _
  obtain ⟨c0, hc0⟩ := ha
  obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun c => ¬Spec.IsRow q c ∧ Spec.Wt q u a c) (fun c => ckey c.1)
    ⟨c0, by simpa using hc0⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hmin
  refine ⟨c, hc.1, hc.2, fun c' hc' hlt hw => ?_⟩
  rw [colLt_iff] at hlt
  exact absurd (hmin c' ⟨hc', hw⟩) (not_le.mpr hlt.2.2)

theorem sumScore_zero (u : B q A → Bool) (b : B q A) (hb : Zero u b) : Spec.sumScore q u b = 0 :=
  Nat.card_eq_zero.mpr (Or.inl ⟨fun c => hb ⟨c.1, c.2⟩⟩)

theorem sumScore_pos (u : B q A → Bool) (b : B q A) (hb : ¬Zero u b) : 0 < Spec.sumScore q u b := by
  unfold Zero at hb; push Not at hb
  obtain ⟨c, hc⟩ := hb
  exact Nat.card_pos_iff.mpr ⟨⟨⟨c, hc⟩⟩, inferInstance⟩

theorem lexBefore_zero_iff (u : B q A → Bool) (b a : B q A) (hb : Zero u b) :
    Spec.LexBefore q u b a ↔ Spec.HasOne q u a := by
  constructor
  · rintro ⟨c, hc, -, h, -⟩; exact ⟨c, hc, h⟩
  · intro ha
    obtain ⟨c, hc, hw, hmin⟩ := exists_first_col u a ha
    refine ⟨c, hc, fun h => hb ⟨c, hc, h⟩, hw, fun c' hc' hlt => ?_⟩
    exact iff_of_false (fun h => hb ⟨c', hc', h⟩) (hmin c' hc' hlt)

theorem not_lexBefore_zero (u : B q A → Bool) (b a : B q A) (ha : Zero u a) :
    ¬Spec.LexBefore q u b a := by
  rintro ⟨c, hc, -, h, -⟩; exact ha ⟨c, hc, h⟩

theorem ahead_zero_nonzero {p : Problem.Param} (hp : ZF p) (u : B q A → Bool) (b a : B q A)
    (hb : Zero u b) (ha : ¬Zero u a) : Spec.AheadBy q p u b a ∧ ¬Spec.AheadBy q p u a b := by
  have ha' : Spec.HasOne q u a := not_not.mp ha
  rcases hp with rfl | rfl | rfl
  · exact ⟨⟨hb, ha'⟩, fun h => h.1 ha'⟩
  · have h1 := sumScore_zero u b hb
    have h2 := sumScore_pos u a ha
    refine ⟨?_, ?_⟩ <;> simp only [Spec.AheadBy] <;> omega
  · exact ⟨(lexBefore_zero_iff u b a hb).mpr ha', not_lexBefore_zero u a b hb⟩

theorem not_ahead_zero {p : Problem.Param} (hp : ZF p) (u : B q A → Bool) (b a : B q A)
    (ha : Zero u a) : ¬Spec.AheadBy q p u b a := by
  rcases hp with rfl | rfl | rfl
  · exact fun h => ha h.2
  · have h1 := sumScore_zero u a ha
    simp only [Spec.AheadBy]; omega
  · exact not_lexBefore_zero u b a ha

theorem not_ahead_self {p : Problem.Param} (hp : ZF p) (u : B q A → Bool) (a : B q A) :
    ¬Spec.AheadBy q p u a a := by
  rcases hp with rfl | rfl | rfl
  · exact fun h => h.1 h.2
  · exact lt_irrefl _
  · rintro ⟨c, -, h1, h2, -⟩; exact h1 h2

end ZeroFirst

/-! ### Ranks along the keys -/

/-- Precedence along the keys of the ascending layout, for the ranking function `p`. -/
def PV (p : Problem.Param) (u : B q A → Bool) (b a : B q A) : Prop :=
  Spec.AheadBy q p u b a ∨ (¬Spec.AheadBy q p u a b ∧ KLt b a)

/-- The rank along the keys of the ascending layout. -/
noncomputable def rankV (p : Problem.Param) (u : B q A → Bool) (a : B q A) : ℕ :=
  Nat.card {b // Spec.IsRow q b ∧ PV p u b a} + 1

section RankV

variable [Finite A] [Nonempty A] {p : Problem.Param} (hp : ZF p) (u : B q A → Bool)
include hp

theorem pv_zero_zero (b a : B q A) (hb : Zero u b) (ha : Zero u a) : PV p u b a ↔ KLt b a := by
  unfold PV
  rw [iff_false_intro (not_ahead_zero hp u b a ha), iff_true_intro (not_ahead_zero hp u a b hb)]
  simp

theorem pv_zero_nonzero (b a : B q A) (hb : Zero u b) (ha : ¬Zero u a) : PV p u b a :=
  Or.inl (ahead_zero_nonzero hp u b a hb ha).1

theorem not_pv_nonzero_zero (b a : B q A) (hb : ¬Zero u b) (ha : Zero u a) : ¬PV p u b a := by
  rintro (h | ⟨h, -⟩)
  · exact not_ahead_zero hp u b a ha h
  · exact h (ahead_zero_nonzero hp u a b ha hb).1

theorem not_pv_self (a : B q A) : ¬PV p u a a := by
  rintro (h | ⟨-, h⟩)
  · exact not_ahead_self hp u a h
  · exact lt_irrefl _ h

end RankV

/-! ### From the ranks of the specification to the ranks along the keys -/

/-- The ranking function along the keys: `r^asc_Max` for `r^dsc_Max`. -/
def vp (q : Problem.Param) : Problem.Param := if q = .maxDsc then .maxAsc else q

theorem zf_vp (q : Problem.Param) : ZF (vp q) := by
  cases q <;> simp [vp, ZF]

section Spec

variable [Finite A] [Nonempty A] (u : B q A → Bool)

theorem rowLt_iff_klt (hq : q ≠ .maxDsc) (b a : B q A) (hb : Spec.IsRow q b) (ha : Spec.IsRow q a) :
    Spec.RowLt q b a ↔ KLt b a := by
  rw [rowLt_iff, if_neg hq]
  rw [isRow_iff] at hb ha
  simp [hb, ha, KLt]

theorem rowLt_iff_klt_dsc (hq : q = .maxDsc) (b a : B q A) (hb : Spec.IsRow q b)
    (ha : Spec.IsRow q a) : Spec.RowLt q b a ↔ KLt a b := by
  rw [rowLt_iff, if_pos hq]
  rw [isRow_iff] at hb ha
  simp [hb, ha, KLt]

theorem rank_eq_rankV (hq : q ≠ .maxDsc) (a : B q A) (ha : Spec.IsRow q a) :
    Spec.rank q u a = rankV q u a := by
  unfold Spec.rank rankV
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun b => ?_)
  constructor
  · rintro ⟨hb, h⟩
    refine ⟨hb, ?_⟩
    unfold Spec.Precedes Spec.Ahead at h
    rwa [rowLt_iff_klt hq b a hb ha] at h
  · rintro ⟨hb, h⟩
    refine ⟨hb, ?_⟩
    unfold Spec.Precedes Spec.Ahead
    rwa [rowLt_iff_klt hq b a hb ha]

theorem pv_asym (b a : B q A) (h1 : PV .maxAsc u a b) (h2 : PV .maxAsc u b a) : False := by
  unfold PV Spec.AheadBy at h1 h2
  rcases h1 with h1 | ⟨h1, k1⟩ <;> rcases h2 with h2 | ⟨h2, k2⟩
  · exact h1.1 h2.2
  · exact h2 h1
  · exact h1 h2
  · exact lt_asymm k1 k2

theorem pv_total (b a : B q A) (hb : Spec.IsRow q b) (ha : Spec.IsRow q a) (hne : b ≠ a)
    (h1 : ¬PV .maxAsc u a b) (h2 : ¬PV .maxAsc u b a) : False := by
  unfold PV at h1 h2
  push Not at h1 h2
  have k1 := h1.2 h2.1
  have k2 := h2.2 h1.1
  rw [isRow_iff] at hb ha
  simp only [KLt] at k1 k2
  exact hne (rkey_inj b a hb ha (le_antisymm (not_lt.mp k1) (not_lt.mp k2)))

theorem rank_dsc (hq : q = .maxDsc) (a : B q A) (ha : Spec.IsRow q a) :
    Spec.rank q u a + rankV .maxAsc u a = Nat.card {b : B q A // Spec.IsRow q b} + 1 := by
  classical
  have hprec : ∀ b, Spec.IsRow q b → (Spec.Precedes q u b a ↔ PV .maxAsc u a b) := by
    intro b hb
    unfold Spec.Precedes Spec.Ahead PV
    rw [rowLt_iff_klt_dsc hq b a hb ha]
    subst hq
    simp only [Spec.AheadBy]
    tauto
  unfold Spec.rank rankV
  have e1 : Nat.card {b // Spec.IsRow q b ∧ Spec.Precedes q u b a} =
      Nat.card {b // Spec.IsRow q b ∧ PV .maxAsc u a b} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun b =>
      ⟨fun h => ⟨h.1, (hprec b h.1).mp h.2⟩, fun h => ⟨h.1, (hprec b h.1).mpr h.2⟩⟩)
  rw [e1]
  have : Fintype (B q A) := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsplit : (Finset.univ.filter fun b => Spec.IsRow q b) =
      insert a ((Finset.univ.filter fun b => Spec.IsRow q b ∧ PV .maxAsc u a b) ∪
        (Finset.univ.filter fun b => Spec.IsRow q b ∧ PV .maxAsc u b a)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union]
    constructor
    · intro hb
      by_cases hba : b = a
      · exact Or.inl hba
      · by_contra hc
        push Not at hc
        exact pv_total u b a hb ha hba (hc.2.1 hb) (hc.2.2 hb)
    · rintro (rfl | ⟨hb, -⟩ | ⟨hb, -⟩)
      · exact ha
      · exact hb
      · exact hb
  rw [hsplit, Finset.card_insert_of_notMem, Finset.card_union_of_disjoint]
  · ring
  · rw [Finset.disjoint_left]
    intro b h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact pv_asym u b a h1.2 h2.2
  · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
    exact ⟨fun h => not_pv_self (Or.inl rfl) u a h.2, fun h => not_pv_self (Or.inl rfl) u a h.2⟩

/-- The displacement of a row, along the keys. -/
noncomputable def D (p : Problem.Param) (u : B q A → Bool) (a : B q A) : ℕ :=
  Int.natAbs ((rankV p u a : ℤ) - (rankV p (fun _ => true) a : ℤ))

theorem displ_eq (a : B q A) (ha : Spec.IsRow q a) :
    Int.natAbs ((Spec.rank q u a : ℤ) - (Spec.rank q (fun _ => true) a : ℤ)) = D (vp q) u a := by
  by_cases hq : q = .maxDsc
  · have h1 := rank_dsc u hq a ha
    have h2 := rank_dsc (fun _ => true) hq a ha
    have hv : vp q = .maxAsc := by simp [vp, hq]
    rw [D, hv]
    have : (Spec.rank q u a : ℤ) - (Spec.rank q (fun _ => true) a : ℤ) =
        -((rankV .maxAsc u a : ℤ) - (rankV .maxAsc (fun _ => true) a : ℤ)) := by omega
    rw [this, Int.natAbs_neg]
  · have hv : vp q = q := by simp [vp, hq]
    rw [D, hv, rank_eq_rankV u hq a ha, rank_eq_rankV _ hq a ha]

open Classical in
theorem effect_eq [Fintype (B q A)] :
    Spec.effect q u = (Finset.univ.filter (Spec.IsRow q)).sup (D (vp q) u) := by
  classical
  unfold Spec.effect
  convert Finset.sup_congr rfl (fun a ha => ?_) using 2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  exact displ_eq u a ha

theorem effect_le_iff [Fintype (B q A)] (K : ℕ) :
    Spec.effect q u ≤ K ↔ ∀ a, Spec.IsRow q a → D (vp q) u a ≤ K := by
  classical
  rw [effect_eq, Finset.sup_le_iff]
  simp

theorem le_effect [Fintype (B q A)] (a : B q A) (ha : Spec.IsRow q a) :
    D (vp q) u a ≤ Spec.effect q u := by
  classical
  rw [effect_eq]
  exact Finset.le_sup (f := D (vp q) u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)

end Spec

end Thm16
