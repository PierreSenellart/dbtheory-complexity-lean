import Proof.Struct

/-!
# The numbers of the interpreted structure
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace WRed

/-- The chain elements: one per vertex, one per marked vertex. -/
def IsC {A : Type} [Language.markedGraph.Structure A] (t : WTag) (a : A) : Prop :=
  t = .gx ∨ (t = .mx ∧ MGMarked a)

/-- The tag of the bit position attached to a chain element. -/
def πt : WTag → WTag
  | .gx => .pg
  | .mx => .pm
  | t => t

section Values

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A] [Finite A]

instance mapFinite : Finite (interp.Map A) := FOInterpretation.map_finite interp A

local notation "Le" => Spec.WDLe (A := interp.Map A)
local notation "Pos" => Spec.WDPos (A := interp.Map A)

variable {a₀ : A}

omit [Language.markedGraph.Structure A] [Finite A] in
theorem isBot_iff (ha₀ : IsBot a₀) (c : A) : IsBot c ↔ c = a₀ :=
  ⟨fun h => le_antisymm (h a₀) (ha₀ c), fun h => h ▸ ha₀⟩

theorem rank_L0 (ha₀ : IsBot a₀) : bitRank Le Pos (P .pg a₀) = 0 := by
  rw [bitRank, Set.ncard_eq_zero]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hle hne
  obtain ⟨t, c, rfl⟩ := P_cases x
  rw [pos_iff] at hx
  rcases (lt_pos_iff hx (isPt_pg a₀)).mp ⟨hle, hne⟩ with h | ⟨-, h⟩
  · cases t <;> simp_all [WTag.idx]
  · exact absurd (ha₀ c) (not_le.mpr h)

omit [Language.markedGraph.Structure A] in
theorem exists_snd (ha₀ : IsBot a₀) (hne : ∃ x : A, x ≠ a₀) :
    ∃ a₁, a₀ < a₁ ∧ ∀ c, c < a₁ ↔ c = a₀ := by
  obtain ⟨a₁, ha₁, hmin⟩ := Set.exists_min_image {x : A | x ≠ a₀} id (Set.toFinite _) hne
  have hlt : a₀ < a₁ := lt_of_le_of_ne (ha₀ a₁) (Ne.symm ha₁)
  refine ⟨a₁, hlt, fun c => ⟨fun hc => ?_, fun hc => hc ▸ hlt⟩⟩
  by_contra hca
  exact absurd (hmin c hca) (not_le.mpr hc)

omit [Finite A] in
theorem rank_L1 (_ha₀ : IsBot a₀) {a₁ : A} (ha₁ : ∀ c, c < a₁ ↔ c = a₀) :
    bitRank Le Pos (P .pg a₁) = 1 := by
  rw [bitRank, Set.ncard_eq_one]
  refine ⟨P .pg a₀, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hle, hne⟩
    obtain ⟨t, c, rfl⟩ := P_cases x
    rw [pos_iff] at hx
    rcases (lt_pos_iff hx (isPt_pg a₁)).mp ⟨hle, hne⟩ with h | ⟨rfl, h⟩
    · cases t <;> simp_all [WTag.idx]
    · rw [(ha₁ c).mp h]
  · rintro rfl
    refine ⟨(pos_iff _ _).mpr (isPt_pg a₀), (lt_pos_iff (isPt_pg a₀) (isPt_pg a₁)).mpr
      (Or.inr ⟨rfl, (ha₁ a₀).mpr rfl⟩)⟩

variable {q : Fin N → interp.Map A}

/-- The number on the high positions. -/
noncomputable def Dval (A : Type) [Language.markedGraph.Structure A] [LinearOrder A] : ℕ :=
  binNum (Spec.WDLe (A := interp.Map A)) Spec.WDPos (fun p => p.1 = WTag.tp)

open Classical in
theorem numOf_vv (hq : BinEnum Le Pos q) (ha₀ : IsBot a₀) (a b : A) :
    Spec.numOf (P .vx a) (P .vx b) = if a = b then 0 else if AdjS a b then 1 else 2 := by
  unfold Spec.numOf
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, ← binNum_bot Le Pos]
    refine binNum_congr_on fun p hp => ?_
    obtain ⟨t, c, rfl⟩ := P_cases p
    rw [num_iff]
    cases t <;> simp [NumSem]
  rw [ite_eq_right hab]
  by_cases hadj : AdjS a b
  · rw [ite_eq_left hadj]
    have hpos : Pos (P .pg a₀) := (pos_iff _ _).mpr (isPt_pg a₀)
    rw [binNum_congr_on (b' := (· = P .pg a₀)), hq.binNum_single hpos, rank_L0 ha₀, pow_zero]
    intro p hp
    obtain ⟨t, c, rfl⟩ := P_cases p
    rw [num_iff, P_inj]
    cases t <;> simp [NumSem, hab, hadj, isBot_iff ha₀]
  · rw [ite_eq_right hadj]
    obtain ⟨a₁, -, ha₁⟩ := exists_snd ha₀ (by
      by_cases ha : a = a₀
      · exact ⟨b, fun hb => hab (ha.trans hb.symm)⟩
      · exact ⟨a, ha⟩)
    have hpos : Pos (P .pg a₁) := (pos_iff _ _).mpr (isPt_pg a₁)
    rw [binNum_congr_on (b' := (· = P .pg a₁)), hq.binNum_single hpos, rank_L1 ha₀ ha₁, pow_one]
    intro p hp
    obtain ⟨t, c, rfl⟩ := P_cases p
    rw [num_iff, P_inj]
    have hsnd : IsSnd c ↔ c = a₁ := by
      constructor
      · rintro ⟨m, hm, hmu⟩
        rcases lt_trichotomy c a₁ with h | h | h
        · exfalso
          rw [(ha₁ c).mp h] at hm
          exact absurd (ha₀ m) (not_le.mpr hm)
        · exact h
        · exfalso
          have h1 := hmu a₀ (lt_trans ((ha₁ a₀).mpr rfl) h)
          have h2 := hmu a₁ h
          rw [← h2] at h1
          exact absurd ((ha₁ a₀).mpr rfl) (by rw [h1]; exact lt_irrefl _)
      · rintro rfl
        exact ⟨a₀, (ha₁ a₀).mpr rfl, fun c hc => (ha₁ c).mp hc⟩
    cases t <;> simp [NumSem, hab, hadj, hsnd]

theorem numOf_vc (hq : BinEnum Le Pos q) (ha₀ : IsBot a₀) (a : A) {t : WTag} {b : A}
    (hb : IsC t b) : Spec.numOf (P .vx a) (P t b) = Dval A + 1 := by
  unfold Spec.numOf Dval
  have hpos : Pos (P .pg a₀) := (pos_iff _ _).mpr (isPt_pg a₀)
  rw [binNum_congr_on (b' := fun p => p.1 = WTag.tp ∨ p = P .pg a₀), hq.binNum_or,
    hq.binNum_single hpos, rank_L0 ha₀, pow_zero]
  · rintro p - h1 rfl
    simp at h1
  · intro p hp
    obtain ⟨s, c, rfl⟩ := P_cases p
    rw [num_iff, P_inj]
    rcases hb with rfl | ⟨rfl, hm⟩ <;> cases s <;> simp [NumSem, isBot_iff ha₀, *]

omit [Finite A] in
theorem numOf_symm (x y : interp.Map A) : Spec.numOf x y = Spec.numOf y x := by
  unfold Spec.numOf
  refine binNum_congr fun p => ?_
  obtain ⟨t, a, rfl⟩ := P_cases x
  obtain ⟨t', b, rfl⟩ := P_cases y
  obtain ⟨s, c, rfl⟩ := P_cases p
  rw [num_iff, num_iff, numSem_symm]

theorem denOf_pt (hq : BinEnum Le Pos q) (ha₀ : IsBot a₀) {t t' : WTag} {a b : A}
    (ha : IsPt t a) (hb : IsPt t' b) : Spec.denOf (P t a) (P t' b) = 1 := by
  unfold Spec.denOf
  have hpos : Pos (P .pg a₀) := (pos_iff _ _).mpr (isPt_pg a₀)
  rw [binNum_congr_on (b' := (· = P .pg a₀)), hq.binNum_single hpos, rank_L0 ha₀, pow_zero]
  intro p hp
  obtain ⟨s, c, rfl⟩ := P_cases p
  rw [den_iff, P_inj, isBot_iff ha₀]
  tauto

theorem thDenOf_eq (hq : BinEnum Le Pos q) (ha₀ : IsBot a₀) : Spec.thDenOf (interp.Map A) = 1 := by
  unfold Spec.thDenOf
  have hpos : Pos (P .pg a₀) := (pos_iff _ _).mpr (isPt_pg a₀)
  rw [binNum_congr_on (b' := (· = P .pg a₀)), hq.binNum_single hpos, rank_L0 ha₀, pow_zero]
  intro p hp
  obtain ⟨s, c, rfl⟩ := P_cases p
  rw [thDen_iff, P_inj, isBot_iff ha₀]

/-- The bits of the threshold attached to the chain. -/
def ChainBit (a₀ : A) (p : interp.Map A) : Prop :=
  (p.1 = WTag.pg ∧ p.2 0 ≠ a₀) ∨ (p.1 = WTag.pm ∧ MGMarked (p.2 0))

omit [Finite A] in
theorem thNumOf_eq (hq : BinEnum Le Pos q) (ha₀ : IsBot a₀) :
    Spec.thNumOf (interp.Map A) = ((Dval A + binNum Le Pos (ChainBit a₀) : ℕ) : ℤ) := by
  unfold Spec.thNumOf
  rw [ite_eq_right not_neg]
  congr 1
  unfold Dval
  rw [← hq.binNum_or]
  · refine binNum_congr_on fun p hp => ?_
    obtain ⟨s, c, rfl⟩ := P_cases p
    rw [thNum_iff, isBot_iff ha₀]
    simp [ChainBit]
  · rintro p - h1 (⟨h2, -⟩ | ⟨h2, -⟩) <;> rw [h1] at h2 <;> exact absurd h2 (by decide)

omit [LinearOrder A] [Finite A] in
theorem IsC.isPt {t : WTag} {a : A} (h : IsC t a) : IsPt t a := by
  rcases h with rfl | ⟨rfl, h⟩
  · trivial
  · exact h

omit [LinearOrder A] [Finite A] in
theorem IsC.not_isPt_π {t : WTag} {a : A} (h : IsC t a) (b : A) : ¬IsPt (πt t) b := by
  rcases h with rfl | ⟨rfl, -⟩ <;> simp [πt]

omit [Finite A] in
theorem IsC.pos_π {t : WTag} {a : A} (h : IsC t a) : Pos (P (πt t) a) :=
  (pos_iff _ _).mpr (h.not_isPt_π a)

omit [Finite A] in
theorem IsC.le_iff {t t' : WTag} {a b : A} (h : IsC t a) (h' : IsC t' b) :
    Le (P t a) (P t' b) ↔ (t.idx < t'.idx ∨ (t = t' ∧ a ≤ b)) := by
  rw [WRed.le_iff]
  simp [h.isPt, h'.isPt]

omit [Finite A] in
theorem IsC.le_π {t t' : WTag} {a b : A} (h : IsC t a) (h' : IsC t' b) :
    Le (P (πt t) a) (P (πt t') b) ↔ Le (P t a) (P t' b) := by
  rw [h.le_iff h', WRed.le_iff]
  simp only [h.not_isPt_π, h'.not_isPt_π, false_and, not_false_eq_true, and_self, or_true,
    true_and, false_or]
  rcases h with rfl | ⟨rfl, -⟩ <;> rcases h' with rfl | ⟨rfl, -⟩ <;> simp [πt, WTag.idx]

omit [LinearOrder A] [Finite A] in
theorem IsC.π_inj {t t' : WTag} {a b : A} (h : IsC t a) (h' : IsC t' b) :
    P (πt t) a = P (πt t') b ↔ P t a = P t' b := by
  rw [P_inj, P_inj]
  rcases h with rfl | ⟨rfl, -⟩ <;> rcases h' with rfl | ⟨rfl, -⟩ <;> simp [πt]

omit [Finite A] in
theorem IsC.lt_tp {t : WTag} {a : A} (h : IsC t a) (c : A) :
    Le (P (πt t) a) (P .tp c) ∧ P (πt t) a ≠ P .tp c := by
  rw [lt_pos_iff (h.not_isPt_π a) (isPt_tp c)]
  rcases h with rfl | ⟨rfl, -⟩ <;> simp [πt, WTag.idx]

omit [Finite A] in
theorem numOf_self (t : WTag) (a : A) : Spec.numOf (P t a) (P t a) = 0 := by
  unfold Spec.numOf
  rw [← binNum_bot Le Pos]
  refine binNum_congr_on fun p _ => ?_
  obtain ⟨s, c, rfl⟩ := P_cases p
  rw [num_iff]
  cases t <;> cases s <;> simp [NumSem]

omit [Finite A] in
theorem numOf_cc (hq : BinEnum Le Pos q) {t t' : WTag} {a b : A} (h : IsC t a) (h' : IsC t' b)
    (hle : Le (P t a) (P t' b)) (hne : P t a ≠ P t' b) :
    Spec.numOf (P t a) (P t' b) = 2 ^ bitRank Le Pos (P (πt t') b) - 1 := by
  unfold Spec.numOf
  rw [binNum_congr_on (b' := fun p => Le p (P (πt t') b) ∧ p ≠ P (πt t') b),
    hq.binNum_below h'.pos_π]
  intro p hp
  obtain ⟨s, c, rfl⟩ := P_cases p
  rw [pos_iff] at hp
  rw [num_iff, lt_pos_iff hp (h'.not_isPt_π b)]
  rw [h.le_iff h'] at hle
  rw [Ne, P_inj] at hne
  rcases h with rfl | ⟨rfl, hma⟩ <;> rcases h' with rfl | ⟨rfl, hmb⟩
  · have hab : a < b := by
      rcases hle with h | ⟨-, h⟩
      · exact absurd h (lt_irrefl _)
      · exact lt_of_le_of_ne h fun he => hne ⟨rfl, he⟩
    cases s <;> simp [NumSem, πt, WTag.idx] at hp ⊢
    constructor
    · rintro ⟨-, h | h⟩
      · exact h.trans hab
      · exact h
    · exact fun h => ⟨hab.ne, Or.inr h⟩
  · cases s <;> simp [NumSem, πt, WTag.idx, hmb] at hp ⊢
  · simp [WTag.idx] at hle
  · have hab : a < b := by
      rcases hle with h | ⟨-, h⟩
      · exact absurd h (lt_irrefl _)
      · exact lt_of_le_of_ne h fun he => hne ⟨rfl, he⟩
    cases s <;> simp [NumSem, πt, WTag.idx, hma, hmb, hab.ne] at hp ⊢
    exact fun h => h.trans hab

end Values

end WRed
