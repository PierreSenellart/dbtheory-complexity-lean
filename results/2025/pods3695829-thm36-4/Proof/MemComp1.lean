import Proof.MemSound

/-!
# From a yes-instance to a certificate: the order, the ranks and the multiplicities

The guessed order is any enumeration of the elements; the ranks of the bit positions are
certified by bijections with initial segments of it; the running sums of the
multiplicities are written in binary, with the carries given by ripple-carry certificates.
-/

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ProofDC.Mem

open Classical

variable {q : Param} {A : Type} [(L q).Structure A] [Fintype A] [DecidableEq A]

variable (A) in
/-- The enumeration of the elements. -/
noncomputable def eA : A ≃ Fin (Fintype.card A) := Fintype.equivFin A

variable (A) in
/-- The guessed order. -/
def OrdD (a b : A) : Prop := eA A a ≤ eA A b

theorem lin_OrdD : IsLinOrd (OrdD A) :=
  ⟨fun _ => le_refl _, fun _ _ _ h1 h2 => le_trans h1 h2,
    fun _ _ h1 h2 => (eA A).injective (le_antisymm h1 h2), fun a b => le_total (eA A a) (eA A b)⟩

variable (A) in
/-- A canonical binary writing of the numbers that fit. -/
noncomputable def repr (k : ℕ) : A × A → Prop :=
  if h : k < 2 ^ nW A then (exists_num lin_OrdD k h).choose else fun _ => False

theorem num_repr {k : ℕ} (hk : k < 2 ^ nW A) : num (OrdD A) (repr A k) = k := by
  rw [repr, dif_pos hk]
  exact (exists_num lin_OrdD k hk).choose_spec

/-- The carries of an addition, when it holds. -/
noncomputable def carryOf (x y s : A × A → Prop) : A × A → Prop :=
  if h : num (OrdD A) s = num (OrdD A) x + num (OrdD A) y then
    (exists_ripple_of lin_OrdD h).choose
  else fun _ => False

theorem ripple_carryOf {x y s : A × A → Prop}
    (h : num (OrdD A) s = num (OrdD A) x + num (OrdD A) y) :
    Ripple (OrdD A) x y s (carryOf x y s) := by
  rw [carryOf, dif_pos h]
  exact (exists_ripple_of lin_OrdD h).choose_spec

/-! ## Bounds -/

theorem rankR_lt (p : A) : rankR (rbOf q A) p < Fintype.card A := by
  unfold rankR
  calc _ ≤ (Finset.univ.erase p).card := Finset.card_le_card (fun y hy => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact Finset.mem_erase.mpr ⟨hy.2.2, Finset.mem_univ y⟩)
    _ < Fintype.card A := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]
      have : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨p⟩
      omega

theorem sum_rank_lt (s : Finset A) :
    ∑ p ∈ s, 2 ^ rankR (rbOf q A) p < 2 ^ nW A := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [Finset.eq_empty_of_isEmpty s, Finset.sum_empty]
    exact Nat.two_pow_pos _
  have hn : 0 < Fintype.card A := Fintype.card_pos
  have h1 : ∑ p ∈ s, 2 ^ rankR (rbOf q A) p ≤ ∑ _p ∈ s, 2 ^ (Fintype.card A - 1) :=
    Finset.sum_le_sum fun p _ => Nat.pow_le_pow_right (by norm_num)
      (by have := rankR_lt (q := q) p; omega)
  have h2 : ∑ _p ∈ s, 2 ^ (Fintype.card A - 1) ≤ Fintype.card A * 2 ^ (Fintype.card A - 1) := by
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Finset.card_le_univ s)
  have h3 : Fintype.card A * 2 ^ (Fintype.card A - 1) <
      2 ^ Fintype.card A * 2 ^ (Fintype.card A - 1) :=
    Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
  have h4 : 2 ^ Fintype.card A * 2 ^ (Fintype.card A - 1) ≤ 2 ^ nW A := by
    rw [← pow_add, nW_eq]
    apply Nat.pow_le_pow_right (by norm_num)
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card A = m + 1 := ⟨Fintype.card A - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    nlinarith
  omega

theorem multR_lt (E : EI q) (x : Fin (ar q E.1) → A) :
    multR (rbOf q A) E.1 E.2 x < 2 ^ nW A := by
  rw [multR_eq']
  exact sum_rank_lt _

/-! ## Ranks -/

/-- The bit positions below `p`. -/
noncomputable def Kf (p : A) : Finset A :=
  Finset.univ.filter fun y => isPosR (rbOf q A) y = true ∧
    rbOf q A (relLe q) ![y, p] = true ∧ y ≠ p

variable (q) in
/-- The elements below the rank of `p`. -/
noncomputable def Sf (p : A) : Finset A :=
  Finset.univ.filter fun y => ((eA A y : ℕ) < rankR (rbOf q A) p)

theorem card_Kf (p : A) : (Kf (q := q) p).card = rankR (rbOf q A) p := rfl

theorem card_Sf (p : A) : (Sf q p).card = rankR (rbOf q A) p := by
  unfold Sf
  rw [← Finset.card_map (eA A).toEmbedding, show (Finset.univ.filter fun y : A =>
      ((eA A y : ℕ) < rankR (rbOf q A) p)).map (eA A).toEmbedding =
      Finset.univ.filter fun i : Fin (Fintype.card A) => (i : ℕ) < rankR (rbOf q A) p by
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    exact ⟨fun ⟨a, ha, he⟩ => he ▸ ha, fun hi => ⟨(eA A).symm i, by simpa using hi, by simp⟩⟩,
    Fin.card_filter_val_lt]
  have := rankR_lt (q := q) p
  omega

/-- The bijection certifying the rank of `p`. -/
noncomputable def gK (p : A) : Kf (q := q) p ≃ Sf q p :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_coe, card_Kf, card_Sf])

variable (q) in
/-- `b` has the rank of `p` as index. -/
def RkD (p b : A) : Prop := Pos q p ∧ (eA A b : ℕ) = rankR (rbOf q A) p

variable (q) in
/-- The bijections between the positions below `p` and the elements below its rank. -/
def BijD (p y y' : A) : Prop := ∃ h : y ∈ Kf (q := q) p, (gK p ⟨y, h⟩ : A) = y'

theorem mem_Kf {p y : A} : y ∈ Kf (q := q) p ↔ Pos q y ∧ LeS q y p ∧ y ≠ p := by
  simp only [Kf, Finset.mem_filter, Finset.mem_univ, true_and, isPosR_iff, rbOf_eq_true]
  rfl

theorem mem_Sf_iff {p b y : A} (hb : (eA A b : ℕ) = rankR (rbOf q A) p) :
    y ∈ Sf q p ↔ OrdD A y b ∧ y ≠ b := by
  simp only [Sf, Finset.mem_filter, Finset.mem_univ, true_and, OrdD, ← hb]
  constructor
  · intro h
    exact ⟨le_of_lt (Fin.lt_def.mpr h), fun he => by rw [he] at h; exact lt_irrefl _ h⟩
  · rintro ⟨h1, h2⟩
    exact Fin.lt_def.mp (lt_of_le_of_ne h1 (fun he => h2 ((eA A).injective he)))

theorem bijOK_D {p b : A} (hb : RkD q p b) :
    (∀ y y', BijD q p y y' → (Pos q y ∧ LeS q y p ∧ y ≠ p) ∧ (OrdD A y' b ∧ y' ≠ b)) ∧
    (∀ y, Pos q y → LeS q y p → y ≠ p → ∃ y', BijD q p y y') ∧
    (∀ y', OrdD A y' b → y' ≠ b → ∃ y, BijD q p y y') ∧
    (∀ y y1 y2, BijD q p y y1 → BijD q p y y2 → y1 = y2) ∧
    (∀ y1 y2 y', BijD q p y1 y' → BijD q p y2 y' → y1 = y2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro y y' ⟨hy, rfl⟩
    exact ⟨mem_Kf.mp hy, (mem_Sf_iff hb.2).mp (gK p ⟨y, hy⟩).2⟩
  · intro y h1 h2 h3
    exact ⟨_, mem_Kf.mpr ⟨h1, h2, h3⟩, rfl⟩
  · intro y' h1 h2
    obtain ⟨⟨y, hy⟩, he⟩ := (gK (q := q) p).surjective ⟨y', (mem_Sf_iff hb.2).mpr ⟨h1, h2⟩⟩
    exact ⟨y, hy, by rw [he]⟩
  · rintro y y1 y2 ⟨h, rfl⟩ ⟨h', rfl⟩
    rfl
  · rintro y1 y2 y' ⟨h1, rfl⟩ ⟨h2, he⟩
    have := (gK (q := q) p).injective (Subtype.ext he)
    exact (congrArg Subtype.val this).symm

/-! ## Running sums of the multiplicities -/

/-- The bit position `p` contributes to the multiplicity of `E(x)`. -/
noncomputable def fv (E : EI q) (x : Fin (ar q E.1) → A) (p : A) : ℕ :=
  if Pos q p ∧ MultS E x p then 2 ^ rankR (rbOf q A) p else 0

/-- The running sum of the multiplicity of `E(x)`. -/
noncomputable def SAcc (E : EI q) (x : Fin (ar q E.1) → A) (p : A) : ℕ :=
  ∑ p' ∈ Finset.univ.filter (fun p' => OrdD A p' p), fv E x p'

/-- The running sums, written. -/
noncomputable def AccD (E : EI q) (x : Fin (ar q E.1) → A) (p : A) : A × A → Prop :=
  repr A (SAcc E x p)

/-- The bit added at `p`. -/
def AddD (E : EI q) (x : Fin (ar q E.1) → A) (p : A) (w : A × A) : Prop :=
  Pos q p ∧ MultS E x p ∧ isMinO (OrdD A) w.1 ∧ RkD q p w.2

/-- The carries of the running sums. -/
noncomputable def AccCD (E : EI q) (x : Fin (ar q E.1) → A) (p' : A) (w : A × A) : Prop :=
  ∃ p, succO (OrdD A) p p' ∧ carryOf (AccD E x p) (AddD E x p') (AccD E x p') w

theorem SAcc_lt (E : EI q) (x : Fin (ar q E.1) → A) (p : A) : SAcc E x p < 2 ^ nW A := by
  unfold SAcc fv
  rw [← Finset.sum_filter]
  exact sum_rank_lt _

theorem num_accD (E : EI q) (x : Fin (ar q E.1) → A) (p : A) :
    num (OrdD A) (AccD E x p) = SAcc E x p := num_repr (SAcc_lt E x p)

theorem num_addD [Nonempty A] (E : EI q) (x : Fin (ar q E.1) → A) (p : A) :
    num (OrdD A) (AddD E x p) = fv E x p := by
  unfold fv
  by_cases hpm : Pos q p ∧ MultS E x p
  · rw [if_pos hpm]
    let b := (eA A).symm ⟨rankR (rbOf q A) p, rankR_lt p⟩
    have hb : RkD q p b := ⟨hpm.1, by simp [b]⟩
    rw [num_congr (s' := fun w => isMinO (OrdD A) w.1 ∧ w.2 = b) (fun w => by
      unfold AddD
      constructor
      · rintro ⟨-, -, h1, h2⟩
        exact ⟨h1, (eA A).injective (Fin.ext (h2.2.trans hb.2.symm))⟩
      · rintro ⟨h1, h2⟩
        exact ⟨hpm.1, hpm.2, h1, h2 ▸ hb⟩), num_rank lin_OrdD, rankR_eq]
    obtain ⟨k1, k2, k3, k4, k5⟩ := bijOK_D hb
    rw [ncard_eq_of_rel (F := BijD q p) (K := fun y => Pos q y ∧ LeS q y p ∧ y ≠ p)
      (S := fun y => OrdD A y b ∧ y ≠ b) k1 (fun y hy => k2 y hy.1 hy.2.1 hy.2.2)
      (fun y hy => k3 y hy.1 hy.2) k4 k5]
  · rw [if_neg hpm, num_congr (s' := fun _ => False) (fun w => by
      unfold AddD
      simp only [iff_false, not_and]
      exact fun h1 h2 => absurd ⟨h1, h2⟩ hpm)]
    simp [num]

theorem pred_unique {O : A → A → Prop} (h : IsLinOrd O) {p p₂ p' : A} (h1 : succO O p p')
    (h2 : succO O p₂ p') : p₂ = p := by
  rcases h.2.2.2 p p₂ with h3 | h3
  · rcases h1.2.2 p₂ h3 h2.1 with h4 | h4
    · exact h4
    · exact absurd h4 h2.2.1
  · rcases h2.2.2 p h3 h1.1 with h4 | h4
    · exact h4.symm
    · exact absurd h4 h1.2.1

theorem accBaseD [Nonempty A] (E : EI q) (x : Fin (ar q E.1) → A) (p : A)
    (hp : isMinO (OrdD A) p) (w : A × A) : AccD E x p w ↔ AddD E x p w := by
  refine bits_of_num_eq lin_OrdD ?_ w
  rw [num_accD, num_addD, SAcc]
  have : (Finset.univ.filter fun p' => OrdD A p' p) = {p} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => lin_OrdD.2.2.1 _ _ h (hp y), fun h => h ▸ lin_OrdD.1 p⟩
  rw [this, Finset.sum_singleton]

theorem accStepD [Nonempty A] (E : EI q) (x : Fin (ar q E.1) → A) (p p' : A)
    (hs : succO (OrdD A) p p') :
    Ripple (OrdD A) (AccD E x p) (AddD E x p') (AccD E x p') (AccCD E x p') := by
  have hnum : num (OrdD A) (AccD E x p') = num (OrdD A) (AccD E x p) + num (OrdD A) (AddD E x p') := by
    rw [num_accD, num_accD, num_addD, SAcc, SAcc]
    have : (Finset.univ.filter fun p'' => OrdD A p'' p') =
        insert p' (Finset.univ.filter fun p'' => OrdD A p'' p) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        by_cases hy : y = p'
        · exact Or.inl hy
        · right
          rcases lin_OrdD.2.2.2 y p with h' | h'
          · exact h'
          · rcases hs.2.2 y h' h with h'' | h''
            · exact h'' ▸ lin_OrdD.1 p
            · exact absurd h'' hy
      · rintro (rfl | h)
        · exact lin_OrdD.1 _
        · exact lin_OrdD.2.1 _ _ _ h hs.1
    have hn : p' ∉ (Finset.univ.filter fun p'' => OrdD A p'' p) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => hs.2.1 (lin_OrdD.2.2.1 _ _ hs.1 h)
    rw [this, Finset.sum_insert hn, Nat.add_comm]
  have hc : AccCD E x p' = carryOf (AccD E x p) (AddD E x p') (AccD E x p') := by
    funext w
    apply propext
    constructor
    · rintro ⟨p₂, h2, h⟩
      rwa [pred_unique lin_OrdD hs h2] at h
    · intro h
      exact ⟨p, hs, h⟩
  rw [hc]
  exact ripple_carryOf hnum

theorem SAcc_max (E : EI q) (x : Fin (ar q E.1) → A) (p : A) (hp : isMaxO (OrdD A) p) :
    SAcc E x p = multR (rbOf q A) E.1 E.2 x := by
  unfold SAcc fv
  have : (Finset.univ.filter fun p' => OrdD A p' p) = Finset.univ := by
    ext y
    simp [hp y]
  rw [this, multR_eq', Finset.sum_filter]

end ProofDC.Mem
