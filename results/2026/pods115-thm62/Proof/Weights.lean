import Proof.WF

/-!
# The weights of the interpreted structure
-/

open FirstOrder Language Structure DescriptiveComplexity Spec

set_option linter.unusedSectionVars false

noncomputable section

namespace FNNRed

variable {A : Type} [Language.markedArcGraph.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

/-- The numerator, as a natural number, of a numerator kind. -/
def numNat : NumK → (Fin 2 → A) → ℕ
  | .zero, _ => 0
  | .one, _ => 1
  | .pow, w => 2 ^ rk (w 0)
  | .below, w => 2 ^ rk (w 0) - 1

variable (A) in
/-- The enumeration of the positions. -/
def posE (i : Fin (Nat.card A)) : M A := posN (σ A i)

theorem binEnum : BinEnum (FNLe (A := M A)) FNPos (posE A) where
  injective i j h := by
    have := congrArg (fun x : M A => co x 0) h
    simpa [posE] using this
  posn_iff q := by
    rw [pos_iff]
    constructor
    · intro h
      refine ⟨(σ A).symm (co q 0), ?_⟩
      show q = posN (σ A ((σ A).symm (co q 0)))
      rw [OrderIso.apply_symm_apply]
      exact eq_posN h
    · rintro ⟨p, rfl⟩
      rfl
  le_iff p p' := by
    rw [le_iff]
    simp [posE]

theorem card_pos : 0 < Nat.card A := Nat.card_pos

theorem σ_zero_le (a : A) : σ A ⟨0, card_pos⟩ ≤ a := by
  rw [← (σ A).apply_symm_apply a, OrderIso.le_iff_le]
  exact Nat.zero_le _

theorem numVal_eq (x : M A) : numVal x = numNat (tg x).numK (co x) := by
  unfold numVal
  have hk := rk_lt (co x 0)
  have hlt : 2 ^ rk (co x 0) < 2 ^ Nat.card A := Nat.pow_lt_pow_right (by norm_num) hk
  have hpos : 1 < 2 ^ Nat.card A := Nat.one_lt_two_pow card_pos.ne'
  refine binEnum.binNum_eq_of_testBit _ ?_ _ fun p => ?_
  · rcases (tg x).numK with _ | _ | _ | _ <;> simp only [numNat] <;> omega
  · rw [num_iff]
    simp only [posE, tg_posN, co_posN, true_and]
    rcases hk : (tg x).numK with _ | _ | _ | _ <;> simp only [numSem, numNat]
    · simp
    · rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
      constructor
      · intro h
        have := h (σ A ⟨0, card_pos⟩)
        rw [OrderIso.le_iff_le] at this
        have : (p : ℕ) = 0 := Nat.le_zero.mp this
        simp [this]
      · intro h a
        have hp : (p : ℕ) = 0 := by simp at h; omega
        have : p = ⟨0, card_pos⟩ := Fin.ext hp
        rw [this]
        exact σ_zero_le a
    · rw [Nat.testBit_two_pow, decide_eq_true_iff, rk]
      constructor
      · intro h; rw [← h]; simp
      · intro h
        rw [← (σ A).apply_symm_apply (co x 0)]
        congr 1
        exact (Fin.ext h).symm
    · rw [Nat.testBit_two_pow_sub_one, decide_eq_true_iff, rk, ← Fin.lt_def,
        ← (σ A).lt_iff_lt, OrderIso.apply_symm_apply]

theorem denVal_eq (x : M A) (hx : (tg x).isNode = true ∨ (tg x).isEdge = true) :
    denVal x = 1 := by
  unfold denVal
  have hpos : 1 < 2 ^ Nat.card A := Nat.one_lt_two_pow card_pos.ne'
  refine binEnum.binNum_eq_of_testBit _ hpos _ fun p => ?_
  have h1 : ∀ m, Nat.testBit 1 m = decide (0 = m) := fun m => Nat.testBit_two_pow (n := 0)
  rw [den_iff, h1]
  simp only [posE, tg_posN, co_posN, true_and, hx]
  constructor
  · intro h
    have := h (σ A ⟨0, card_pos⟩)
    rw [OrderIso.le_iff_le] at this
    have : (p : ℕ) = 0 := Nat.le_zero.mp this
    simp [this]
  · intro h a
    have hp : (p : ℕ) = 0 := by simp at h; omega
    have : p = ⟨0, card_pos⟩ := Fin.ext hp
    rw [this]
    exact σ_zero_le a

/-- The real weight carried by a tagged tuple. -/
def wv (t : Tag) (w : Fin 2 → A) : ℝ :=
  (if t.neg then -1 else 1) * (numNat t.numK w : ℝ)

theorem weightVal_eq (x : M A) (hx : (tg x).isNode = true ∨ (tg x).isEdge = true) :
    weightVal x = wv (tg x) (co x) := by
  unfold weightVal weightOf Problem.Weight.toReal wv
  rw [denVal_eq x hx, numVal_eq, neg_iff]
  by_cases h : (tg x).neg = true <;> simp [h]

theorem weightVal_node (x : M A) (hx : (tg x).isNode = true) :
    weightVal x = wv (tg x) (co x) := weightVal_eq x (Or.inl hx)

theorem weightVal_edge (x : M A) (hx : (tg x).isEdge = true) :
    weightVal x = wv (tg x) (co x) := weightVal_eq x (Or.inr hx)

theorem weightVal_mkPt (t : Tag) (w : Fin 2 → A) (h : domSem t.domK w)
    (ht : t.isNode = true ∨ t.isEdge = true) : weightVal (mkPt t w h) = wv t w :=
  weightVal_eq _ ht

end FNNRed

end
