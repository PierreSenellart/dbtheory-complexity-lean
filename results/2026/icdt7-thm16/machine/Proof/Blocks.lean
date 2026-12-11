import Proof.Defs

/-! The blocks of columns and the clause rows. -/

namespace Thm16

/-- The base block of vertex `v`. -/
def baseB (n v : ℕ) : ℕ := 2 * n - 1 - v
/-- The pad block of vertex `v` for partner `w`. -/
def padB (n v w : ℕ) : ℕ := 2 * n + v * n + w
/-- The slot block of the pair `(i, j)`. -/
def slotB (n i j : ℕ) : ℕ := 2 * n + 2 * n * n + i * n + j

/-- The block of vertex `v` for partner `w`: the slot if they are adjacent, the pad otherwise. -/
def Xb (A : List (List Bool)) (v w : ℕ) : ℕ :=
  if edgeV A v w then (if v < A.length then slotB A.length v w else slotB A.length w (v - A.length))
  else padB A.length v w

theorem div_mod_eq {n q r x : ℕ} (hr : r < n) (hx : x = q * n + r) : x / n = q ∧ x % n = r := by
  have hn : 0 < n := by omega
  subst hx
  exact (Nat.div_mod_unique hn).2 ⟨by ring, hr⟩

theorem decode {n x a : ℕ} (hx : x < a * n) : x / n < a ∧ x % n < n ∧ x = x / n * n + x % n := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hx
    · exact h
  refine ⟨Nat.div_lt_of_lt_mul (by linarith), Nat.mod_lt _ hn, ?_⟩
  have := Nat.div_add_mod x n
  linarith [mul_comm n (x / n)]

theorem mul_lt_mul_of_lt {v a n w : ℕ} (hv : v < a) (hw : w < n) : v * n + w < a * n := by
  have : (v + 1) * n ≤ a * n := Nat.mul_le_mul_right _ hv
  nlinarith

theorem padB_lt {n v w : ℕ} (hv : v < 2 * n) (hw : w < n) :
    2 * n ≤ padB n v w ∧ padB n v w < 2 * n + 2 * n * n := by
  unfold padB
  have := mul_lt_mul_of_lt hv hw
  constructor <;> nlinarith

theorem slotB_lt {n i j : ℕ} (hi : i < n) (hj : j < n) :
    2 * n + 2 * n * n ≤ slotB n i j ∧ slotB n i j < nb n := by
  unfold slotB nb
  have := mul_lt_mul_of_lt hi hj
  constructor <;> nlinarith

theorem slotB_inj {n i j i' j' : ℕ} (hj : j < n) (hj' : j' < n)
    (h : slotB n i j = slotB n i' j') : i = i' ∧ j = j' := by
  unfold slotB at h
  have h1 := div_mod_eq hj (show i * n + j = i * n + j from rfl)
  have h2 := div_mod_eq hj' (show i * n + j = i' * n + j' by omega)
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

theorem padB_inj {n v w v' w' : ℕ} (hw : w < n) (hw' : w' < n)
    (h : padB n v w = padB n v' w') : v = v' ∧ w = w' := by
  unfold padB at h
  have h1 := div_mod_eq hw (show v * n + w = v * n + w from rfl)
  have h2 := div_mod_eq hw' (show v * n + w = v' * n + w' by omega)
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

section

variable (A : List (List Bool))

theorem edgeV_lt {v : ℕ} (hv : v < A.length) (w : ℕ) : edgeV A v w = edge A v w := by
  simp [edgeV, hv]

theorem edgeV_ge {v : ℕ} (hv : A.length ≤ v) (w : ℕ) : edgeV A v w = edge A w (v - A.length) := by
  simp [edgeV, not_lt.2 hv]

theorem Xb_cases {v w : ℕ} (hv : v < 2 * A.length) (hw : w < A.length) :
    (edgeV A v w = true ∧ ∃ i j, i < A.length ∧ j < A.length ∧ edge A i j = true ∧
        Xb A v w = slotB A.length i j ∧ (v = i ∨ v = A.length + j) ∧
        (v < A.length → j = w) ∧ (A.length ≤ v → i = w)) ∨
      (edgeV A v w = false ∧ Xb A v w = padB A.length v w) := by
  unfold Xb
  by_cases he : edgeV A v w = true
  · left
    refine ⟨he, ?_⟩
    by_cases hvn : v < A.length
    · rw [edgeV_lt A hvn] at he
      exact ⟨v, w, hvn, hw, he, by simp [edgeV_lt A hvn, he, hvn], Or.inl rfl,
        fun _ => rfl, fun h => absurd h (not_le.2 hvn)⟩
    · rw [edgeV_ge A (not_lt.1 hvn)] at he
      refine ⟨w, v - A.length, hw, by omega, he, ?_, Or.inr (by omega), fun h => absurd h hvn,
        fun _ => rfl⟩
      simp [edgeV_ge A (not_lt.1 hvn), he, hvn]
  · right
    simp only [Bool.not_eq_true] at he
    simp [he]

theorem Xb_ge {v w : ℕ} (hv : v < 2 * A.length) (hw : w < A.length) :
    2 * A.length ≤ Xb A v w := by
  rcases Xb_cases A hv hw with ⟨_, i, j, hi, hj, _, h, _⟩ | ⟨_, h⟩
  · rw [h]; have := (slotB_lt hi hj).1; omega
  · rw [h]; exact (padB_lt hv hw).1

theorem Xb_lt {v w : ℕ} (hv : v < 2 * A.length) (hw : w < A.length) : Xb A v w < nb A.length := by
  rcases Xb_cases A hv hw with ⟨_, i, j, hi, hj, _, h, _⟩ | ⟨_, h⟩
  · rw [h]; exact (slotB_lt hi hj).2
  · rw [h]; have := (padB_lt hv hw).2; unfold nb; omega

theorem baseB_lt {v : ℕ} (hv : v < 2 * A.length) : baseB A.length v < 2 * A.length := by
  unfold baseB; omega

theorem Xb_inj {v w w' : ℕ} (hv : v < 2 * A.length) (hw : w < A.length) (hw' : w' < A.length)
    (h : Xb A v w = Xb A v w') : w = w' := by
  rcases Xb_cases A hv hw with ⟨_, i, j, hi, hj, _, h1, _, hj1, hi1⟩ | ⟨_, h1⟩ <;>
  rcases Xb_cases A hv hw' with ⟨_, i', j', hi', hj', _, h2, _, hj2, hi2⟩ | ⟨_, h2⟩
  · rw [h1, h2] at h
    obtain ⟨rfl, rfl⟩ := slotB_inj hj hj' h
    by_cases hvn : v < A.length
    · rw [← hj1 hvn, ← hj2 hvn]
    · rw [← hi1 (by omega), ← hi2 (by omega)]
  · rw [h1, h2] at h; have := (slotB_lt hi hj).1; have := (padB_lt hv hw').2; omega
  · rw [h1, h2] at h; have := (slotB_lt hi' hj').1; have := (padB_lt hv hw).2; omega
  · rw [h1, h2] at h; exact (padB_inj hw hw' h).2

/-- The blocks of the clause of vertex `v`: its base block and one block for each partner. -/
theorem inC_iff {v b : ℕ} (hv : v < 2 * A.length) (hb : b < nb A.length) :
    inC A v b = true ↔ b = baseB A.length v ∨ ∃ w < A.length, b = Xb A v w := by
  unfold inC
  split_ifs with h1 h2
  · constructor
    · intro h; left; simpa [baseB] using h
    · rintro (h | ⟨w, hw, h⟩)
      · simp [h, baseB]
      · have := Xb_ge A hv hw; omega
  · obtain ⟨hq, hr, hx⟩ := decode (n := A.length) (x := b - 2 * A.length) (a := 2 * A.length) (by
      have : b - 2 * A.length < 2 * A.length * A.length := by omega
      simpa [mul_comm, mul_assoc, mul_left_comm] using this)
    have hbpad : b = padB A.length ((b - 2 * A.length) / A.length) ((b - 2 * A.length) % A.length) := by unfold padB; omega
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
    constructor
    · rintro ⟨hq', he⟩
      right
      refine ⟨(b - 2 * A.length) % A.length, hr, ?_⟩
      rcases Xb_cases A hv hr with ⟨he', _⟩ | ⟨_, h⟩
      · exact absurd (he.symm.trans he') (by simp)
      · rw [h, ← hq']; exact hbpad
    · rintro (h | ⟨w, hw, h⟩)
      · unfold baseB at h; omega
      · rcases Xb_cases A hv hw with ⟨_, i, j, hi, hj, _, h', _⟩ | ⟨he, h'⟩
        · have := (slotB_lt hi hj).1; omega
        · rw [h'] at h
          obtain ⟨h3, h4⟩ := padB_inj hr hw (hbpad.symm.trans h)
          exact ⟨h3, by rw [h4]; exact he⟩
  · have hx' : b - 2 * A.length - 2 * A.length * A.length < A.length * A.length := by unfold nb at hb; omega
    obtain ⟨hq, hr, hx⟩ := decode (n := A.length) (x := b - 2 * A.length - 2 * A.length * A.length) (a := A.length) hx'
    set i := (b - 2 * A.length - 2 * A.length * A.length) / A.length
    set j := (b - 2 * A.length - 2 * A.length * A.length) % A.length
    have hbslot : b = slotB A.length i j := by unfold slotB; omega
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨he, hvij⟩
      right
      rcases hvij with rfl | rfl
      · refine ⟨j, hr, ?_⟩
        rw [hbslot]; unfold Xb
        simp [edgeV_lt A hq, he, hq]
      · refine ⟨i, hq, ?_⟩
        rw [hbslot]; unfold Xb
        have : ¬ A.length + j < A.length := by omega
        simp [edgeV, he, this]
    · rintro (h | ⟨w, hw, h⟩)
      · unfold baseB at h; omega
      · rcases Xb_cases A hv hw with ⟨_, i', j', hi', hj', he', h', hvij, _⟩ | ⟨_, h'⟩
        · rw [h'] at h
          obtain ⟨rfl, rfl⟩ := slotB_inj hr hj' (hbslot.symm.trans h)
          exact ⟨he', hvij⟩
        · have := (padB_lt hv hw).2; omega

theorem blocks_eq {v : ℕ} (hv : v < 2 * A.length) :
    (Finset.range (nb A.length)).filter (fun b => inC A v b = true) =
      insert (baseB A.length v) ((Finset.range A.length).image (Xb A v)) := by
  ext b
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨hb, h⟩
    rcases (inC_iff A hv hb).1 h with h | ⟨w, hw, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨w, hw, h.symm⟩
  · rintro (h | ⟨w, hw, h⟩)
    · have hb : b < nb A.length := by
        have := baseB_lt A hv; unfold nb; nlinarith
      exact ⟨hb, (inC_iff A hv hb).2 (Or.inl h)⟩
    · have hb : b < nb A.length := h ▸ Xb_lt A hv hw
      exact ⟨hb, (inC_iff A hv hb).2 (Or.inr ⟨w, hw, h.symm⟩)⟩

/-- Every clause has `n + 1` blocks. -/
theorem card_blocks {v : ℕ} (hv : v < 2 * A.length) :
    ((Finset.range (nb A.length)).filter (fun b => inC A v b = true)).card = A.length + 1 := by
  rw [blocks_eq A hv, Finset.card_insert_of_notMem, Finset.card_image_of_injOn, Finset.card_range]
  · intro w hw w' hw' h
    exact Xb_inj A hv (by simpa using hw) (by simpa using hw') h
  · simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro w hw h
    have := Xb_ge A hv hw; have := baseB_lt A hv; omega

/-- A block in two different clauses is the slot of an edge. -/
theorem inC_two {v v' b : ℕ} (hv : v < 2 * A.length) (hv' : v' < 2 * A.length)
    (hb : b < nb A.length) (h : inC A v b = true) (h' : inC A v' b = true) (hne : v ≠ v') :
    ∃ i j, i < A.length ∧ j < A.length ∧ edge A i j = true ∧ b = slotB A.length i j := by
  rcases (inC_iff A hv hb).1 h with h1 | ⟨w, hw, h1⟩ <;>
  rcases (inC_iff A hv' hb).1 h' with h2 | ⟨w', hw', h2⟩
  · unfold baseB at h1 h2; omega
  · have := Xb_ge A hv' hw'; have := baseB_lt A hv; omega
  · have := Xb_ge A hv hw; have := baseB_lt A hv'; omega
  · rcases Xb_cases A hv hw with ⟨_, i, j, hi, hj, he, h3, _⟩ | ⟨_, h3⟩
    · exact ⟨i, j, hi, hj, he, h1.trans h3⟩
    · rcases Xb_cases A hv' hw' with ⟨_, i, j, hi, hj, he, h4, _⟩ | ⟨_, h4⟩
      · exact ⟨i, j, hi, hj, he, h2.trans h4⟩
      · have := padB_inj hw hw' ((h1.trans h3).symm.trans (h2.trans h4))
        exact absurd this.1 hne

/-- The clauses containing the slot of an edge. -/
theorem inC_slot {v i j : ℕ} (hv : v < 2 * A.length) (hi : i < A.length) (hj : j < A.length)
    (he : edge A i j = true) : inC A v (slotB A.length i j) = true ↔ v = i ∨ v = A.length + j := by
  have hb := (slotB_lt hi hj).2
  rw [inC_iff A hv hb]
  constructor
  · rintro (h | ⟨w, hw, h⟩)
    · have := (slotB_lt hi hj).1; have := baseB_lt A hv; omega
    · rcases Xb_cases A hv hw with ⟨_, i', j', hi', hj', _, h3, hvij, _⟩ | ⟨_, h3⟩
      · obtain ⟨rfl, rfl⟩ := slotB_inj hj hj' (h.trans h3)
        exact hvij
      · have := (slotB_lt hi hj).1; have := (padB_lt hv hw).2; omega
  · rintro (rfl | rfl)
    · right; refine ⟨j, hj, ?_⟩
      unfold Xb; simp [edgeV_lt A hi, he, hi]
    · right; refine ⟨i, hi, ?_⟩
      unfold Xb
      have : ¬ A.length + j < A.length := by omega
      simp [edgeV, he, this]

/-- Counting columns of a block-structured row. -/
theorem card_cols (P : ℕ → Prop) [DecidablePred P] (k : ℕ) (hk : 0 < k) : ∀ D : ℕ,
    ((Finset.range (D * k)).filter fun c => P (c / k)).card =
      k * ((Finset.range D).filter P).card
  | 0 => by simp
  | D + 1 => by
    have hsplit : Finset.range ((D + 1) * k) =
        Finset.range (D * k) ∪ Finset.Ico (D * k) ((D + 1) * k) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (by omega)
        (by nlinarith)]
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (by
        rw [Finset.range_eq_Ico]; exact Finset.Ico_disjoint_Ico_consecutive _ _ _)),
      card_cols P k hk D, Finset.range_add_one, Finset.filter_insert]
    have hdiv : ∀ c ∈ Finset.Ico (D * k) ((D + 1) * k), c / k = D := by
      intro c hc
      simp only [Finset.mem_Ico] at hc
      exact (div_mod_eq (r := c - D * k) (by have := hc.2; rw [add_mul, one_mul] at this; omega) (by omega)).1
    rw [Finset.filter_congr (p := fun c => P (c / k)) (q := fun _ => P D)
      (fun c hc => by rw [hdiv c hc])]
    by_cases hP : P D
    · rw [if_pos hP, Finset.filter_true_of_mem (fun _ _ => hP), Nat.card_Ico,
        Finset.card_insert_of_notMem (by simp)]
      ring_nf; omega
    · rw [if_neg hP, Finset.filter_false_of_mem (fun _ _ => hP)]
      simp

end

end Thm16
