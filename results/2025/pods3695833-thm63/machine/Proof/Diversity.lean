import Proof.Ball

/-! # The sum-min diversity on prefix-ultrametric word sets (pure combinatorics) -/

namespace ProofDiv
open ProofDist ProofBall

/-- Sum over `x ∈ V` of `4^{-m(x)}`, `m(x)` the longest common prefix of `x` with another
element of `V`. -/
def D (V : Finset (List Bool)) : ℚ≥0 :=
  ∑ x ∈ V, ((4 : ℚ≥0) ^ ((V.erase x).sup (lcpLen x)))⁻¹

/-- The maximal value for `k + 2` points. -/
def Mk : ℕ → ℚ≥0
  | 0 => 2
  | k + 1 => 1 + Mk k / 4

theorem one_lt_Mk (k : ℕ) : 1 < Mk k := by
  cases k with
  | zero => simp [Mk]
  | succ k =>
    simp only [Mk]
    have : 0 < Mk k / 4 := div_pos (zero_lt_one.trans (one_lt_Mk k)) (by norm_num)
    exact lt_add_of_pos_right 1 this

theorem sup_succ {s : Finset (List Bool)} (hs : s.Nonempty) (f : List Bool → ℕ) :
    s.sup (fun y => f y + 1) = s.sup f + 1 := by
  apply le_antisymm
  · exact Finset.sup_le fun y hy => Nat.add_le_add_right (Finset.le_sup (f := f) hy) 1
  · obtain ⟨y, hy, hmax⟩ := Finset.exists_mem_eq_sup s hs f
    rw [hmax]
    exact Finset.le_sup (f := fun y => f y + 1) hy

def g (T : Finset (List Bool)) : ℚ≥0 := if T.card = 1 then 1 else D T / 4

theorem sum_cons_part (b : Bool) (T T' : Finset (List Bool)) :
    ∑ x ∈ T.image (List.cons b),
      ((4 : ℚ≥0) ^ (((T.image (List.cons b) ∪ T'.image (List.cons (!b))).erase x).sup
        (lcpLen x)))⁻¹ = g T := by
  rw [Finset.sum_image (fun x _ y _ h => List.cons_injective h)]
  have hx : ∀ x ∈ T, ((T.image (List.cons b) ∪ T'.image (List.cons (!b))).erase (b :: x)).sup
      (lcpLen (b :: x)) = (T.erase x).sup (fun y => lcpLen x y + 1) := by
    intro x hx
    rw [Finset.erase_union_distrib, Finset.sup_union]
    have h2 : ((T'.image (List.cons (!b))).erase (b :: x)).sup (lcpLen (b :: x)) = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply Finset.sup_le
      intro y hy
      obtain ⟨y', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase hy)
      cases b <;> simp [lcpLen]
    rw [h2, max_eq_left (Nat.zero_le _), ← Finset.image_erase (fun x y h => List.cons_injective h),
      Finset.sup_image]
    congr 1
    funext y; simp [lcpLen]
  rw [Finset.sum_congr rfl fun x hxT => by rw [hx x hxT]]
  unfold g
  split_ifs with hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    simp
  · unfold D
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x hxT => ?_
    have hne : (T.erase x).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hxT]
      have := Finset.card_pos.2 ⟨x, hxT⟩
      omega
    rw [sup_succ hne, pow_succ, mul_inv, div_eq_mul_inv]

/-- The split formula. -/
theorem D_split (T0 T1 : Finset (List Bool)) :
    D (T0.image (List.cons false) ∪ T1.image (List.cons true)) = g T0 + g T1 := by
  have hdisj : Disjoint (T0.image (List.cons false)) (T1.image (List.cons true)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hx'
    simp at hb
  unfold D
  rw [Finset.sum_union hdisj]
  congr 1
  · exact sum_cons_part false T0 T1
  · have := sum_cons_part true T1 T0
    rw [Finset.union_comm] at this
    exact this

/-- The tails of the words of `V` starting with `b`. -/
noncomputable def Tb (V : Finset (List Bool)) (b : Bool) : Finset (List Bool) :=
  (V.filter (fun x => x.head? = some b)).image List.tail

theorem mem_Tb {V : Finset (List Bool)} {b : Bool} {y : List Bool} :
    y ∈ Tb V b ↔ b :: y ∈ V := by
  simp only [Tb, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨z, ⟨hz, hh⟩, rfl⟩
    cases z with
    | nil => simp at hh
    | cons c z => simp at hh; subst hh; simpa using hz
  · intro h; exact ⟨b :: y, ⟨h, rfl⟩, rfl⟩

theorem decomp (V : Finset (List Bool)) (hV : ∀ x ∈ V, x ≠ []) :
    V = (Tb V false).image (List.cons false) ∪ (Tb V true).image (List.cons true) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_image, mem_Tb]
  constructor
  · intro hx
    cases x with
    | nil => exact absurd rfl (hV _ hx)
    | cons c x =>
      cases c
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr ⟨x, hx, rfl⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;> exact hy

theorem card_decomp (V : Finset (List Bool)) (hV : ∀ x ∈ V, x ≠ []) :
    V.card = (Tb V false).card + (Tb V true).card := by
  conv_lhs => rw [decomp V hV]
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ List.cons_injective,
    Finset.card_image_of_injective _ List.cons_injective]
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hx'
  simp at hb

theorem D_split' (V : Finset (List Bool)) (hV : ∀ x ∈ V, x ≠ []) :
    D V = g (Tb V false) + g (Tb V true) := by
  conv_lhs => rw [decomp V hV]
  exact D_split _ _

theorem D_le_card (V : Finset (List Bool)) : D V ≤ V.card := by
  unfold D
  calc ∑ x ∈ V, ((4 : ℚ≥0) ^ ((V.erase x).sup (lcpLen x)))⁻¹ ≤ ∑ _x ∈ V, (1 : ℚ≥0) :=
        Finset.sum_le_sum fun x _ => inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    _ = V.card := by simp

theorem D_le_two (L : ℕ) (V : Finset (List Bool)) (hV : ∀ x ∈ V, x.length = L) : D V ≤ 2 := by
  induction L generalizing V with
  | zero =>
    have hc : V.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [List.length_eq_zero_iff.1 (hV a ha), List.length_eq_zero_iff.1 (hV b hb)]
    exact (D_le_card V).trans (by exact_mod_cast hc.trans (by norm_num))
  | succ L ih =>
    have hne : ∀ x ∈ V, x ≠ [] := fun x hx h => by simpa [h] using hV x hx
    rw [D_split' V hne]
    have hg : ∀ b, g (Tb V b) ≤ 1 := by
      intro b
      unfold g
      split_ifs
      · exact le_rfl
      · have := ih (Tb V b) (fun y hy => by have := hV _ (mem_Tb.1 hy); simpa using this)
        calc D (Tb V b) / 4 ≤ 2 / 4 := by gcongr
          _ ≤ 1 := by norm_num
    calc g (Tb V false) + g (Tb V true) ≤ 1 + 1 := add_le_add (hg false) (hg true)
      _ = 2 := by norm_num

theorem g_empty : g ∅ = 0 := by simp [g, D]

theorem D_lt (N : ℕ) (V : Finset (List Bool))
    (hV : ∀ x ∈ V, ∃ γ : List Bool, γ.length = N ∧ x = γ ++ [false]) (hc : N + 2 ≤ V.card) :
    D V < Mk (V.card - 2) := by
  induction N generalizing V with
  | zero =>
    exfalso
    have : V.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      obtain ⟨γ, hγ, rfl⟩ := hV a ha
      obtain ⟨γ', hγ', rfl⟩ := hV b hb
      rw [List.length_eq_zero_iff.1 hγ, List.length_eq_zero_iff.1 hγ']
    omega
  | succ N ih =>
    have hne : ∀ x ∈ V, x ≠ [] := fun x hx h => by
      obtain ⟨γ, -, rfl⟩ := hV x hx; simp at h
    have hT : ∀ b, ∀ y ∈ Tb V b, ∃ γ : List Bool, γ.length = N ∧ y = γ ++ [false] := by
      intro b y hy
      obtain ⟨γ, hγ, he⟩ := hV _ (mem_Tb.1 hy)
      cases γ with
      | nil => simp at hγ
      | cons c γ =>
        simp only [List.cons_append, List.cons.injEq] at he
        exact ⟨γ, by simpa using hγ, he.2⟩
    have hlen : ∀ b, ∀ y ∈ Tb V b, y.length = N + 1 := by
      intro b y hy
      obtain ⟨γ, hγ, rfl⟩ := hT b y hy
      simp [hγ]
    have hcard := card_decomp V hne
    rw [D_split' V hne]
    set c0 := (Tb V false).card
    set c1 := (Tb V true).card
    have hMk : Mk (V.card - 2) = 1 + Mk (V.card - 3) / 4 := by
      rw [show V.card - 2 = (V.card - 3) + 1 by omega]; rfl
    have hle1 : ∀ b, 2 ≤ (Tb V b).card → g (Tb V b) ≤ 1 / 2 := by
      intro b hb
      unfold g
      rw [if_neg (by omega)]
      have := D_le_two (N + 1) (Tb V b) (hlen b)
      calc D (Tb V b) / 4 ≤ 2 / 4 := by gcongr
        _ = 1 / 2 := by norm_num
    have hone := one_lt_Mk (V.card - 2)
    -- the case where one side has a single element
    have hsingle : ∀ b, (Tb V b).card = 1 → V.card = 1 + (Tb V (!b)).card →
        g (Tb V b) + g (Tb V (!b)) < Mk (V.card - 2) := by
      intro b hb hcb
      have hc' : N + 2 ≤ (Tb V (!b)).card := by omega
      have := ih (Tb V (!b)) (hT (!b)) hc'
      unfold g
      rw [if_pos hb, if_neg (by omega), hMk]
      rw [show V.card - 3 = (Tb V (!b)).card - 2 by omega]
      gcongr
    rcases Nat.lt_or_ge c0 2 with h0 | h0 <;> rcases Nat.lt_or_ge c1 2 with h1 | h1
    · omega
    · rcases (show c0 = 0 ∨ c0 = 1 by omega) with h | h
      · have : Tb V false = ∅ := Finset.card_eq_zero.1 h
        rw [this, g_empty, zero_add]
        exact (hle1 true h1).trans_lt (lt_trans (by norm_num) hone)
      · exact hsingle false h (by simp only [Bool.not_false]; omega)
    · rcases (show c1 = 0 ∨ c1 = 1 by omega) with h | h
      · have : Tb V true = ∅ := Finset.card_eq_zero.1 h
        rw [this, g_empty, add_zero]
        exact (hle1 false h0).trans_lt (lt_trans (by norm_num) hone)
      · rw [add_comm]; exact hsingle true h (by simp only [Bool.not_true]; omega)
    · calc g (Tb V false) + g (Tb V true) ≤ 1 / 2 + 1 / 2 :=
            add_le_add (hle1 false h0) (hle1 true h1)
        _ = 1 := by norm_num
        _ < Mk (V.card - 2) := hone

/-- The caterpillar for a model `α`: `α ++ [true]`, `α ++ [false]`, and `α` with one flipped
bit followed by `false`. -/
noncomputable def Cat : List Bool → Finset (List Bool)
  | [] => ({[]} : Finset (List Bool)).image (List.cons false) ∪
      ({[]} : Finset (List Bool)).image (List.cons true)
  | a :: α => if a then ({α ++ [false]} : Finset (List Bool)).image (List.cons false) ∪
        (Cat α).image (List.cons true)
      else (Cat α).image (List.cons false) ∪
        ({α ++ [false]} : Finset (List Bool)).image (List.cons true)

theorem card_Cat (α : List Bool) : (Cat α).card = α.length + 2 := by
  have hdisj : ∀ (A B : Finset (List Bool)),
      Disjoint (A.image (List.cons false)) (B.image (List.cons true)) := by
    intro A B
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hx'
    simp at hb
  induction α with
  | nil =>
    simp only [Cat]
    rw [Finset.card_union_of_disjoint (hdisj _ _)]
    simp
  | cons a α ih =>
    cases a <;> simp only [Cat, Bool.false_eq_true, if_false, if_true] <;>
      rw [Finset.card_union_of_disjoint (hdisj _ _),
        Finset.card_image_of_injective _ List.cons_injective,
        Finset.card_image_of_injective _ List.cons_injective, ih] <;> simp <;> omega

theorem D_Cat (α : List Bool) : D (Cat α) = Mk α.length := by
  induction α with
  | nil => simp only [Cat]; rw [D_split]; simp [g, Mk]; norm_num
  | cons a α ih =>
    have hc : (Cat α).card ≠ 1 := by rw [card_Cat]; omega
    cases a <;> simp only [Cat, Bool.false_eq_true, if_false, if_true] <;> rw [D_split] <;>
      simp [g, hc, ih, Mk, add_comm]

theorem mem_Cat (α : List Bool) (x : List Bool) (hx : x ∈ Cat α) :
    x = α ++ [true] ∨ ∃ γ : List Bool, γ.length = α.length ∧ x = γ ++ [false] := by
  induction α generalizing x with
  | nil =>
    simp only [Cat, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hx
    rcases hx with ⟨y, rfl, rfl⟩ | ⟨y, rfl, rfl⟩
    · exact Or.inr ⟨[], rfl, rfl⟩
    · exact Or.inl rfl
  | cons a α ih =>
    cases a <;> simp only [Cat, Bool.false_eq_true, if_false, if_true, Finset.mem_union,
      Finset.mem_image, Finset.mem_singleton] at hx
    · rcases hx with ⟨y, hy, rfl⟩ | ⟨y, rfl, rfl⟩
      · rcases ih y hy with rfl | ⟨γ, hγ, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨false :: γ, by simp [hγ], rfl⟩
      · exact Or.inr ⟨true :: α, rfl, rfl⟩
    · rcases hx with ⟨y, rfl, rfl⟩ | ⟨y, hy, rfl⟩
      · exact Or.inr ⟨false :: α, rfl, rfl⟩
      · rcases ih y hy with rfl | ⟨γ, hγ, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨true :: γ, by simp [hγ], rfl⟩

end ProofDiv
