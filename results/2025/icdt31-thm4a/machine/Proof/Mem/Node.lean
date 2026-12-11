import Proof.Mem.Basic

namespace Proof.Mem
open Problem

variable (q : Query)

/-- The node with code `i` and bits `F b x`. -/
def nodeOf (I : Instance) (i : ℕ) (F : ℕ → ℕ → Bool) : List Bool :=
  (List.range (C q I)).map (fun p => decide (p < i)) ++
    (List.range ((2 * K q + 3) * m q I)).map (fun p => F (p / m q I) (p % m q I))

theorem length_nodeOf (I : Instance) (i : ℕ) (F : ℕ → ℕ → Bool) :
    (nodeOf q I i F).length = width q I := by
  simp [nodeOf, width]

theorem count_thermo (n i : ℕ) :
    ((List.range n).map (fun p => decide (p < i))).count true = min i n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih]
    by_cases h : n < i
    · simp [h]; omega
    · simp [h]; omega

theorem code_nodeOf (I : Instance) {i : ℕ} (hi : i ≤ C q I) (F : ℕ → ℕ → Bool) :
    code q I (nodeOf q I i F) = i := by
  unfold code nodeOf
  rw [List.take_left' (by simp), count_thermo]
  omega

theorem getD_nodeOf (I : Instance) (i : ℕ) (F : ℕ → ℕ → Bool) {p : ℕ}
    (hp : p < (2 * K q + 3) * m q I) :
    (nodeOf q I i F).getD (C q I + p) false = F (p / m q I) (p % m q I) := by
  unfold nodeOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp [hp]

theorem bit_nodeOf (I : Instance) (i : ℕ) (F : ℕ → ℕ → Bool) {b x : ℕ}
    (hb : b < 2 * K q + 3) (hx : x < m q I) :
    bit q I (nodeOf q I i F) b x = F b x := by
  unfold bit
  have hm : 0 < m q I := by omega
  have hp : b * m q I + x < (2 * K q + 3) * m q I := by
    calc b * m q I + x < b * m q I + m q I := by omega
      _ = (b + 1) * m q I := by ring
      _ ≤ (2 * K q + 3) * m q I := Nat.mul_le_mul_right _ (by omega)
  rw [show C q I + b * m q I + x = C q I + (b * m q I + x) by ring, getD_nodeOf q I i F hp]
  congr 1
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hx]; simp
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]

theorem code_le (I : Instance) (u : List Bool) : code q I u ≤ L q I + 1 := by
  unfold code
  refine (List.count_le_length).trans ?_
  simp only [List.length_take, C]
  omega

theorem overlapOK_iff (I : Instance) (u v : List Bool) :
    overlapOK q I u v = true ↔
      ∀ b x, 1 ≤ b → b ≤ 2 * K q → x < m q I → bit q I v b x = bit q I u (b + 1) x := by
  unfold overlapOK bit
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h b x hb1 hb2 hx
    have hp : (b - 1) * m q I + x < 2 * K q * m q I := by
      calc (b - 1) * m q I + x < (b - 1) * m q I + m q I := by omega
        _ = b * m q I := by
          rcases b with _ | b
          · omega
          · simp; ring
        _ ≤ 2 * K q * m q I := Nat.mul_le_mul_right _ hb2
    have := h _ hp
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at this
    convert this using 2 <;> ring
  · intro h p hp
    have hm : 0 < m q I := by
      rcases Nat.eq_zero_or_pos (m q I) with h0 | h0
      · rw [h0] at hp; simp at hp
      · exact h0
    have hb : p / m q I < 2 * K q := (Nat.div_lt_iff_lt_mul hm).2 hp
    have := h (p / m q I + 1) (p % m q I) (Nat.le_add_left 1 _) hb (Nat.mod_lt _ hm)
    have e1 : C q I + (p / m q I + 1) * m q I + p % m q I = C q I + m q I + p := by
      have := Nat.div_add_mod' p (m q I); rw [Nat.add_mul]; omega
    have e2 : C q I + (p / m q I + 1 + 1) * m q I + p % m q I = C q I + 2 * m q I + p := by
      have := Nat.div_add_mod' p (m q I); rw [Nat.add_mul, Nat.add_mul]; omega
    rw [e1, e2] at this
    exact this

theorem summaryOK_iff (I : Instance) (u v : List Bool) :
    summaryOK q I u v = true ↔ ∀ x, x < m q I →
      ((bit q I u 0 x = true ∨ bit q I u 1 x = true) → bit q I v 0 x = true) ∧
      ((bit q I v (2 * K q + 1) x = true ∨ bit q I v (2 * K q + 2) x = true) →
        bit q I u (2 * K q + 2) x = true) := by
  unfold summaryOK
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true']
  refine forall₂_congr fun x _ => ?_
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h1 with h1 | h1
      · rcases h with h | h <;> simp_all
      · exact h1
    · rcases h2 with h2 | h2
      · rcases h with h | h <;> simp_all
      · exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_cases h : bit q I u 0 x = true ∨ bit q I u 1 x = true
      · exact Or.inr (h1 h)
      · left; push Not at h; simp_all
    · by_cases h : bit q I v (2 * K q + 1) x = true ∨ bit q I v (2 * K q + 2) x = true
      · exact Or.inr (h2 h)
      · left; push Not at h; simp_all

theorem atomBit_iff (I : Instance) (u : List Bool) (b : ℕ) (a : ℕ × List ℕ) :
    atomBit q I u b a = true ↔ a ∈ GA q I ∧ bit q I u b ((GA q I).idxOf a) = true := by
  unfold atomBit m
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.idxOf_lt_length_iff]

theorem getD_GA_idxOf (I : Instance) {a : ℕ × List ℕ} (ha : a ∈ GA q I) :
    (GA q I).getD ((GA q I).idxOf a) (0, []) = a := by
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 ha), List.getElem_idxOf]

theorem idxOf_lt (I : Instance) {a : ℕ × List ℕ} (ha : a ∈ GA q I) :
    (GA q I).idxOf a < m q I := List.idxOf_lt_length_iff.2 ha

theorem findIdx_range (n j0 : ℕ) (p : ℕ → Bool) (hj : j0 < n) (hp : p j0 = true)
    (hlt : ∀ j < j0, p j = false) : (List.range n).findIdx p = j0 := by
  rw [List.findIdx_eq (by simpa using hj)]
  simp only [List.getElem_range]
  exact ⟨hp, fun j hj' => by simp [hlt j hj']⟩

/-- The code of `ℓ`. -/
theorem goalCode_eq (I : Instance) (h1 : I.start ≤ I.time)
    (h2 : I.time ≤ I.start + I.slices.length - 1) :
    goalCode q I = (I.time - I.start).toNat + K q + 1 := by
  unfold goalCode
  rw [findIdx_range _ (I.time - I.start).toNat _ (by omega) (by simp; omega)]
  intro j hj
  simp only [decide_eq_false_iff_not]
  omega

end Proof.Mem
