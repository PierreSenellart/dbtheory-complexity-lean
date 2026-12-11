import Proof.Tiling.Defs

/-!
# Letters of the honest word, by position
-/

set_option linter.unusedSectionVars false

namespace ProofTiling

open ProofRegex ProofLang RegularExpression

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

theorem getElem?_flatMap_uniform {α β : Type*} (f : α → List β) (R : ℕ) (hR : 0 < R) :
    ∀ (l : List α), (∀ a ∈ l, (f a).length = R) → ∀ q,
      (l.flatMap f)[q]? = (l[q / R]?).bind (fun a => (f a)[q % R]?)
  | [], _, q => by simp
  | a :: l, h, q => by
    rw [List.flatMap_cons]
    have ha := h a (by simp)
    by_cases hq : q < R
    · rw [List.getElem?_append_left (by omega)]
      simp [Nat.div_eq_of_lt hq, Nat.mod_eq_of_lt hq]
    · rw [List.getElem?_append_right (by omega), ha,
        getElem?_flatMap_uniform f R hR l (fun b hb => h b (by simp [hb])) (q - R)]
      have h1 : q / R = (q - R) / R + 1 := Nat.div_eq_sub_div hR (by omega)
      have h2 : q % R = (q - R) % R := Nat.mod_eq_sub_mod (by omega)
      simp [h1, h2]

/-- Length of a cell. -/
abbrev cL (m : ℕ) : ℕ := m + 1
/-- Length of a row with its separator. -/
abbrev rL (m : ℕ) : ℕ := 2 ^ m * (m + 1) + 1

theorem rowW_hrow (m : ℕ) (ρ : ℕ → Γ) :
    rowW (hrow m ρ) = (List.range (2 ^ m)).flatMap (fun a => cellW (ρ a, addrW m a)) := by
  simp [rowW, hrow, List.flatMap_map]

theorem length_cellW (m a : ℕ) (σ : Γ) : (cellW (σ, addrW m a)).length = m + 1 := by
  simp [cellW]

theorem length_rowW_hrow (m : ℕ) (ρ : ℕ → Γ) : (rowW (hrow m ρ)).length = 2 ^ m * (m + 1) := by
  rw [rowW_hrow, List.length_flatMap]
  simp [length_cellW, List.sum_replicate]

/-- The letter at position `p` of the honest word. -/
noncomputable def letterAt (m : ℕ) (r : ℕ → ℕ → Γ) (p : ℕ) : ℕ :=
  if p = 0 then LS else
    if (p - 1) % rL m < 2 ^ m * (m + 1) then
      (if (p - 1) % rL m % (m + 1) = 0 then code (r ((p - 1) / rL m) ((p - 1) % rL m / (m + 1)))
       else bitL (((p - 1) % rL m / (m + 1)).testBit ((p - 1) % rL m % (m + 1) - 1)))
    else LH

theorem getElem?_rowW_hrow (m : ℕ) (ρ : ℕ → Γ) (e : ℕ) (he : e < 2 ^ m * (m + 1)) :
    (rowW (hrow m ρ))[e]? =
      some (if e % (m + 1) = 0 then code (ρ (e / (m + 1)))
        else bitL ((e / (m + 1)).testBit (e % (m + 1) - 1))) := by
  rw [rowW_hrow, getElem?_flatMap_uniform _ (m + 1) (by omega) _ (fun a _ => length_cellW m a _)]
  have h1 : e / (m + 1) < 2 ^ m := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; exact he
  rw [List.getElem?_range h1]
  simp only [Option.bind_some, cellW]
  have h2 : e % (m + 1) < m + 1 := Nat.mod_lt _ (by omega)
  split_ifs with h
  · rw [h]; rfl
  · obtain ⟨o, ho⟩ : ∃ o, e % (m + 1) = o + 1 := ⟨e % (m + 1) - 1, by omega⟩
    rw [ho]
    simp only [List.getElem?_cons_succ, Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem (by simp; omega)]
    simp

theorem length_honest (m T : ℕ) (r : ℕ → ℕ → Γ) :
    (honest m T r).length = 1 + (T + 1) * rL m := by
  simp only [honest, List.length_cons, List.length_flatMap, List.length_append,
    length_rowW_hrow, List.length_singleton]
  simp [List.sum_replicate]
  ring

theorem rL_pos (m : ℕ) : 0 < rL m := Nat.succ_pos _

theorem honest_getElem? (m T : ℕ) (r : ℕ → ℕ → Γ) (p : ℕ) (hp : p < 1 + (T + 1) * rL m) :
    (honest m T r)[p]? = some (letterAt m r p) := by
  unfold honest
  rcases p with _ | q
  · simp [letterAt]
  · rw [List.getElem?_cons_succ,
      getElem?_flatMap_uniform _ (rL m) (rL_pos m) _ (fun t _ => by
        simp [length_rowW_hrow])]
    have hq : q / rL m < T + 1 := by
      rw [Nat.div_lt_iff_lt_mul (rL_pos m)]; linarith
    rw [List.getElem?_range hq]
    simp only [Option.bind_some, letterAt, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    have he : q % rL m < rL m := Nat.mod_lt _ (rL_pos m)
    by_cases h1 : q % rL m < 2 ^ m * (m + 1)
    · rw [if_pos h1, List.getElem?_append_left (by rw [length_rowW_hrow]; exact h1),
        getElem?_rowW_hrow m _ _ h1]
    · rw [if_neg h1, List.getElem?_append_right (by rw [length_rowW_hrow]; omega),
        length_rowW_hrow]
      have hR : rL m = 2 ^ m * (m + 1) + 1 := rfl
      have : q % rL m - 2 ^ m * (m + 1) = 0 := by omega
      rw [this]
      rfl

/-- Letters of an infix of the honest word. -/
theorem letterAt_of_infix {m T : ℕ} {r : ℕ → ℕ → Γ} {v₁ x v₂ : List ℕ}
    (h : v₁ ++ x ++ v₂ = honest m T r) (j : ℕ) (hj : j < x.length) :
    v₁.length + j < 1 + (T + 1) * rL m ∧ letterAt m r (v₁.length + j) = x[j] := by
  have hlen : v₁.length + j < (honest m T r).length := by
    rw [← h]; simp; omega
  rw [length_honest] at hlen
  refine ⟨hlen, ?_⟩
  have h1 := honest_getElem? m T r _ hlen
  rw [← h, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)] at h1
  simp only [Nat.add_sub_cancel_left] at h1
  rw [List.getElem?_eq_getElem hj] at h1
  exact (Option.some.inj h1).symm

/-! ### Arithmetic of positions -/

theorem divmod_unique {R t t' x y : ℕ} (h : t * R + x = t' * R + y) (hx : x < R) (hy : y < R) :
    t = t' ∧ x = y := by
  have hR : 0 < R := by omega
  have e1 : (t * R + x) / R = t := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hx]; simp
  have e2 : (t' * R + y) / R = t' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hy]; simp
  have : t = t' := by rw [← e1, ← e2, h]
  subst this
  exact ⟨rfl, by omega⟩

theorem le_of_mul_add_lt {R t t' x y : ℕ} (h : t * R + x < t' * R + y) (hy : y < R) : t ≤ t' := by
  by_contra hc
  push Not at hc
  have : (t' + 1) * R ≤ t * R := Nat.mul_le_mul_right _ hc
  rw [Nat.add_mul, one_mul] at this
  omega

theorem lt_mul_add {R t t' x : ℕ} (h : t < t') (hx : x < R) : t * R + x < t' * R := by
  have : (t + 1) * R ≤ t' * R := Nat.mul_le_mul_right _ h
  rw [Nat.add_mul, one_mul] at this
  omega

section Facts

variable {m T : ℕ} {r : ℕ → ℕ → Γ}

theorem cell_lt_row {a : ℕ} (ha : a < 2 ^ m) : a * (m + 1) < 2 ^ m * (m + 1) :=
  Nat.mul_lt_mul_of_pos_right ha (by omega)

/-- A tile letter is at the start of a cell. -/
theorem tile_pos {p : ℕ} (h6 : 6 ≤ letterAt m r p) :
    ∃ t a, a < 2 ^ m ∧ p = 1 + t * rL m + a * (m + 1) ∧ letterAt m r p = code (r t a) := by
  unfold letterAt at h6 ⊢
  have hp : p ≠ 0 := by intro hp; simp [hp, LS] at h6
  simp only [hp, ite_false] at h6 ⊢
  split_ifs at h6 ⊢ with h1 h2
  · refine ⟨(p - 1) / rL m, (p - 1) % rL m / (m + 1), ?_, ?_, rfl⟩
    · rw [Nat.div_lt_iff_lt_mul (by omega)]; exact h1
    · have e1 := Nat.div_add_mod (p - 1) (rL m)
      have e2 := Nat.div_add_mod ((p - 1) % rL m) (m + 1)
      rw [h2] at e2
      have : (p - 1) % rL m / (m + 1) * (m + 1) = (m + 1) * ((p - 1) % rL m / (m + 1)) :=
        Nat.mul_comm _ _
      rw [Nat.mul_comm ((p - 1) / rL m)]
      omega
  · exact absurd h6 (by have := bitL_lt (((p - 1) % rL m / (m + 1)).testBit
      ((p - 1) % rL m % (m + 1) - 1)); omega)
  · simp [LH] at h6

theorem letterAt_cell {t a : ℕ} (ha : a < 2 ^ m) :
    letterAt m r (1 + t * rL m + a * (m + 1)) = code (r t a) := by
  have hR : rL m = 2 ^ m * (m + 1) + 1 := rfl
  have hl := cell_lt_row (m := m) ha
  have e : (1 + t * rL m + a * (m + 1) - 1) = t * rL m + a * (m + 1) := by omega
  have h1 : (t * rL m + a * (m + 1)) % rL m = a * (m + 1) := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have h2 : (t * rL m + a * (m + 1)) / rL m = t := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]; simp
  unfold letterAt
  simp only [show 1 + t * rL m + a * (m + 1) ≠ 0 by omega, ite_false, e, h1, h2,
    Nat.mul_mod_left, ite_true, hl]
  rw [Nat.mul_div_cancel _ (by omega)]

theorem letterAt_bit {t a o : ℕ} (ha : a < 2 ^ m) (ho : o < m) :
    letterAt m r (1 + t * rL m + a * (m + 1) + 1 + o) = bitL (a.testBit o) := by
  have hR : rL m = 2 ^ m * (m + 1) + 1 := rfl
  have hl := cell_lt_row (m := m) ha
  have e : (1 + t * rL m + a * (m + 1) + 1 + o - 1) = t * rL m + (a * (m + 1) + (o + 1)) := by
    omega
  have hlt : a * (m + 1) + (o + 1) < 2 ^ m * (m + 1) := by
    have : (a + 1) * (m + 1) ≤ 2 ^ m * (m + 1) := Nat.mul_le_mul_right _ ha
    rw [Nat.add_mul, one_mul] at this; omega
  have h1 : (t * rL m + (a * (m + 1) + (o + 1))) % rL m = a * (m + 1) + (o + 1) := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have h3 : (a * (m + 1) + (o + 1)) % (m + 1) = o + 1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have h4 : (a * (m + 1) + (o + 1)) / (m + 1) = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]; simp
  unfold letterAt
  simp only [show 1 + t * rL m + a * (m + 1) + 1 + o ≠ 0 by omega, ite_false, e, h1, hlt,
    ite_true, h3, h4, Nat.add_one_ne_zero, Nat.add_sub_cancel]

theorem letterAt_sep (t : ℕ) : letterAt m r (1 + t * rL m + 2 ^ m * (m + 1)) = LH := by
  have hR : rL m = 2 ^ m * (m + 1) + 1 := rfl
  have e : (1 + t * rL m + 2 ^ m * (m + 1) - 1) = t * rL m + 2 ^ m * (m + 1) := by omega
  have h1 : (t * rL m + 2 ^ m * (m + 1)) % rL m = 2 ^ m * (m + 1) := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  unfold letterAt
  simp only [show 1 + t * rL m + 2 ^ m * (m + 1) ≠ 0 by omega, ite_false, e, h1, lt_irrefl]

theorem sep_pos {p : ℕ} (h : letterAt m r p = LH) : ∃ t, p = 1 + t * rL m + 2 ^ m * (m + 1) := by
  unfold letterAt at h
  have hp : p ≠ 0 := by intro hp; simp [hp, LS, LH] at h
  simp only [hp, ite_false] at h
  split_ifs at h with h1 h2
  · have := six_le_code (r ((p - 1) / rL m) ((p - 1) % rL m / (m + 1))); simp [LH] at h; omega
  · have := bitL_lt (((p - 1) % rL m / (m + 1)).testBit ((p - 1) % rL m % (m + 1) - 1))
    simp [LH] at h; omega
  · refine ⟨(p - 1) / rL m, ?_⟩
    have e1 := Nat.div_add_mod (p - 1) (rL m)
    have e2 : (p - 1) % rL m < rL m := Nat.mod_lt _ (rL_pos m)
    have hR : rL m = 2 ^ m * (m + 1) + 1 := rfl
    rw [Nat.mul_comm ((p - 1) / rL m)]
    omega

theorem start_pos {p : ℕ} (h : letterAt m r p = LS) : p = 0 := by
  unfold letterAt at h
  by_contra hp
  simp only [hp, ite_false] at h
  split_ifs at h with h1 h2
  · have := six_le_code (r ((p - 1) / rL m) ((p - 1) % rL m / (m + 1))); simp [LS] at h; omega
  · have := bitL_lt (((p - 1) % rL m / (m + 1)).testBit ((p - 1) % rL m % (m + 1) - 1))
    simp [LS] at h; omega
  · simp [LH, LS] at h

end Facts

end ProofTiling
