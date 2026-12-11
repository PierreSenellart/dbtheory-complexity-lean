import Proof.Construction

/-!
# Well-formed encoded words

A sequence of `T + 1` encoded configurations (contents of the `S = 2 ^ N` cells and headers)
determines the word `▷ C₀ H₀ ⋯ C_T H_T`, given here by an explicit formula for its letters.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PartB

open Turing Chains Ltr

variable {k : ℕ} {Q : Type}

/-- A sequence of encoded configurations. -/
structure Enc (k : ℕ) (Q : Type) where
  T : ℕ
  cont : ℕ → ℕ → Content k
  hdr : ℕ → Hdr k Q

section Pos

variable (N : ℕ)

/-- Number of cells. -/
def S : ℕ := 2 ^ N

/-- Length of an encoded configuration, header included. -/
def ℓ : ℕ := S N * (N + 1) + 1

/-- Position of the content of cell `v` at time `t`. -/
def cpos (t v : ℕ) : ℕ := t * ℓ N + 1 + v * (N + 1)

/-- Position of the header at time `t`. -/
def hpos (t : ℕ) : ℕ := (t + 1) * ℓ N

theorem S_pos : 0 < S N := Nat.two_pow_pos N

theorem ℓ_pos : 0 < ℓ N := by unfold ℓ; omega

theorem hpos_eq (t : ℕ) : hpos N t = t * ℓ N + 1 + S N * (N + 1) := by
  unfold hpos ℓ; ring

theorem cpos_succ_le (t v : ℕ) (hv : v < S N) : cpos N t v + N + 1 ≤ hpos N t := by
  rw [hpos_eq]; unfold cpos
  have : (v + 1) * (N + 1) ≤ S N * (N + 1) := Nat.mul_le_mul_right _ hv
  nlinarith

/-- The letter at position `i` of the encoded word. -/
def wfSym (E : Enc k Q) (i : ℕ) : Ltr k Q :=
  if i = 0 then .start else
  if (i - 1) % ℓ N = S N * (N + 1) then .header (E.hdr ((i - 1) / ℓ N))
  else if (i - 1) % ℓ N % (N + 1) = 0 then
    .content (E.cont ((i - 1) / ℓ N) ((i - 1) % ℓ N / (N + 1)))
  else .bit (((i - 1) % ℓ N / (N + 1)).testBit ((i - 1) % ℓ N % (N + 1) - 1))

/-- Length of the encoded word. -/
def wfLen (E : Enc k Q) : ℕ := 1 + (E.T + 1) * ℓ N

/-- The encoded word. -/
def wfWord (E : Enc k Q) : List (Ltr k Q) := (List.range (wfLen N E)).map (wfSym N E)

@[simp] theorem length_wfWord (E : Enc k Q) : (wfWord N E).length = wfLen N E := by
  simp [wfWord]

theorem getElem_wfWord (E : Enc k Q) (i : ℕ) (h : i < (wfWord N E).length) :
    (wfWord N E)[i] = wfSym N E i := by
  simp [wfWord]

theorem getElem?_wfWord (E : Enc k Q) (i : ℕ) (h : i < wfLen N E) :
    (wfWord N E)[i]? = some (wfSym N E i) := by
  simp [wfWord, h]

/-- Decomposition of `t * ℓ + r` with `r < ℓ`. -/
theorem divmod_ℓ {t r : ℕ} (hr : r < ℓ N) : (t * ℓ N + r) / ℓ N = t ∧ (t * ℓ N + r) % ℓ N = r := by
  have hℓ := ℓ_pos N
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hℓ, Nat.div_eq_of_lt hr, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem divmod_N {v o : ℕ} (ho : o < N + 1) : (v * (N + 1) + o) / (N + 1) = v ∧
    (v * (N + 1) + o) % (N + 1) = o := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ho, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ho]

theorem wfSym_zero (E : Enc k Q) : wfSym N E 0 = .start := by simp [wfSym]

theorem wfSym_hpos (E : Enc k Q) (t : ℕ) : wfSym N E (hpos N t) = .header (E.hdr t) := by
  have h1 : hpos N t ≠ 0 := by unfold hpos; have := ℓ_pos N; positivity
  have h2 : hpos N t - 1 = t * ℓ N + S N * (N + 1) := by rw [hpos_eq]; omega
  have h3 : S N * (N + 1) < ℓ N := by unfold ℓ; omega
  obtain ⟨hd, hm⟩ := divmod_ℓ N (t := t) h3
  simp only [wfSym, h1, ite_false, h2, hd, hm, ite_true]

theorem wfSym_cpos (E : Enc k Q) (t v : ℕ) (hv : v < S N) :
    wfSym N E (cpos N t v) = .content (E.cont t v) := by
  have h2 : cpos N t v - 1 = t * ℓ N + (v * (N + 1) + 0) := by unfold cpos; omega
  have h3 : v * (N + 1) + 0 < S N * (N + 1) := by
    have := Nat.mul_lt_mul_of_pos_right hv (show 0 < N + 1 by omega); omega
  have h3' : v * (N + 1) + 0 < ℓ N := by unfold ℓ; omega
  obtain ⟨hd, hm⟩ := divmod_ℓ N (t := t) h3'
  obtain ⟨hd', hm'⟩ := divmod_N N (v := v) (o := 0) (by omega)
  have h1 : cpos N t v ≠ 0 := by unfold cpos; omega
  simp only [wfSym, h1, ite_false, h2, hd, hm, hd', hm', ite_true, show v * (N + 1) + 0 ≠
    S N * (N + 1) by omega]

theorem wfSym_bpos (E : Enc k Q) (t v o : ℕ) (hv : v < S N) (ho : o < N) :
    wfSym N E (cpos N t v + 1 + o) = .bit (v.testBit o) := by
  have h2 : cpos N t v + 1 + o - 1 = t * ℓ N + (v * (N + 1) + (o + 1)) := by unfold cpos; omega
  have h3 : v * (N + 1) + (o + 1) < S N * (N + 1) := by
    have : (v + 1) * (N + 1) ≤ S N * (N + 1) := Nat.mul_le_mul_right _ hv
    nlinarith
  have h3' : v * (N + 1) + (o + 1) < ℓ N := by unfold ℓ; omega
  obtain ⟨hd, hm⟩ := divmod_ℓ N (t := t) h3'
  obtain ⟨hd', hm'⟩ := divmod_N N (v := v) (o := o + 1) (by omega)
  have h1 : cpos N t v + 1 + o ≠ 0 := by omega
  simp only [wfSym, h1, ite_false, h2, hd, hm, hd', hm', show v * (N + 1) + (o + 1) ≠
    S N * (N + 1) by omega, show o + 1 ≠ 0 by omega, Nat.add_sub_cancel]

/-- Classification of positions. -/
theorem pos_cases (i : ℕ) :
    i = 0 ∨ (∃ t, i = hpos N t) ∨ (∃ t v, v < S N ∧ i = cpos N t v) ∨
      (∃ t v o, v < S N ∧ o < N ∧ i = cpos N t v + 1 + o) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact Or.inl rfl
  right
  have hℓ := ℓ_pos N
  obtain ⟨t, r, hr, hi'⟩ : ∃ t r, r < ℓ N ∧ i = t * ℓ N + 1 + r :=
    ⟨(i - 1) / ℓ N, (i - 1) % ℓ N, Nat.mod_lt _ hℓ, by
      have := Nat.div_add_mod (i - 1) (ℓ N); rw [Nat.mul_comm] at this; omega⟩
  by_cases hrS : r = S N * (N + 1)
  · left
    refine ⟨t, ?_⟩
    rw [hpos_eq, hi', hrS]
  · right
    have hr' : r < S N * (N + 1) := by unfold ℓ at hr; omega
    obtain ⟨v, o, ho, hro⟩ : ∃ v o, o < N + 1 ∧ r = v * (N + 1) + o :=
      ⟨r / (N + 1), r % (N + 1), Nat.mod_lt _ (by omega), by
        have := Nat.div_add_mod r (N + 1); rw [Nat.mul_comm] at this; omega⟩
    have hv : v < S N := by
      by_contra hc
      push Not at hc
      have : S N * (N + 1) ≤ v * (N + 1) := Nat.mul_le_mul_right _ hc
      omega
    rcases Nat.eq_zero_or_pos o with ho0 | ho0
    · left
      exact ⟨t, v, hv, by unfold cpos; omega⟩
    · right
      exact ⟨t, v, o - 1, hv, by omega, by unfold cpos; omega⟩

theorem hpos_ne_cpos {t t' v : ℕ} (hv : v < S N) : hpos N t ≠ cpos N t' v := by
  intro h
  have e1 := wfSym_hpos N (⟨0, fun _ _ => fun _ => (none, false), fun _ => ⟨none, 0, .empty,
    fun _ => none⟩⟩ : Enc 0 Unit) t
  have e2 := wfSym_cpos N (⟨0, fun _ _ => fun _ => (none, false), fun _ => ⟨none, 0, .empty,
    fun _ => none⟩⟩ : Enc 0 Unit) t' v hv
  rw [h, e2] at e1
  cases e1

end Pos

end PartB
