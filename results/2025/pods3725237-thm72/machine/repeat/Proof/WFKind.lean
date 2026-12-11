import Proof.WF
import Proof.Match
import Proof.Bits

/-!
# Kinds of letters in well-formed words, and navigation
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PartB

open Turing Chains Ltr

variable {k : ℕ} {Q : Type}

section Kind

variable (N : ℕ)

theorem cpos_inj {t t' v v' : ℕ} (hv : v < S N) (hv' : v' < S N)
    (h : cpos N t v = cpos N t' v') : t = t' ∧ v = v' := by
  have h1 : v * (N + 1) < ℓ N := by
    have := Nat.mul_lt_mul_of_pos_right hv (show 0 < N + 1 by omega); unfold ℓ; omega
  have h1' : v' * (N + 1) < ℓ N := by
    have := Nat.mul_lt_mul_of_pos_right hv' (show 0 < N + 1 by omega); unfold ℓ; omega
  unfold cpos at h
  have e : t * ℓ N + v * (N + 1) = t' * ℓ N + v' * (N + 1) := by omega
  obtain ⟨rfl, e2⟩ := Chains.block_eq h1 h1' e
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (by omega) e2⟩

theorem hpos_inj {t t' : ℕ} (h : hpos N t = hpos N t') : t = t' := by
  unfold hpos at h
  have := Nat.eq_of_mul_eq_mul_right (ℓ_pos N) h
  omega

theorem bpos_inj {t t' v v' o o' : ℕ} (hv : v < S N) (hv' : v' < S N) (ho : o < N) (ho' : o' < N)
    (h : cpos N t v + 1 + o = cpos N t' v' + 1 + o') : t = t' ∧ v = v' ∧ o = o' := by
  have h1 : v * (N + 1) + (o + 1) < ℓ N := by
    have : (v + 1) * (N + 1) ≤ S N * (N + 1) := Nat.mul_le_mul_right _ hv
    unfold ℓ; nlinarith
  have h1' : v' * (N + 1) + (o' + 1) < ℓ N := by
    have : (v' + 1) * (N + 1) ≤ S N * (N + 1) := Nat.mul_le_mul_right _ hv'
    unfold ℓ; nlinarith
  unfold cpos at h
  have e : t * ℓ N + (v * (N + 1) + (o + 1)) = t' * ℓ N + (v' * (N + 1) + (o' + 1)) := by omega
  obtain ⟨rfl, e2⟩ := Chains.block_eq h1 h1' e
  have e3 : (v * (N + 1) + (o + 1)) / (N + 1) = (v' * (N + 1) + (o' + 1)) / (N + 1) := by rw [e2]
  rw [(divmod_N N (by omega)).1, (divmod_N N (by omega)).1] at e3
  subst e3
  exact ⟨rfl, rfl, by omega⟩

/-- The four kinds of positions, with their letters. -/
theorem wfSym_kind (E : Enc k Q) (i : ℕ) :
    (i = 0 ∧ wfSym N E i = .start) ∨
    (∃ t, i = hpos N t ∧ wfSym N E i = .header (E.hdr t)) ∨
    (∃ t v, v < S N ∧ i = cpos N t v ∧ wfSym N E i = .content (E.cont t v)) ∨
    (∃ t v o, v < S N ∧ o < N ∧ i = cpos N t v + 1 + o ∧ wfSym N E i = .bit (v.testBit o)) := by
  rcases pos_cases N i with rfl | ⟨t, rfl⟩ | ⟨t, v, hv, rfl⟩ | ⟨t, v, o, hv, ho, rfl⟩
  · exact Or.inl ⟨rfl, wfSym_zero N E⟩
  · exact Or.inr (Or.inl ⟨t, rfl, wfSym_hpos N E t⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨t, v, hv, rfl, wfSym_cpos N E t v hv⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨t, v, o, hv, ho, rfl, wfSym_bpos N E t v o hv ho⟩))

variable {N}

theorem hpos_ne_zero (t : ℕ) : hpos N t ≠ 0 := by
  unfold hpos; have := ℓ_pos N; positivity

theorem cpos_ne_zero (t v : ℕ) : cpos N t v ≠ 0 := by unfold cpos; omega

theorem hpos_ne_bpos {t t' v o : ℕ} (hv : v < S N) (ho : o < N) :
    hpos N t ≠ cpos N t' v + 1 + o := by
  intro h
  have e := wfSym_hpos N (⟨0, fun _ _ => fun _ => (none, false), fun _ => ⟨none, 0, .empty,
    fun _ => none⟩⟩ : Enc 0 Unit) t
  rw [h, wfSym_bpos N _ t' v o hv ho] at e
  cases e

theorem cpos_ne_bpos {t t' v v' o : ℕ} (hv : v < S N) (hv' : v' < S N) (ho : o < N) :
    cpos N t v ≠ cpos N t' v' + 1 + o := by
  intro h
  have e := wfSym_cpos N (⟨0, fun _ _ => fun _ => (none, false), fun _ => ⟨none, 0, .empty,
    fun _ => none⟩⟩ : Enc 0 Unit) t v hv
  rw [h, wfSym_bpos N _ t' v' o hv' ho] at e
  cases e

theorem wfSym_eq_start (E : Enc k Q) (i : ℕ) : wfSym N E i = .start ↔ i = 0 := by
  constructor
  · intro h
    rcases wfSym_kind N E i with ⟨h1, -⟩ | ⟨t, -, h2⟩ | ⟨t, v, -, -, h2⟩ | ⟨t, v, o, -, -, -, h2⟩
    · exact h1
    all_goals rw [h2] at h; cases h
  · rintro rfl; exact wfSym_zero N E

theorem wfSym_eq_header (E : Enc k Q) (i : ℕ) (h : Hdr k Q) :
    wfSym N E i = .header h ↔ ∃ t, i = hpos N t ∧ h = E.hdr t := by
  constructor
  · intro he
    rcases wfSym_kind N E i with ⟨-, h2⟩ | ⟨t, h1, h2⟩ | ⟨t, v, -, -, h2⟩ | ⟨t, v, o, -, -, -, h2⟩
    · rw [h2] at he; cases he
    · rw [h2] at he; cases he; exact ⟨t, h1, rfl⟩
    all_goals rw [h2] at he; cases he
  · rintro ⟨t, rfl, rfl⟩; exact wfSym_hpos N E t

theorem isHeader_wfSym (E : Enc k Q) (i : ℕ) : IsHeader (wfSym N E i) ↔ ∃ t, i = hpos N t := by
  constructor
  · intro he
    rcases wfSym_kind N E i with ⟨-, h2⟩ | ⟨t, h1, h2⟩ | ⟨t, v, -, -, h2⟩ | ⟨t, v, o, -, -, -, h2⟩
    · rw [h2] at he; exact he.elim
    · exact ⟨t, h1⟩
    all_goals rw [h2] at he; exact he.elim
  · rintro ⟨t, rfl⟩; rw [wfSym_hpos]; trivial

theorem wfSym_eq_content (E : Enc k Q) (i : ℕ) (c : Content k) :
    wfSym N E i = .content c ↔ ∃ t v, v < S N ∧ i = cpos N t v ∧ c = E.cont t v := by
  constructor
  · intro he
    rcases wfSym_kind N E i with ⟨-, h2⟩ | ⟨t, -, h2⟩ | ⟨t, v, hv, h1, h2⟩ | ⟨t, v, o, -, -, -, h2⟩
    · rw [h2] at he; cases he
    · rw [h2] at he; cases he
    · rw [h2] at he; cases he; exact ⟨t, v, hv, h1, rfl⟩
    · rw [h2] at he; cases he
  · rintro ⟨t, v, hv, rfl, rfl⟩; exact wfSym_cpos N E t v hv

theorem isContent_wfSym (E : Enc k Q) (i : ℕ) :
    IsContent (wfSym N E i) ↔ ∃ t v, v < S N ∧ i = cpos N t v := by
  constructor
  · intro he
    rcases wfSym_kind N E i with ⟨-, h2⟩ | ⟨t, -, h2⟩ | ⟨t, v, hv, h1, h2⟩ | ⟨t, v, o, -, -, -, h2⟩
    · rw [h2] at he; exact he.elim
    · rw [h2] at he; exact he.elim
    · exact ⟨t, v, hv, h1⟩
    · rw [h2] at he; exact he.elim
  · rintro ⟨t, v, hv, rfl⟩; rw [wfSym_cpos N E t v hv]; trivial

theorem wfSym_eq_bit (E : Enc k Q) (i : ℕ) (b : Bool) :
    wfSym N E i = .bit b ↔ ∃ t v o, v < S N ∧ o < N ∧ i = cpos N t v + 1 + o ∧ b = v.testBit o := by
  constructor
  · intro he
    rcases wfSym_kind N E i with ⟨-, h2⟩ | ⟨t, -, h2⟩ | ⟨t, v, -, -, h2⟩ | ⟨t, v, o, hv, ho, h1, h2⟩
    · rw [h2] at he; cases he
    · rw [h2] at he; cases he
    · rw [h2] at he; cases he
    · rw [h2] at he; cases he; exact ⟨t, v, o, hv, ho, h1, rfl⟩
  · rintro ⟨t, v, o, hv, ho, rfl, rfl⟩; exact wfSym_bpos N E t v o hv ho

theorem isBit_wfSym (E : Enc k Q) (i : ℕ) :
    IsBit (wfSym N E i) ↔ ∃ t v o, v < S N ∧ o < N ∧ i = cpos N t v + 1 + o := by
  constructor
  · intro he
    rcases wfSym_kind N E i with ⟨-, h2⟩ | ⟨t, -, h2⟩ | ⟨t, v, -, -, h2⟩ | ⟨t, v, o, hv, ho, h1, h2⟩
    · rw [h2] at he; exact he.elim
    · rw [h2] at he; exact he.elim
    · rw [h2] at he; exact he.elim
    · exact ⟨t, v, o, hv, ho, h1⟩
  · rintro ⟨t, v, o, hv, ho, rfl⟩; rw [wfSym_bpos N E t v o hv ho]; trivial

theorem isDelim_wfSym (E : Enc k Q) (i : ℕ) :
    IsDelim (wfSym N E i) ↔ i = 0 ∨ ∃ t, i = hpos N t := by
  unfold IsDelim
  rw [isHeader_wfSym]
  constructor
  · rintro (h | h)
    · left
      have : wfSym N E i = .start := by
        revert h; cases wfSym N E i <;> simp [IsStart]
      exact (wfSym_eq_start E i).mp this
    · exact Or.inr h
  · rintro (rfl | h)
    · left; rw [wfSym_zero]; trivial
    · exact Or.inr h

/-! ## Navigation -/

theorem cpos_add_succ (t v : ℕ) : cpos N t v + N + 1 = cpos N t (v + 1) := by
  unfold cpos; ring

theorem cpos_last (t : ℕ) : cpos N t (S N - 1) + N + 1 = hpos N t := by
  have := S_pos N
  rw [hpos_eq]; unfold cpos
  have : (S N - 1) * (N + 1) + (N + 1) = S N * (N + 1) := by
    rw [← Nat.succ_mul]; congr 1; omega
  omega

theorem hpos_succ (t : ℕ) : hpos N t + 1 = cpos N (t + 1) 0 := by
  unfold hpos cpos; ring

theorem zero_succ : (0 : ℕ) + 1 = cpos N 0 0 := by unfold cpos; ring

/-- After a delimiter comes the first cell of a configuration. -/
theorem delim_succ {i : ℕ} (h : i = 0 ∨ ∃ t, i = hpos N t) : ∃ t, i + 1 = cpos N t 0 := by
  rcases h with rfl | ⟨t, rfl⟩
  · exact ⟨0, zero_succ⟩
  · exact ⟨t + 1, hpos_succ t⟩

theorem cpos_lt_hpos {t v : ℕ} (hv : v < S N) : cpos N t v < hpos N t := by
  have := cpos_succ_le N t v hv; omega

theorem start_le_cpos (t v : ℕ) : t * ℓ N + 1 ≤ cpos N t v := by unfold cpos; omega

theorem hpos_lt_of_lt {t t' : ℕ} (h : t < t') : hpos N t < hpos N t' := by
  unfold hpos
  exact Nat.mul_lt_mul_of_pos_right (by omega) (ℓ_pos N)

theorem hpos_le_start {t t' : ℕ} (h : t < t') : hpos N t ≤ t' * ℓ N := by
  unfold hpos
  exact Nat.mul_le_mul_right _ (by omega)

/-- Positions strictly inside configuration `t` hold inner letters. -/
theorem isInner_of_mem_config (E : Enc k Q) {t i : ℕ} (h1 : t * ℓ N + 1 ≤ i)
    (h2 : i < hpos N t) : IsInner (wfSym N E i) := by
  rcases wfSym_kind N E i with ⟨rfl, -⟩ | ⟨t', rfl, -⟩ | ⟨t', v, hv, rfl, h⟩ | ⟨t', v, o, hv, ho, rfl, h⟩
  · omega
  · exfalso
    rcases lt_trichotomy t' t with h' | rfl | h'
    · have := hpos_le_start (N := N) h'; omega
    · omega
    · have := hpos_le_start (N := N) h'; unfold hpos at *
      have : (t + 1) * ℓ N ≤ (t' + 1) * ℓ N := Nat.mul_le_mul_right _ (by omega)
      omega
  · right; rw [h]; trivial
  · left; rw [h]; trivial

/-- The first header at or after a position of configuration `t` is the header of `t`. -/
theorem first_header (E : Enc k Q) {t p q : ℕ} (hp1 : t * ℓ N + 1 ≤ p) (hp2 : p ≤ hpos N t)
    (hpq : p ≤ q)
    (hin : ∀ i, p ≤ i → i < q → IsInner (wfSym N E i)) (hq : IsHeader (wfSym N E q)) :
    q = hpos N t := by
  obtain ⟨t', rfl⟩ := (isHeader_wfSym E q).mp hq
  rcases lt_trichotomy t' t with h' | rfl | h'
  · have := hpos_le_start (N := N) h'; omega
  · rfl
  · exfalso
    have hlt := hpos_lt_of_lt (N := N) h'
    have := hin (hpos N t) hp2 hlt
    rw [wfSym_hpos] at this
    rcases this with h | h <;> exact h.elim

end Kind

end PartB
