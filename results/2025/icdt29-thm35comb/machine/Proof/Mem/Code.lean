import Proof.Mem.Sound

/-!
# Writing moves: numbers as blocks of bits
-/

open Problem ProofBasic

namespace Mem

/-- The move whose numbers are `g 0, …, g (L - 1)`. -/
def codeBits (W L : ℕ) (g : ℕ → ℕ) : List Bool := (List.range L).flatMap fun k => ind W (g k)

theorem length_codeBits {W L : ℕ} {g : ℕ → ℕ} (hg : ∀ k < L, g k < W) :
    (codeBits W L g).length = W * L := by
  induction L with
  | zero => simp [codeBits]
  | succ L ih =>
    simp only [codeBits, List.range_succ, List.flatMap_append, List.length_append,
      List.flatMap_singleton] at ih ⊢
    rw [ih fun k hk => hg k (by omega), length_ind (hg L (by omega))]
    ring

theorem block_codeBits {W L : ℕ} {g : ℕ → ℕ} (hg : ∀ k < L, g k < W) {k : ℕ} (hk : k < L) :
    ((codeBits W L g).drop (W * k)).take W = ind W (g k) := by
  induction L with
  | zero => omega
  | succ L ih =>
    have hlen := length_codeBits (W := W) (L := L) (g := g) fun k hk => hg k (by omega)
    simp only [codeBits, List.range_succ, List.flatMap_append, List.flatMap_singleton] at hlen ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [List.drop_append_of_le_length (by rw [hlen]; exact Nat.mul_le_mul_left _ hk.le),
        List.take_append_of_le_length (by
          rw [List.length_drop, hlen]
          have := Nat.mul_le_mul_left W (Nat.succ_le_of_lt hk)
          rw [Nat.mul_succ] at this; omega)]
      exact ih (fun k hk => hg k (by omega)) hk
    · rw [List.drop_append_of_le_length (by rw [hlen]), ← hlen, List.drop_length, List.nil_append,
        List.take_of_length_le (by rw [length_ind (hg _ (by omega))])]

theorem num_codeBits {W L : ℕ} {g : ℕ → ℕ} (hg : ∀ k < L, g k < W) {k : ℕ} (hk : k < L) :
    num W (codeBits W L g) k = g k := by
  rw [num, block_codeBits hg hk, idxOf_ind]

theorem nums_codeBits {W L : ℕ} {g : ℕ → ℕ} (hg : ∀ k < L, g k < W) :
    nums W L (codeBits W L g) = (List.range L).map g := by
  unfold nums
  exact List.map_congr_left fun k hk => num_codeBits hg (List.mem_range.1 hk)

theorem getD_nums_codeBits {W L : ℕ} {g : ℕ → ℕ} (hg : ∀ k < L, g k < W) {k : ℕ} (hk : k < L) :
    (nums W L (codeBits W L g)).getD k 0 = g k := by
  rw [nums_codeBits hg]; simp [hk]

/-! ### Factors -/

theorem exists_fac {t w : Word} (h : t <:+: w) :
    ∃ i l, i ≤ w.length ∧ l ≤ w.length ∧ fac w i l = t := by
  obtain ⟨a, b, rfl⟩ := h
  refine ⟨a.length, t.length, by simp, by simp; omega, ?_⟩
  simp [fac, List.append_assoc, List.drop_left', List.take_left']

/-- A position of a factor. -/
noncomputable def facPos (w t : Word) : ℕ :=
  open Classical in if h : t <:+: w then (exists_fac h).choose else 0

/-- A length of a factor. -/
noncomputable def facLen (w t : Word) : ℕ :=
  open Classical in if h : t <:+: w then (exists_fac h).choose_spec.choose else 0

theorem facPos_le (w t : Word) : facPos w t ≤ w.length := by
  unfold facPos; split
  · exact (exists_fac ‹_›).choose_spec.choose_spec.1
  · omega

theorem facLen_le (w t : Word) : facLen w t ≤ w.length := by
  unfold facLen; split
  · exact (exists_fac ‹_›).choose_spec.choose_spec.2.1
  · omega

theorem fac_facPos {w t : Word} (h : t <:+: w) : fac w (facPos w t) (facLen w t) = t := by
  unfold facPos facLen
  rw [dif_pos h, dif_pos h]
  exact (exists_fac h).choose_spec.choose_spec.2.2

end Mem
