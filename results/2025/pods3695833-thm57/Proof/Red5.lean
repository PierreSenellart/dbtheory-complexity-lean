import Proof.Red4

/-!
# Values, threshold and marks of the interpreted structure
-/

namespace Proof.Red

open FirstOrder Language Structure DescriptiveComplexity Spec

section Values

variable {A : Type} [Language.setSystem.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem binNum_eq (b : B A → Prop) (s : Finset ℕ) (hs : ∀ i ∈ s, i < NP A)
    (hb : ∀ k : Fin (NP A), b (enum k) ↔ (k : ℕ) ∈ s) :
    binNum (DVLe (A := B A)) DVPosn b = ∑ i ∈ s, 2 ^ i := by
  classical
  rw [binEnum.binNum_eq_sum]
  rw [Finset.sum_congr rfl (fun k _ => by rw [if_congr (hb k) rfl rfl])]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ∈ s then 2 ^ i else 0) (NP A), ← Finset.sum_filter]
  congr 1
  ext i; simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨hs i h, h⟩⟩

/-- Writing a rank as a position. -/
theorem rank_eq_iff (k : Fin (NP A)) {g a b r : ℕ} (ha : a < Fintype.card A) (hb : b < Fintype.card A)
    (hr : r < 4) :
    (k : ℕ) = pos (Fintype.card A) g a b r ↔
      ((dec (Fintype.card A) k).1 = g ∧ ix (cw (enum k) 0) = a ∧ ix (cw (enum k) 1) = b ∧
        (dec (Fintype.card A) k).2.2.2 = r) := by
  have e := rank_enum k
  obtain ⟨-, -, -, hr'⟩ := dec_bounds k k.2 card_pos'
  constructor
  · intro h; exact pos_inj (ix_lt _) (ix_lt _) hr' ha hb hr (e.symm.trans h)
  · rintro ⟨h1, h2, h3, h4⟩; rw [h1, h2, h3, h4] at e; exact e

theorem pos_lt_NP' {g a b r : ℕ} (hg : g < 8) (ha : a < Fintype.card A) (hb : b < Fintype.card A) (hr : r < 4) :
    pos (Fintype.card A) g a b r < NP A := by
  have := pos_lt_NP (A := A) ⟨g, hg⟩ ⟨r, hr⟩ (ofIx a ha) (ofIx b hb)
  simpa [ix_ofIx] using this

/-- The bits of the items, as ranks. -/
noncomputable def bsK (k : IK) (w : Fin 2 → A) : Finset ℕ :=
  match k with
  | .mk0 => {top1 (Fintype.card A) (ix (w 0))}
  | .mk1 => {0, top1 (Fintype.card A) (ix (w 0))}
  | .dm => {valB (Fintype.card A) (ix (w 0)) (ix (w 1)), top1 (Fintype.card A) (ix (w 1))}
  | .pd0 => {top2 (Fintype.card A) (ix (w 0))}
  | .pd1 => {0, top2 (Fintype.card A) (ix (w 0))}
  | .r0 => ∅
  | .rs => {sepB (Fintype.card A) (ix (w 0))}
  | .z1 => {zB1 (Fintype.card A)}
  | .z2 => {zB2 (Fintype.card A)}

theorem bsK_lt (k : IK) (w : Fin 2 → A) : ∀ i ∈ bsK k w, i < NP A := by
  have hn := card_pos' (A := A)
  have h0 : (0 : ℕ) = pos (Fintype.card A) 0 0 0 0 := by unfold pos; ring
  intro i hi
  cases k <;> simp only [bsK, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hi
  all_goals first
    | (rcases hi with rfl | rfl) | (subst hi) | exact absurd hi id
  all_goals first
    | (rw [h0]; exact pos_lt_NP' (by norm_num) (by omega) (by omega) (by norm_num))
    | exact pos_lt_NP' (by norm_num) (ix_lt _) (by omega) (by norm_num)
    | exact pos_lt_NP' (by norm_num) (ix_lt _) (ix_lt _) (by norm_num)
    | exact pos_lt_NP' (by norm_num) (by omega) (by omega) (by norm_num)

end Values

end Proof.Red

namespace Proof.Red

open FirstOrder Language Structure DescriptiveComplexity Spec

section Values2

variable {A : Type} [Language.setSystem.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem fin8_eq (G : ℕ) (h : G < 8) (c : Fin 8) : (⟨G, h⟩ : Fin 8) = c ↔ G = c.val := Fin.ext_iff
theorem fin4_eq (R : ℕ) (h : R < 4) (c : Fin 4) : (⟨R, h⟩ : Fin 4) = c ↔ R = c.val := Fin.ext_iff

theorem hpos1 (j : Fin (NP A)) (c : A) (g r : ℕ) (hr : r < 4) :
    (j : ℕ) = pos (Fintype.card A) g (ix c) 0 r ↔
      ((dec (Fintype.card A) j).1 = g ∧ cw (enum j) 0 = c ∧ (∀ a, cw (enum j) 1 ≤ a) ∧
        (dec (Fintype.card A) j).2.2.2 = r) := by
  rw [rank_eq_iff j (ix_lt c) card_pos' hr, ix_inj, ← min_iff]

theorem hpos0 (j : Fin (NP A)) (g r : ℕ) (hr : r < 4) :
    (j : ℕ) = pos (Fintype.card A) g 0 0 r ↔
      ((dec (Fintype.card A) j).1 = g ∧ (∀ a, cw (enum j) 0 ≤ a) ∧ (∀ a, cw (enum j) 1 ≤ a) ∧
        (dec (Fintype.card A) j).2.2.2 = r) := by
  rw [rank_eq_iff j card_pos' card_pos' hr, ← min_iff, ← min_iff]

theorem hpos2 (j : Fin (NP A)) (c c' : A) (g r : ℕ) (hr : r < 4) :
    (j : ℕ) = pos (Fintype.card A) g (ix c) (ix c') r ↔
      ((dec (Fintype.card A) j).1 = g ∧ cw (enum j) 0 = c ∧ cw (enum j) 1 = c' ∧
        (dec (Fintype.card A) j).2.2.2 = r) := by
  rw [rank_eq_iff j (ix_lt c) (ix_lt c') hr, ix_inj, ix_inj]

theorem hpos00 (j : Fin (NP A)) :
    (j : ℕ) = 0 ↔
      ((dec (Fintype.card A) j).1 = 0 ∧ (∀ a, cw (enum j) 0 ≤ a) ∧ (∀ a, cw (enum j) 1 ≤ a) ∧
        (dec (Fintype.card A) j).2.2.2 = 0) := by
  have := hpos0 j 0 0 (by norm_num)
  rwa [show pos (Fintype.card A) 0 0 0 0 = 0 by unfold pos; ring] at this

theorem bit_enum (x : B A) (k : IK) (hx : tg x = Tg.it k) (j : Fin (NP A)) :
    DVBit x (enum j) ↔ (j : ℕ) ∈ bsK k (cw x) := by
  rw [bit_iff]
  have h0 : (0 : ℕ) = pos (Fintype.card A) 0 0 0 0 := by unfold pos; ring
  have key : (∃ k' g r, tg x = Tg.it k' ∧ tg (enum j) = Tg.ps g r ∧ bitS k' (cw x) g r (cw (enum j))) ↔
      bitS k (cw x) ⟨(dec (Fintype.card A) j).1, (dec_bounds j j.2 card_pos').1⟩
        ⟨(dec (Fintype.card A) j).2.2.2, (dec_bounds j j.2 card_pos').2.2.2⟩ (cw (enum j)) := by
    constructor
    · rintro ⟨k', g, r, h1, h2, h3⟩
      rw [hx] at h1; cases h1
      rw [tg_enum] at h2; simp only [Tg.ps.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2; exact h3
    · intro h; exact ⟨k, _, _, hx, tg_enum j, h⟩
  rw [key]
  cases k
  · simp only [bitS, bsK, Finset.mem_singleton, top1, fin8_eq, fin4_eq]
    rw [hpos1 j _ _ _ (by norm_num)]; simp; tauto
  · simp only [bitS, bsK, Finset.mem_insert, Finset.mem_singleton, top1, fin8_eq, fin4_eq]
    rw [hpos00, hpos1 j _ _ _ (by norm_num)]; simp; tauto
  · simp only [bitS, bsK, Finset.mem_insert, Finset.mem_singleton, top1, valB, fin8_eq, fin4_eq]
    rw [hpos1 j _ _ _ (by norm_num), hpos2 j _ _ _ _ (by norm_num)]; simp; tauto
  · simp only [bitS, bsK, Finset.mem_singleton, top2, fin8_eq, fin4_eq]
    rw [hpos1 j _ _ _ (by norm_num)]; simp; tauto
  · simp only [bitS, bsK, Finset.mem_insert, Finset.mem_singleton, top2, fin8_eq, fin4_eq]
    rw [hpos00, hpos1 j _ _ _ (by norm_num)]; simp; tauto
  · simp [bitS, bsK]
  · simp only [bitS, bsK, Finset.mem_singleton, sepB, fin8_eq, fin4_eq]
    rw [hpos1 j _ _ _ (by norm_num)]; simp; tauto
  · simp only [bitS, bsK, Finset.mem_singleton, zB1, fin8_eq, fin4_eq]
    rw [hpos0 j _ _ (by norm_num)]; simp; tauto
  · simp only [bitS, bsK, Finset.mem_singleton, zB2, fin8_eq, fin4_eq]
    rw [hpos0 j _ _ (by norm_num)]; simp; tauto

end Values2

end Proof.Red
