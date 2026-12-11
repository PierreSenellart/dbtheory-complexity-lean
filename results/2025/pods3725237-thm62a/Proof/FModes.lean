import Proof.Cls

/-!
# The local errors of encoded words

For each kind of local error, its occurrences as a factor of an encoded word `fmt cs`,
described on the cells.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Enc

open DescriptiveComplexity FirstOrder Language

variable {A : Type} [Language.wtile.Structure A] [Finite A]

set_option quotPrecheck false in
local notation "NN" => (ds (A := A)).length

/-- An occurrence of a local error of mode `m`, by indices. -/
def Occ (m : Mode) (u : List (Ltr A)) : Prop :=
  ∃ a b, ∃ hab : a < b, ∃ hb : b < u.length,
    SStart m u[a] ∧ (∀ k (h1 : a < k) (h2 : k < b), SMid m u[a] u[k]) ∧ SStop m u[a] u[b]

theorem hasFactor_F_iff_occ (u : List (Ltr A)) : HasFactor FAut.Acc u ↔ ∃ m, Occ m u := by
  rw [hasFactor_F_iff]
  exact ⟨fun ⟨m, a, b, h1, h2, h3⟩ => ⟨m, a, b, h1, h2, h3⟩,
    fun ⟨m, a, b, h1, h2, h3⟩ => ⟨m, a, b, h1, h2, h3⟩⟩

theorem lt_of_mul_lt {i j c : ℕ} (h : i * c < j * c) : i < j :=
  Nat.lt_of_mul_lt_mul_right h

/-- A tile letter starts a cell. -/
theorem tile_pos (cs : List (Cell A)) (a : ℕ) (ha : a < (fmt cs).length) {t : A} {r : Bool}
    (h : (fmt cs)[a] = .tile t r) :
    ∃ i, ∃ hi : i < cs.length, a = 1 + i * (NN + 1) ∧ cs[i].t = t ∧ cs[i].r = r := by
  rcases fmt_classify cs a ha with ⟨_, e⟩ | ⟨_, e⟩ | ⟨i, hi, rfl, e⟩ | ⟨i, o, hi, ho, rfl, e⟩
  · rw [e] at h; cases h
  · rw [e] at h; cases h
  · rw [e] at h
    cases h
    exact ⟨i, hi, rfl, rfl, rfl⟩
  · rw [e] at h; cases h

open Classical in
/-- A bit letter is in a cell. -/
theorem bit_pos (cs : List (Cell A)) (a : ℕ) (ha : a < (fmt cs).length) {d : A} {b c : Bool}
    (h : (fmt cs)[a] = .bit d b c) :
    ∃ i o, ∃ hi : i < cs.length, ∃ ho : o < NN, a = 1 + i * (NN + 1) + (o + 1) ∧
      (ds (A := A))[o] = d ∧ decide (cs[i].s (ds (A := A))[o]) = b ∧
      decide (Wd.carry cs[i].s (ds (A := A))[o]) = c := by
  rcases fmt_classify cs a ha with ⟨_, e⟩ | ⟨_, e⟩ | ⟨i, hi, rfl, e⟩ | ⟨i, o, hi, ho, rfl, e⟩
  · rw [e] at h; cases h
  · rw [e] at h; cases h
  · rw [e] at h; cases h
  · rw [e] at h
    cases h
    exact ⟨i, o, hi, ho, rfl, rfl, rfl, rfl⟩

/-- The letters strictly between the tile of cell `i` and the next cell are bits. -/
theorem inner_isBit (cs : List (Cell A)) (i : ℕ) (hi : i < cs.length) (k : ℕ)
    (h1 : 1 + i * (NN + 1) < k) (h2 : k < 1 + (i + 1) * (NN + 1)) (hk : k < (fmt cs).length) :
    (fmt cs)[k].IsBit := by
  obtain ⟨o, ho, rfl⟩ := fmt_inner cs i hi k h1 h2
  exact (fmt_isBit_iff cs _ hk).mpr ⟨i, o, hi, ho, rfl⟩

/-! ### Missing right edge -/

theorem occ_edgeR (cs : List (Cell A)) :
    Occ .edgeR (fmt cs) ↔ ∃ i, ∃ hi : i < cs.length, ¬WTEdgeR cs[i].t ∧
      (i + 1 = cs.length ∨ ∃ h : i + 1 < cs.length, cs[i + 1].r = true) := by
  constructor
  · rintro ⟨a, b, hab, hb, h1, h2, h3⟩
    rcases ha : (fmt cs)[a] with _ | _ | ⟨t, r⟩ | ⟨d, b', c⟩ <;> simp only [ha] at h1 h2 h3 <;>
      simp only [SStart] at h1
    obtain ⟨i, hi, rfl, rfl, rfl⟩ := tile_pos cs _ (by omega) ha
    obtain ⟨he, hafter⟩ := fmt_after cs i hi
    have hbe : b = 1 + (i + 1) * (NN + 1) := by
      refine skip_end (fmt cs) Ltr.IsBit _ b _ hb he hab (by rw [succ_idx]; omega)
        (fun k hk1 hk2 => h2 k hk1 hk2) ?_ (fun k hk1 hk2 => inner_isBit cs i hi k hk1 hk2 _) ?_
      · rcases h3 with h | h
        · rw [h]; simp [Ltr.IsBit]
        · rcases hb' : (fmt cs)[b] <;> rw [hb'] at h <;> simp_all [Ltr.IsBit, Ltr.IsRS]
      · rcases hafter with ⟨_, _, e⟩ | ⟨_, e⟩ <;> rw [e] <;> simp [Ltr.IsBit]
    subst hbe
    refine ⟨i, hi, h1, ?_⟩
    rcases hafter with ⟨h', _, e⟩ | ⟨h', e⟩
    · rw [e] at h3
      rcases h3 with h | h
      · cases h
      · refine Or.inr ⟨h', ?_⟩
        cases hr : cs[i + 1].r
        · simp only [hr] at h
          exact h.elim
        · rfl
    · exact Or.inl h'
  · rintro ⟨i, hi, hr, hnext⟩
    obtain ⟨he, hafter⟩ := fmt_after cs i hi
    obtain ⟨ha, ea⟩ := fmt_tile cs i hi
    refine ⟨1 + i * (NN + 1), 1 + (i + 1) * (NN + 1), by rw [succ_idx]; omega, he, ?_, ?_, ?_⟩
    · rw [ea]; exact hr
    · intro k hk1 hk2
      exact inner_isBit cs i hi k hk1 hk2 _
    · rw [ea]
      rcases hafter with ⟨h', _, e⟩ | ⟨h', e⟩
      · rw [e]
        rcases hnext with h | ⟨_, hr'⟩
        · omega
        · right; simp [Ltr.IsRS, hr']
      · rw [e]; left; rfl

/-! ### Horizontal errors -/

theorem occ_horiz (cs : List (Cell A)) :
    Occ .horiz (fmt cs) ↔ ∃ i, ∃ hi : i + 1 < cs.length, cs[i + 1].r = false ∧
      ¬WTHoriz cs[i].t cs[i + 1].t := by
  constructor
  · rintro ⟨a, b, hab, hb, h1, h2, h3⟩
    rcases ha : (fmt cs)[a] with _ | _ | ⟨t, r⟩ | ⟨d, b', c⟩ <;> simp only [ha] at h1 h2 h3 <;>
      simp only [SStart] at h1
    obtain ⟨i, hi, rfl, rfl, rfl⟩ := tile_pos cs _ (by omega) ha
    obtain ⟨he, hafter⟩ := fmt_after cs i hi
    have hbe : b = 1 + (i + 1) * (NN + 1) := by
      refine skip_end (fmt cs) Ltr.IsBit _ b _ hb he hab (by rw [succ_idx]; omega)
        (fun k hk1 hk2 => h2 k hk1 hk2) ?_ (fun k hk1 hk2 => inner_isBit cs i hi k hk1 hk2 _) ?_
      · rcases hb' : (fmt cs)[b] with _ | _ | ⟨t', r'⟩ | _ <;> simp only [hb'] at h3 <;>
          simp_all [SStop, Ltr.IsBit]
      · rcases hafter with ⟨_, _, e⟩ | ⟨_, e⟩ <;> rw [e] <;> simp [Ltr.IsBit]
    subst hbe
    rcases hafter with ⟨h', _, e⟩ | ⟨h', e⟩
    · rw [e] at h3
      rcases hr : cs[i + 1].r <;> rw [hr] at h3 <;> simp only [SStop] at h3
      exact ⟨i, h', hr, h3⟩
    · rw [e] at h3; exact h3.elim
  · rintro ⟨i, hi, hr, hh⟩
    obtain ⟨he, hafter⟩ := fmt_after cs i (by omega)
    obtain ⟨ha, ea⟩ := fmt_tile cs i (by omega)
    refine ⟨1 + i * (NN + 1), 1 + (i + 1) * (NN + 1), by rw [succ_idx]; omega, he, ?_, ?_, ?_⟩
    · rw [ea]; trivial
    · intro k hk1 hk2
      rw [ea]
      exact inner_isBit cs i (by omega) k hk1 hk2 _
    · rw [ea]
      rcases hafter with ⟨h', _, e⟩ | ⟨h', e⟩
      · rw [e, hr]; exact hh
      · omega

/-! ### The last row has no accepting tile -/

theorem tile_lt_iff (i j : ℕ) : 1 + i * (NN + 1) < 1 + j * (NN + 1) ↔ i < j := by
  constructor
  · intro h
    exact lt_of_mul_lt (by omega : i * (NN + 1) < j * (NN + 1))
  · intro h
    have := mul_lt_mul_of_lt (cl := NN + 1) h
    omega

theorem occ_noacc (cs : List (Cell A)) :
    Occ .noacc (fmt cs) ↔ ∃ i, ∃ hi : i < cs.length, cs[i].r = true ∧ ¬WTAcc cs[i].t ∧
      ∀ j (hj : j < cs.length), i < j → cs[j].r = false ∧ ¬WTAcc cs[j].t := by
  have hl := fmt_length cs
  constructor
  · rintro ⟨a, b, hab, hb, h1, h2, h3⟩
    rcases ha : (fmt cs)[a] with _ | _ | ⟨t, r⟩ | ⟨d, b', c⟩ <;> simp only [ha] at h1 h2 h3 <;>
      try simp only [SStart] at h1
    rcases r <;> simp only [SStart] at h1
    obtain ⟨i, hi, rfl, rfl, hr⟩ := tile_pos cs _ (by omega) ha
    refine ⟨i, hi, hr, h1, fun j hj hij => ?_⟩
    rcases hb' : (fmt cs)[b] <;> simp only [hb'] at h3 <;> simp only [SStop] at h3
    have hbl : b = cs.length * (NN + 1) + 1 := by
      rcases fmt_classify cs b hb with ⟨_, e⟩ | ⟨h, _⟩ | ⟨i', _, _, e⟩ | ⟨i', o, _, _, _, e⟩
      · rw [e] at hb'; cases hb'
      · exact h
      · rw [e] at hb'; cases hb'
      · rw [e] at hb'; cases hb'
    obtain ⟨hj', ej⟩ := fmt_tile cs j hj
    have hle := cell_le cs j hj
    have := h2 (1 + j * (NN + 1)) ((tile_lt_iff i j).mpr hij) (by omega)
    rw [ej] at this
    rcases this with h | ⟨t', h, hacc⟩
    · exact h.elim
    · obtain ⟨h1, h2⟩ := Ltr.tile.inj h
      exact ⟨h2, h1 ▸ hacc⟩
  · rintro ⟨i, hi, hr, hacc, hrest⟩
    obtain ⟨ha, ea⟩ := fmt_tile cs i hi
    have hle := cell_le cs i hi
    refine ⟨1 + i * (NN + 1), cs.length * (NN + 1) + 1, by omega, by omega, ?_, ?_, ?_⟩
    · rw [ea, hr]; exact hacc
    · intro k hk1 hk2
      rw [ea]
      rcases fmt_classify cs k (by omega) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨j, hj, rfl, e⟩ |
          ⟨j, o, hj, ho, rfl, e⟩
      · omega
      · omega
      · rw [e]
        have hij := (tile_lt_iff i j).mp hk1
        obtain ⟨h1, h2⟩ := hrest j hj hij
        exact Or.inr ⟨_, by rw [h1], h2⟩
      · rw [e]; exact Or.inl trivial
    · rw [ea, fmt_last]; trivial

/-! ### Errors of the counter -/

open Classical in
theorem occ_incr (hlin : IsLinOrd (WTLe (A := A))) (cs : List (Cell A)) :
    Occ .incr (fmt cs) ↔ ∃ i o, ∃ hi : i + 1 < cs.length, ∃ ho : o < NN,
      decide (cs[i + 1].s (ds (A := A))[o]) ≠
        xor (decide (cs[i].s (ds (A := A))[o])) (decide (Wd.carry cs[i].s (ds (A := A))[o])) := by
  have hl := fmt_length cs
  constructor
  · rintro ⟨a, b, hab, hb, h1, h2, h3⟩
    rcases ha : (fmt cs)[a] with _ | _ | ⟨t, r⟩ | ⟨d, b₁, c₁⟩ <;> simp only [ha] at h1 h2 h3 <;>
      simp only [SStart] at h1
    obtain ⟨i, o, hi, ho, rfl, rfl, hb₁, hc₁⟩ := bit_pos cs _ (by omega) ha
    rcases hb' : (fmt cs)[b] with _ | _ | ⟨t, r⟩ | ⟨d', b₂, c₂⟩ <;> simp only [hb'] at h3 <;>
      simp only [SStop] at h3
    obtain ⟨rfl, hne⟩ := h3
    obtain ⟨i', o', hi', ho', rfl, ho'e, hb₂, -⟩ := bit_pos cs _ hb hb'
    have hoo := ds_inj hlin ho ho' ho'e.symm
    subst hoo
    have hii : i < i' := by
      rcases Nat.lt_trichotomy i i' with h | rfl | h
      · exact h
      · omega
      · have := mul_lt_mul_of_lt (cl := NN + 1) h
        omega
    have hi1 : i' = i + 1 := by
      by_contra hc
      have hlt : i + 1 < i' := by omega
      have hle := cell_le cs (i + 1) (by omega)
      have := h2 (1 + (i + 1) * (NN + 1) + (o + 1))
        (by rw [succ_idx]; omega)
        (by have := mul_lt_mul_of_lt (cl := NN + 1) hlt; omega)
      obtain ⟨_, e⟩ := fmt_bit cs (i + 1) o (by omega) ho
      rw [e] at this
      exact this rfl
    subst hi1
    exact ⟨i, o, hi', ho, by rw [hb₂, hb₁, hc₁]; exact hne⟩
  · rintro ⟨i, o, hi, ho, hne⟩
    obtain ⟨ha, ea⟩ := fmt_bit cs i o (by omega) ho
    obtain ⟨hb, eb⟩ := fmt_bit cs (i + 1) o hi ho
    have hle := cell_le cs (i + 1) hi
    refine ⟨1 + i * (NN + 1) + (o + 1), 1 + (i + 1) * (NN + 1) + (o + 1),
      by rw [succ_idx]; omega, hb, ?_, ?_, ?_⟩
    · rw [ea]; trivial
    · intro k hk1 hk2
      rw [ea]
      simp only [SMid]
      rcases fmt_classify cs k (by omega) with ⟨h, e⟩ | ⟨h, e⟩ | ⟨j, hj, rfl, e⟩ |
          ⟨j, o', hj, ho', rfl, e⟩
      · omega
      · omega
      · rw [e]; simp [Ltr.IsDBit]
      · rw [e]
        simp only [Ltr.IsDBit]
        intro he
        have hoo := ds_inj hlin ho ho' he.symm
        subst hoo
        -- the same slot, in a cell strictly between `i` and `i + 1`
        have h1 : i < j := by
          rcases Nat.lt_trichotomy i j with h | rfl | h
          · exact h
          · omega
          · have := mul_lt_mul_of_lt (cl := NN + 1) h; omega
        have h2 : j < i + 1 := by
          rcases Nat.lt_trichotomy j (i + 1) with h | rfl | h
          · exact h
          · omega
          · have := mul_lt_mul_of_lt (cl := NN + 1) h; omega
        omega
    · rw [ea, eb]
      exact ⟨rfl, hne⟩

/-! ### Forbidden pairs -/

theorem occ_win (u : List (Ltr A)) : Occ .win u ↔ ¬Chain u := by
  constructor
  · rintro ⟨a, b, hab, hb, -, h2, h3⟩ hc
    have hb' : b = a + 1 := by
      by_contra h
      exact h2 (a + 1) (by omega) (by omega)
    subst hb'
    exact h3 (hc a hb)
  · intro hc
    simp only [Chain, not_forall] at hc
    obtain ⟨p, hp, hn⟩ := hc
    exact ⟨p, p + 1, by omega, hp, trivial, fun k h1 h2 => by omega, hn⟩

end Enc
