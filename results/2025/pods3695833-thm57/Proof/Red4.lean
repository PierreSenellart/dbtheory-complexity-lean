import Proof.Red3

/-!
# The positions of the interpreted structure, enumerated
-/

namespace Proof.Red

open FirstOrder Language Structure DescriptiveComplexity Spec

section Enum

variable {A : Type} [Language.setSystem.Structure A] [LinearOrder A] [Fintype A]

/-- The number of positions. -/
def NP (A : Type) [Fintype A] : ℕ := 32 * Fintype.card A * Fintype.card A

/-- The position of tag `(g, r)` over `(a, b)`. -/
def posPt (g : Fin 8) (r : Fin 4) (a b : A) : B A :=
  ⟨(Tg.ps g r, ![a, b]), by show (domF (Tg.ps g r)).Realize _; simp [domF]⟩

theorem tg_posPt (g : Fin 8) (r : Fin 4) (a b : A) : tg (posPt g r a b) = Tg.ps g r := rfl
theorem cw_posPt (g : Fin 8) (r : Fin 4) (a b : A) : cw (posPt g r a b) = ![a, b] := rfl

theorem dec_bounds (k : ℕ) (hk : k < NP A) (hn : 1 ≤ Fintype.card A) :
    (dec (Fintype.card A) k).1 < 8 ∧ (dec (Fintype.card A) k).2.1 < Fintype.card A ∧
      (dec (Fintype.card A) k).2.2.1 < Fintype.card A ∧ (dec (Fintype.card A) k).2.2.2 < 4 := by
  obtain ⟨h1, h2, h3⟩ := dec_lt hn k
  refine ⟨?_, h1, h2, h3⟩
  unfold dec NP at *
  set n := Fintype.card A
  have : k / 4 < 8 * n * n := by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; linarith
  have : k / 4 / n < 8 * n := by rw [Nat.div_lt_iff_lt_mul (by omega)]; nlinarith
  rw [Nat.div_lt_iff_lt_mul (by omega)]; nlinarith

variable [Nonempty A]

theorem card_pos' : 1 ≤ Fintype.card A := Fintype.card_pos

/-- The enumeration of the positions. -/
noncomputable def enum (k : Fin (NP A)) : B A :=
  posPt ⟨(dec (Fintype.card A) k).1, (dec_bounds k k.2 card_pos').1⟩
    ⟨(dec (Fintype.card A) k).2.2.2, (dec_bounds k k.2 card_pos').2.2.2⟩
    (ofIx (dec (Fintype.card A) k).2.1 (dec_bounds k k.2 card_pos').2.1)
    (ofIx (dec (Fintype.card A) k).2.2.1 (dec_bounds k k.2 card_pos').2.2.1)

theorem pos_lt_NP (g : Fin 8) (r : Fin 4) (a b : A) :
    pos (Fintype.card A) g (ix a) (ix b) r < NP A := by
  unfold pos NP
  have h1 := ix_lt a; have h2 := ix_lt b
  have hg := g.2; have hr := r.2
  set n := Fintype.card A
  have : ((g : ℕ) * n + ix a) * n + ix b < 8 * n * n := by
    have : (g : ℕ) * n + ix a < 8 * n := by nlinarith
    nlinarith
  nlinarith

theorem enum_posPt (g : Fin 8) (r : Fin 4) (a b : A) :
    enum ⟨pos (Fintype.card A) g (ix a) (ix b) r, pos_lt_NP g r a b⟩ = posPt g r a b := by
  have hd := dec_pos (n := Fintype.card A) (g := g) (ix_lt a) (ix_lt b) r.2
  unfold enum
  simp only [hd]
  congr 1
  · exact ofIx_ix a
  · exact ofIx_ix b

theorem rank_enum (k : Fin (NP A)) :
    (k : ℕ) = pos (Fintype.card A) (dec (Fintype.card A) k).1 (ix (cw (enum k) 0)) (ix (cw (enum k) 1))
      (dec (Fintype.card A) k).2.2.2 := by
  unfold enum; rw [cw_posPt]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ix_ofIx]
  exact (pos_dec card_pos' k).symm

theorem tg_enum (k : Fin (NP A)) : tg (enum k) = Tg.ps ⟨(dec (Fintype.card A) k).1, (dec_bounds k k.2 card_pos').1⟩
    ⟨(dec (Fintype.card A) k).2.2.2, (dec_bounds k k.2 card_pos').2.2.2⟩ := rfl

theorem cw_enum (k : Fin (NP A)) : cw (enum k) = ![ofIx (dec (Fintype.card A) k).2.1 (dec_bounds k k.2 card_pos').2.1,
    ofIx (dec (Fintype.card A) k).2.2.1 (dec_bounds k k.2 card_pos').2.2.1] := rfl

theorem pt_ext {x y : B A} (h1 : tg x = tg y) (h2 : cw x 0 = cw y 0) (h3 : cw x 1 = cw y 1) : x = y := by
  apply Subtype.ext
  apply Prod.ext h1
  funext i; fin_cases i
  · exact h2
  · exact h3

theorem binEnum : BinEnum (DVLe (A := B A)) DVPosn (enum (A := A)) where
  injective := by
    intro k k' h
    have h1 := rank_enum k
    have h2 := rank_enum k'
    rw [h] at h1
    have ht := congrArg tg h
    rw [tg_enum, tg_enum] at ht
    simp only [Tg.ps.injEq, Fin.mk.injEq] at ht
    apply Fin.ext
    rw [h1, h2, ht.1, ht.2]
  posn_iff := by
    intro q
    rw [posn_iff]
    constructor
    · rintro ⟨g, r, hq⟩
      refine ⟨⟨pos (Fintype.card A) g (ix (cw q 0)) (ix (cw q 1)) r, pos_lt_NP g r _ _⟩, ?_⟩
      rw [enum_posPt]
      exact pt_ext hq rfl rfl
    · rintro ⟨p, rfl⟩
      exact ⟨_, _, tg_enum p⟩
  le_iff := by
    intro p p'
    rw [le_iff]
    constructor
    · rintro ⟨g, r, g', r', h1, h2, h⟩
      rw [tg_enum] at h1 h2
      simp only [Tg.ps.injEq] at h1 h2
      rw [Fin.le_iff_val_le_val, rank_enum p, rank_enum p']
      obtain ⟨-, ha, hb, hr⟩ := dec_bounds p p.2 card_pos'
      obtain ⟨-, ha', hb', hr'⟩ := dec_bounds p' p'.2 card_pos'
      rw [pos_le_iff (ix_lt _) (ix_lt _) hr (ix_lt _) (ix_lt _) hr']
      unfold lexA at h
      have eg : (dec (Fintype.card A) p).1 = g := by rw [← h1.1]
      have eg' : (dec (Fintype.card A) p').1 = g' := by rw [← h2.1]
      have er : (dec (Fintype.card A) p).2.2.2 = r := by rw [← h1.2]
      have er' : (dec (Fintype.card A) p').2.2.2 = r' := by rw [← h2.2]
      rw [eg, eg', er, er']
      simp only [ix_lt_iff, ix_inj]
      rcases h with h | ⟨h, h'⟩
      · exact Or.inl (Fin.lt_iff_val_lt_val.mp h)
      · exact Or.inr ⟨by rw [h], by
          rcases h' with h' | ⟨h', h''⟩
          · exact Or.inl h'
          · exact Or.inr ⟨h', by rcases h'' with h'' | ⟨h'', h'''⟩
                                 · exact Or.inl h''
                                 · exact Or.inr ⟨h'', Fin.le_iff_val_le_val.mp h'''⟩⟩⟩
    · intro hle
      refine ⟨_, _, _, _, tg_enum p, tg_enum p', ?_⟩
      rw [Fin.le_iff_val_le_val, rank_enum p, rank_enum p'] at hle
      obtain ⟨-, ha, hb, hr⟩ := dec_bounds p p.2 card_pos'
      obtain ⟨-, ha', hb', hr'⟩ := dec_bounds p' p'.2 card_pos'
      rw [pos_le_iff (ix_lt _) (ix_lt _) hr (ix_lt _) (ix_lt _) hr'] at hle
      simp only [ix_lt_iff, ix_inj] at hle
      unfold lexA
      rcases hle with h | ⟨h, h'⟩
      · exact Or.inl (Fin.lt_iff_val_lt_val.mpr h)
      · refine Or.inr ⟨Fin.ext h, ?_⟩
        rcases h' with h' | ⟨h', h''⟩
        · exact Or.inl h'
        · refine Or.inr ⟨h', ?_⟩
          rcases h'' with h'' | ⟨h'', h'''⟩
          · exact Or.inl h''
          · exact Or.inr ⟨h'', Fin.le_iff_val_le_val.mpr h'''⟩

end Enum

end Proof.Red
