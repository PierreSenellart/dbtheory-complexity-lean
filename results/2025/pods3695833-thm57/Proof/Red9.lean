import Proof.Red8

/-!
# Well-formedness of the interpreted structure
-/

namespace Proof.Red

open FirstOrder Language Structure DescriptiveComplexity Spec

section WFs

variable {A : Type} [Language.setSystem.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- A signature of a set of bits. -/
noncomputable def sig (A : Type) [Fintype A] (s : Finset ℕ) : (ℕ × ℕ × ℕ × ℕ) × ℕ × Prop × (ℕ × ℕ × ℕ × ℕ) :=
  (dec (Fintype.card A) (s.sup id), s.card, 0 ∈ s, dec (Fintype.card A) ((s.filter (fun i => i % 4 = 2)).sup id))

theorem dec_zero' : dec (Fintype.card A) 0 = (0, 0, 0, 0) := by simp [dec]

theorem bits_mod (a b : A) :
    sepB (Fintype.card A) (ix a) % 4 = 1 ∧ valB (Fintype.card A) (ix a) (ix b) % 4 = 2 ∧
      top1 (Fintype.card A) (ix a) % 4 = 3 ∧ top2 (Fintype.card A) (ix a) % 4 = 3 ∧
      zB1 (Fintype.card A) % 4 = 3 ∧ zB2 (Fintype.card A) % 4 = 3 := by
  simp only [sepB, valB, top1, top2, zB1, zB2, pos]; omega

theorem val_lt_top1 (a b : A) : valB (Fintype.card A) (ix a) (ix b) < top1 (Fintype.card A) (ix b) := by
  have := valB_lt_top1 (n := Fintype.card A) card_pos' (ix_lt a) (ix_lt b) (ix b); omega

theorem sig_bsK (k : IK) (w : Fin 2 → A) :
    sig A (bsK k w) = match k with
      | .mk0 => ((2, ix (w 0), 0, 3), 1, False, (0, 0, 0, 0))
      | .mk1 => ((2, ix (w 0), 0, 3), 2, True, (0, 0, 0, 0))
      | .dm => ((2, ix (w 1), 0, 3), 2, False, (1, ix (w 0), ix (w 1), 2))
      | .pd0 => ((3, ix (w 0), 0, 3), 1, False, (0, 0, 0, 0))
      | .pd1 => ((3, ix (w 0), 0, 3), 2, True, (0, 0, 0, 0))
      | .r0 => ((0, 0, 0, 0), 0, False, (0, 0, 0, 0))
      | .rs => ((1, ix (w 0), 0, 1), 1, False, (0, 0, 0, 0))
      | .z1 => ((4, 0, 0, 3), 1, False, (0, 0, 0, 0))
      | .z2 => ((5, 0, 0, 3), 1, False, (0, 0, 0, 0)) := by
  have hn := card_pos' (A := A)
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := bits_mod (w 0) (w 1)
  have p1 := (one_le_bits (A := A)).2.2.1 (ix (w 0))
  have p2 := (one_le_bits (A := A)).2.2.2 (ix (w 0))
  have d1 : dec (Fintype.card A) (top1 (Fintype.card A) (ix (w 0))) = (2, ix (w 0), 0, 3) := dec_pos (ix_lt _) hn (by norm_num)
  have d1' : dec (Fintype.card A) (top1 (Fintype.card A) (ix (w 1))) = (2, ix (w 1), 0, 3) := dec_pos (ix_lt _) hn (by norm_num)
  have d2 : dec (Fintype.card A) (top2 (Fintype.card A) (ix (w 0))) = (3, ix (w 0), 0, 3) := dec_pos (ix_lt _) hn (by norm_num)
  have d3 : dec (Fintype.card A) (sepB (Fintype.card A) (ix (w 0))) = (1, ix (w 0), 0, 1) := dec_pos (ix_lt _) hn (by norm_num)
  have d4 : dec (Fintype.card A) (valB (Fintype.card A) (ix (w 0)) (ix (w 1))) = (1, ix (w 0), ix (w 1), 2) :=
    dec_pos (ix_lt _) (ix_lt _) (by norm_num)
  have d5 : dec (Fintype.card A) (zB1 (Fintype.card A)) = (4, 0, 0, 3) := dec_pos hn hn (by norm_num)
  have d6 : dec (Fintype.card A) (zB2 (Fintype.card A)) = (5, 0, 0, 3) := dec_pos hn hn (by norm_num)
  have m1' := (bits_mod (w 1) (w 1)).2.2.1
  have hvt := val_lt_top1 (w 0) (w 1)
  have hvt' : valB (Fintype.card A) (ix (w 0)) (ix (w 1)) ≠ top1 (Fintype.card A) (ix (w 1)) := by omega
  cases k <;> simp only [sig, bsK]
  · simp [d1, m3, dec_zero', Finset.filter_singleton]; omega
  · rw [Finset.card_pair (by omega)]
    simp [d1, m3, dec_zero', Finset.filter_insert, Finset.filter_singleton]
  · rw [Finset.card_pair hvt']
    simp [d1', d4, m2, m1', Finset.filter_insert, Finset.filter_singleton, max_eq_right hvt.le]
    omega
  · simp [d2, m4, dec_zero', Finset.filter_singleton]; omega
  · rw [Finset.card_pair (by omega)]
    simp [d2, m4, dec_zero', Finset.filter_insert, Finset.filter_singleton]
  · simp [dec_zero']
  · simp [d3, m1, dec_zero', Finset.filter_singleton]; have := (one_le_bits (A := A)).1 (ix (w 0)); omega
  · simp [d5, m5, dec_zero', Finset.filter_singleton]; simp only [zB1, pos]; omega
  · simp [d6, m6, dec_zero', Finset.filter_singleton]; simp only [zB2, pos]; omega

end WFs

end Proof.Red

namespace Proof.Red

open FirstOrder Language Structure DescriptiveComplexity Spec

section WFs2

variable {A : Type} [Language.setSystem.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem dom_it (x : B A) (k : IK) (hx : tg x = Tg.it k) : (domF (Tg.it k)).Realize (cw x) := by
  have := dom_iff x; rw [hx] at this; exact this

theorem item_eq (x y : B A) (kx ky : IK) (hx : tg x = Tg.it kx) (hy : tg y = Tg.it ky)
    (h : bsK kx (cw x) = bsK ky (cw y)) : x = y := by
  have hs := congrArg (sig A) h
  rw [sig_bsK, sig_bsK] at hs
  have dx := dom_it x kx hx
  have dy := dom_it y ky hy
  have ht : tg x = tg y → x = y ∨ True := fun _ => Or.inr trivial
  cases kx <;> cases ky <;> simp only [domF, Formula.realize_inf, realize_faF, realize_eqF, realize_elF,
    realize_meF, realize_mnF] at dx dy <;> simp [ix_inj] at hs
  all_goals (apply pt_ext (by rw [hx, hy]) <;>
    first | exact le_antisymm (dx.1 _) (dy.1 _) | exact le_antisymm (dx.2 _) (dy.2 _) | simp_all)

theorem item_bits_ne (x y : B A) (hx : DVItem x) (hy : DVItem y) (hne : x ≠ y) :
    ∃ p, ¬ (DVBit x p ↔ DVBit y p) := by
  by_contra hc
  push_neg at hc
  obtain ⟨kx, hkx⟩ := (item_iff x).mp hx
  obtain ⟨ky, hky⟩ := (item_iff y).mp hy
  have hv : valueOf x = valueOf y := binNum_congr hc
  rw [valueOf_item x kx hkx, valueOf_item y ky hky] at hv
  have hb : bsK kx (cw x) = bsK ky (cw y) := by
    rw [← Finset.toFinset_bitIndices_sum_two_pow (bsK kx (cw x)), hv, Finset.toFinset_bitIndices_sum_two_pow]
  exact hne (item_eq x y kx ky hkx hky hb)

theorem wf_B : Spec.WF (B A) := by
  refine ⟨fun x => ?_, fun x y h => ?_, fun x h => ?_, fun x y z h => ?_, fun x y h => ?_,
    fun x y h => ?_, fun x y h => ?_, fun x => ?_, fun x y h => ?_⟩
  · rw [item_iff, posn_iff]
    rcases tg x with k | ⟨g, r⟩ <;> simp
  · obtain ⟨g, r, g', r', h1, h2, -⟩ := (le_iff x y).mp h
    exact ⟨(posn_iff x).mpr ⟨g, r, h1⟩, (posn_iff y).mpr ⟨g', r', h2⟩⟩
  · obtain ⟨j, rfl⟩ := (binEnum.posn_iff x).mp h
    exact (binEnum.le_iff j j).mpr le_rfl
  · obtain ⟨h1, h2⟩ := h
    have px := (posn_iff x).mpr (by obtain ⟨g, r, _, _, e, _⟩ := (le_iff x y).mp h1; exact ⟨g, r, e⟩)
    have py := (posn_iff y).mpr (by obtain ⟨_, _, g, r, _, e, _⟩ := (le_iff x y).mp h1; exact ⟨g, r, e⟩)
    have pz := (posn_iff z).mpr (by obtain ⟨_, _, g, r, _, e, _⟩ := (le_iff y z).mp h2; exact ⟨g, r, e⟩)
    obtain ⟨i, rfl⟩ := (binEnum.posn_iff x).mp px
    obtain ⟨j, rfl⟩ := (binEnum.posn_iff y).mp py
    obtain ⟨k, rfl⟩ := (binEnum.posn_iff z).mp pz
    rw [binEnum.le_iff] at h1 h2 ⊢
    exact le_trans h1 h2
  · obtain ⟨h1, h2⟩ := h
    have px := (posn_iff x).mpr (by obtain ⟨g, r, _, _, e, _⟩ := (le_iff x y).mp h1; exact ⟨g, r, e⟩)
    have py := (posn_iff y).mpr (by obtain ⟨_, _, g, r, _, e, _⟩ := (le_iff x y).mp h1; exact ⟨g, r, e⟩)
    obtain ⟨i, rfl⟩ := (binEnum.posn_iff x).mp px
    obtain ⟨j, rfl⟩ := (binEnum.posn_iff y).mp py
    rw [binEnum.le_iff] at h1 h2
    rw [le_antisymm h1 h2]
  · obtain ⟨px, py⟩ := h
    obtain ⟨i, rfl⟩ := (binEnum.posn_iff x).mp px
    obtain ⟨j, rfl⟩ := (binEnum.posn_iff y).mp py
    rw [binEnum.le_iff, binEnum.le_iff]
    exact le_total i j
  · obtain ⟨k, g, r, h1, h2, -⟩ := (bit_iff x y).mp h
    exact ⟨(item_iff x).mpr ⟨k, h1⟩, (posn_iff y).mpr ⟨g, r, h2⟩⟩
  · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · obtain ⟨g, r, h1, -⟩ := (num_iff x).mp h; exact (posn_iff x).mpr ⟨g, r, h1⟩
    · obtain ⟨g, r, h1, -⟩ := (den_iff x).mp h; exact (posn_iff x).mpr ⟨g, r, h1⟩
    · obtain ⟨g, r, h1, -⟩ := (mark_iff x).mp h; exact (posn_iff x).mpr ⟨g, r, h1⟩
  · obtain ⟨hx, hy, hne⟩ := h
    obtain ⟨p, hp⟩ := item_bits_ne x y hx hy hne
    exact ⟨p, hp⟩

end WFs2

end Proof.Red
