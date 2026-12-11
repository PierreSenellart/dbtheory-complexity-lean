import Proof.Decode

/-! # Encoding: a tiling of the corridor gives a word of `K` without error factor -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

variable {B : Type} [Language.wtile.Structure B] [LinearOrder B] [Finite B] [Nonempty B]
  {es : List B} (hs : IsScan es) (hlin : IsLinOrd (WTLe (A := B))) {y0 : B} {rest : List B}
  (hes : es = y0 :: rest)

/-- Multiples of `N` in `m` blocks of `N` consecutive integers. -/
theorem count_mult_mul (N : ℕ) (hN : 0 < N) (a : ℕ) :
    ∀ m, ((List.range' a (N * m)).filter fun j => decide (j % N = 0)).length = m
  | 0 => by simp
  | m + 1 => by
    rw [show N * (m + 1) = N * m + N by ring, ← List.range'_append_1, List.filter_append,
      List.length_append, count_mult_mul N hN a m, count_mult N hN]

include hs hlin in
theorem exists_addr (i : ℕ) : ∃ s : B → Prop, (∀ x, s x → WTDig x) ∧
    vS es s = i % 2 ^ (digs es).length :=
  exists_vS hs hlin _ (Nat.mod_lt _ (Nat.two_pow_pos _))

/-- The address of the `k`-th cell of a row. -/
noncomputable def addr (hs : IsScan es) (hlin : IsLinOrd (WTLe (A := B))) (k : ℕ) : B → Prop :=
  Classical.choose (exists_addr hs hlin k)

theorem addr_spec (k : ℕ) : (∀ x, addr hs hlin k x → WTDig x) ∧
    vS es (addr hs hlin k) = k % 2 ^ (digs es).length :=
  Classical.choose_spec (exists_addr hs hlin k)

/-- The tile of a point of the tiling (a default for addresses). -/
def tileOf (d : B) : WPoint B → B := Sum.elim (fun _ => d) id

section Enc

variable (h : ℕ) (τ : ℕ → WPoint B → WPoint B)

/-- The tile of the `k`-th cell. -/
noncomputable def encT (k : ℕ) : B :=
  tileOf y0 (τ (k / 2 ^ (digs es).length) (Sum.inl (addr hs hlin k)))

open Classical in
/-- The cells of the `k`-th block. -/
noncomputable def encC (k : ℕ) : B → Bool × Bool := fun y =>
  (decide (addr hs hlin k y), decide (y = encT hs hlin (y0 := y0) τ k))

/-- The `k`-th block. -/
noncomputable def encB (k : ℕ) : Blk B := (decide (k % 2 ^ (digs es).length = 0), encC hs hlin (y0 := y0) τ k)

/-- The blocks. -/
noncomputable def encBlks : List (Blk B) :=
  (List.range' 0 ((h + 1) * 2 ^ (digs es).length)).map (encB hs hlin (y0 := y0) τ)

theorem encBlks_length : (encBlks hs hlin (y0 := y0) h τ).length = (h + 1) * 2 ^ (digs es).length := by
  simp [encBlks]

theorem bk_encBlks {k : ℕ} (hk : k < (h + 1) * 2 ^ (digs es).length) :
    bk (encBlks hs hlin (y0 := y0) h τ) k = encB hs hlin (y0 := y0) τ k := by
  simp [encBlks, bk, List.getElem?_map, List.getElem?_range', hk]

theorem tile_inr {p : WPoint B} (hp : (wideTileData B).Tile p) : ∃ t, p = Sum.inr t ∧ WTTile t := by
  rcases p with s | t
  · simp [wideTileData, wpMark] at hp
  · exact ⟨t, rfl, hp⟩

variable {h τ}

theorem vC_encC (k : ℕ) : vC es (encC hs hlin (y0 := y0) τ k) = k % 2 ^ (digs es).length := by
  unfold vC encC
  simp only [decide_eq_true_eq]
  exact (addr_spec hs hlin k).2

end Enc

theorem prev_mod_zero (k N : ℕ) (hN : 0 < N) (hk : 0 < k) (h0 : k % N = 0) :
    (k - 1) % N = N - 1 ∧ (k - 1) / N + 1 = k / N := by
  have hd := Nat.div_add_mod k N
  rw [h0, add_zero] at hd
  have hq : 1 ≤ k / N := by
    by_contra hc
    have : k / N = 0 := Nat.lt_one_iff.mp (not_le.mp hc)
    rw [this, mul_zero] at hd; omega
  have hm : N ≤ N * (k / N) := Nat.le_mul_of_pos_right N hq
  have := (Nat.div_mod_unique hN (a := k - 1) (d := k / N - 1) (c := N - 1)).mpr
    ⟨by rw [Nat.mul_sub_one]; omega, by omega⟩
  exact ⟨this.2, by rw [this.1]; omega⟩

theorem prev_mod_ne (k N : ℕ) (hN : 0 < N) (h0 : k % N ≠ 0) :
    (k - 1) % N + 1 = k % N ∧ (k - 1) / N = k / N := by
  have hd := Nat.div_add_mod k N
  have hlt := Nat.mod_lt k hN
  have := (Nat.div_mod_unique hN (a := k - 1) (d := k / N) (c := k % N - 1)).mpr ⟨by omega, by omega⟩
  exact ⟨by rw [this.2]; omega, this.1⟩

section EncK

variable {h : ℕ} {τ : ℕ → WPoint B → WPoint B} (hcor : (wideTileData B).IsCorridor h τ)
include hs hlin hcor

theorem enc_tile {k : ℕ} (hk : k < (h + 1) * 2 ^ (digs es).length) :
    τ (k / 2 ^ (digs es).length) (Sum.inl (addr hs hlin k)) = Sum.inr (encT hs hlin (y0 := y0) τ k) ∧
      WTTile (encT hs hlin (y0 := y0) τ k) := by
  have hN : 0 < 2 ^ (digs es).length := Nat.two_pow_pos _
  have hr : k / 2 ^ (digs es).length ≤ h :=
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hN).mpr hk)
  obtain ⟨t, ht, htile⟩ := tile_inr (hcor.1 _ _ hr ((posn_iff _).mpr ⟨_, rfl, (addr_spec hs hlin k).1⟩))
  refine ⟨?_, ?_⟩ <;> simp only [encT, ht, tileOf, Sum.elim_inr, id] <;> exact htile

theorem enc_kv : KVflat (encBlks hs hlin (y0 := y0) h τ) := by
  classical
  obtain ⟨htile, hfirst, hedgeL, hedgeR, hhoriz, hvert, hacc⟩ := hcor
  set N := 2 ^ (digs es).length with hNdef
  have hN : 0 < N := Nat.two_pow_pos _
  set L := (h + 1) * N with hLdef
  have hring : L = h * N + N := by rw [hLdef]; ring
  have hlen : (encBlks hs hlin (y0 := y0) h τ).length = L := encBlks_length hs hlin h τ
  have hrow : ∀ k < L, k / N ≤ h := fun k hk =>
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hN).mpr hk)
  have hhd : ∀ k < L, hdK (encBlks hs hlin (y0 := y0) h τ) k = decide (k % N = 0) := by
    intro k hk
    show (bk _ k).1 = _
    rw [bk_encBlks hs hlin h τ hk]; rfl
  have hcd : ∀ k < L, cdK (encBlks hs hlin (y0 := y0) h τ) k = encC hs hlin (y0 := y0) τ k := by
    intro k hk
    show (bk _ k).2 = _
    rw [bk_encBlks hs hlin h τ hk]; rfl
  have hpos : ∀ k, ∀ x, addr hs hlin k x → WTDig x := fun k => (addr_spec hs hlin k).1
  have hvs : ∀ k, vS es (addr hs hlin k) = k % N := fun k => (addr_spec hs hlin k).2
  have hτ : ∀ k < L, τ (k / N) (Sum.inl (addr hs hlin k)) = Sum.inr (encT hs hlin (y0 := y0) τ k) ∧
      WTTile (encT hs hlin (y0 := y0) τ k) := fun k hk =>
    enc_tile hs hlin (y0 := y0) ⟨htile, hfirst, hedgeL, hedgeR, hhoriz, hvert, hacc⟩ hk
  have hvc : ∀ k, vC es (encC hs hlin (y0 := y0) τ k) = k % N := fun k => vC_encC hs hlin (τ := τ) k
  have hLmod : L % N = 0 := by rw [hLdef]; exact Nat.mul_mod_left _ _
  have hL0 : 0 < L := by positivity
  have hzero : ∀ k, k % N = 0 → ∀ y, ¬ addr hs hlin k y := by
    intro k hk y hy
    have := (vS_eq_iff hs hlin (s := addr hs hlin k) (t := fun _ => False) (hpos k)
      (fun _ (h : False) => h.elim)).mp (by
      rw [hvs, hk]; symm; classical
      unfold vS; exact (valL_zero_iff _ _).mpr fun d _ => by simp) y
    exact this.mp hy
  refine ⟨encT hs hlin (y0 := y0) τ, by rw [hlen]; positivity, ?_, ?_, fun k hk => ?_,
    fun k hk0 hk => ?_, ?_, ?_, ?_⟩
  · rw [hhd 0 (by rw [hlen] at *; positivity)]; simp
  · have := (hfirst (Sum.inl (addr hs hlin 0)) ((posn_iff _).mpr ⟨_, rfl, hpos 0⟩)).1
      ((minPos_iff hs hlin _).mpr ⟨hpos 0, by rw [hvs]; simp⟩)
    have h0τ := (hτ 0 (by positivity)).1
    rw [Nat.zero_div] at h0τ
    rw [h0τ] at this
    exact this
  · rw [hlen] at hk
    rw [hhd k hk, hcd k hk]
    refine ⟨fun y hy => hpos k y (by simpa [encC] using hy), ⟨by simp [encC], fun z hz => by
      simpa [encC] using hz⟩, (hτ k hk).2, fun h0 => ⟨fun y => by simp [encC, hzero k (by simpa
        using h0) y], ?_⟩⟩
    have := hedgeL (k / N) (Sum.inl (addr hs hlin k)) (hrow k hk)
      ((minPos_iff hs hlin _).mpr ⟨hpos k, by rw [hvs]; simpa using h0⟩)
    rw [(hτ k hk).1] at this
    exact this
  · rw [hlen] at hk
    rw [hhd k hk, hcd (k - 1) (by omega)]
    by_cases hm : k % N = 0
    · obtain ⟨hpm, hpd⟩ := prev_mod_zero k N hN hk0 hm
      refine ⟨fun _ => ⟨(allOnes_iff hs hlin _).mpr (by rw [hvc, hpm]), ?_⟩,
        fun h' => absurd h' (by simp [hm])⟩
      have := hedgeR ((k - 1) / N) (Sum.inl (addr hs hlin (k - 1))) (hrow (k - 1) (by omega))
        ((maxPos_iff hs hlin _).mpr ⟨hpos _, by rw [hvs, hpm]⟩)
      rw [(hτ (k - 1) (by omega)).1] at this
      exact this
    · obtain ⟨hpm, hpd⟩ := prev_mod_ne k N hN hm
      have hlt := Nat.mod_lt k hN
      refine ⟨fun h' => absurd h' (by simp [hm]), fun _ => ⟨fun hao => ?_, ?_⟩⟩
      · have := (allOnes_iff hs hlin _).mp hao
        rw [hvc] at this
        omega
      · have := hhoriz (k / N) (Sum.inl (addr hs hlin (k - 1))) (Sum.inl (addr hs hlin k))
          (hrow k hk) ((succPos_iff hs hlin _ _).mpr ⟨hpos _, hpos _, by rw [hvs, hvs]; omega⟩)
        rw [← hpd, (hτ (k - 1) (by omega)).1, hpd, (hτ k hk).1] at this
        exact this
  · rw [hlen, hcd (L - 1) (by omega)]
    exact (allOnes_iff hs hlin _).mpr (by rw [hvc, (prev_mod_zero L N hN hL0 hLmod).1])
  · rw [hlen]
    have := hedgeR ((L - 1) / N) (Sum.inl (addr hs hlin (L - 1))) (hrow (L - 1) (by omega))
      ((maxPos_iff hs hlin _).mpr ⟨hpos _, by rw [hvs, (prev_mod_zero L N hN hL0 hLmod).1]⟩)
    rw [(hτ (L - 1) (by omega)).1] at this
    exact this
  · obtain ⟨x, hx, hax⟩ := hacc
    obtain ⟨s, rfl, hs'⟩ := (posn_iff x).mp hx
    have hi : vS es s < N := vS_lt hs hlin s
    set k := h * N + vS es s with hkdef
    have hk : k < L := by omega
    have hkm : k % N = vS es s := by
      rw [hkdef, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    have hkd : k / N = h := by
      rw [hkdef, Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hi, zero_add]
    have haddr : addr hs hlin k = s := by
      funext y
      exact propext ((vS_eq_iff hs hlin (hpos k) hs').mp (by rw [hvs, hkm]) y)
    have := (hτ k hk).1
    rw [hkd, haddr] at this
    rw [this] at hax
    refine ⟨k, by rw [hlen]; exact hk, hax, fun j hj1 hj2 => ?_⟩
    rw [hlen] at hj2
    rw [hhd j hj2]
    have : j % N = j - h * N := by
      rw [show j = (j - h * N) + h * N by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [decide_eq_false_iff_not]
    omega

end EncK

theorem drop_range' (a n k : ℕ) : (List.range' a n).drop k = List.range' (a + k) (n - k) := by
  induction k generalizing a n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n => rw [List.range'_succ, List.drop_succ_cons, ih]; congr 1 <;> omega

omit [LinearOrder B] [Finite B] [Nonempty B] in
/-- A factor starting with a start letter begins at a block. -/
theorem infix_start (blks : List (Blk B)) {S : Fin 8} {x : List (Fin 8)} (hS : isStart S = true)
    (hu : S :: x <:+: wd es blks) :
    ∃ k < blks.length, ∃ q, blksWord es (blks.drop k) ++ [LBang] = S :: x ++ q := by
  obtain ⟨p, q, hpq⟩ := hu
  rcases p with _ | ⟨ℓ, p'⟩
  · simp only [wd, List.nil_append, List.cons_append, List.cons.injEq] at hpq
    have h1 := hpq.1
    subst h1
    simp [isStart, LDol, LH, LD] at hS
  · simp only [wd, List.cons_append, List.cons.injEq, List.append_assoc] at hpq
    obtain ⟨-, hpq⟩ := hpq
    obtain ⟨k, hk, hp'⟩ := align_prefix es [LBang] (by simp [isStart, LBang, LH, LD]) blks p' S
      (x ++ q) hS (by rw [← hpq])
    refine ⟨k, hk, q, ?_⟩
    have e2 : blksWord es blks = blksWord es (blks.take k) ++ blksWord es (blks.drop k) := by
      rw [← blksWord_append, List.take_append_drop]
    rw [e2, hp', List.append_assoc] at hpq
    have := List.append_cancel_left hpq
    simpa using this.symm

omit [LinearOrder B] [Finite B] [Nonempty B] in
theorem drop_cons (blks : List (Blk B)) {k : ℕ} (hk : k < blks.length) :
    blks.drop k = bk blks k :: blks.drop (k + 1) := by
  rw [List.drop_eq_getElem_cons hk]
  simp [bk, List.getElem?_eq_getElem hk]

theorem dol_not_mem (l : List (Blk B)) : LDol ∉ blksWord es l ++ [LBang] := by
  intro h
  rw [List.mem_append] at h
  rcases h with h | h
  · rcases blksWord_letters (es := es) l LDol h with h | h | h <;> revert h <;> decide
  · simp [LDol, LBang] at h

include hs in
theorem decomp_unique {S S' : Fin 8} {c1 c2 c1' c2' : B → Bool × Bool} {v v' : List (Fin 8)}
    (h : S :: (cellWord es c1 ++ v ++ cellWord es c2) = S' :: (cellWord es c1' ++ v' ++ cellWord es c2')) :
    c1 = c1' ∧ c2 = c2' := by
  simp only [List.cons.injEq] at h
  obtain ⟨-, h⟩ := h
  have h2 := List.append_inj' h (by rw [cellWord_length, cellWord_length])
  have h1 := List.append_inj h2.1 (by rw [cellWord_length, cellWord_length])
  exact ⟨cellWord_inj es hs.mem h1.1, cellWord_inj es hs.mem h2.2⟩

section EncNo

variable {h : ℕ} {τ : ℕ → WPoint B → WPoint B} (hcor : (wideTileData B).IsCorridor h τ)
include hs hlin hcor

theorem enc_noErr : NoErr es (wd es (encBlks hs hlin (y0 := y0) h τ)) := by
  classical
  have hcor' := hcor
  obtain ⟨htile, hfirst, hedgeL, hedgeR, hhoriz, hvert, hacc⟩ := hcor
  set N := 2 ^ (digs es).length with hNdef
  have hN : 0 < N := Nat.two_pow_pos _
  set blks := encBlks hs hlin (y0 := y0) h τ with hblks
  set L := (h + 1) * N with hLdef
  have hlen : blks.length = L := encBlks_length hs hlin h τ
  have hbk : ∀ k < L, bk blks k = encB hs hlin (y0 := y0) τ k := fun k hk => bk_encBlks hs hlin h τ hk
  have hpos : ∀ k, ∀ x, addr hs hlin k x → WTDig x := fun k => (addr_spec hs hlin k).1
  have hvs : ∀ k, vS es (addr hs hlin k) = k % N := fun k => (addr_spec hs hlin k).2
  have hvc : ∀ k, vC es (encC hs hlin (y0 := y0) τ k) = k % N := fun k => vC_encC hs hlin (τ := τ) k
  have hτ : ∀ k < L, τ (k / N) (Sum.inl (addr hs hlin k)) = Sum.inr (encT hs hlin (y0 := y0) τ k) ∧
      WTTile (encT hs hlin (y0 := y0) τ k) := fun k hk => enc_tile hs hlin (y0 := y0) hcor' hk
  have hrow : ∀ k < L, k / N ≤ h := fun k hk =>
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hN).mpr hk)
  have hbits : ∀ k, (fun y => (encC hs hlin (y0 := y0) τ k y).1 = true) = addr hs hlin k := by
    intro k; funext y; simp [encC]
  have hmark : ∀ k t, OneMark (encC hs hlin (y0 := y0) τ k) t → t = encT hs hlin (y0 := y0) τ k := by
    intro k t ht
    have := ht.1
    simpa [encC] using this
  have hcell : ∀ k, k < L → (bk blks k).1 = decide (k % N = 0) ∧
      (bk blks k).2 = encC hs hlin (y0 := y0) τ k := by
    intro k hk
    rw [hbk k hk]
    exact ⟨rfl, rfl⟩
  have hdt : ∀ a j, a + j ≤ L → (blks.drop a).take j = (List.range' a j).map (encB hs hlin (y0 := y0) τ) := by
    intro a j haj
    rw [hblks, encBlks, ← List.map_drop, ← List.map_take, drop_range', zero_add,
      List.take_range'_of_length_ge (by rw [← hNdef, ← hLdef]; omega)]
  have hcnt : ∀ a j, a + j ≤ L →
      (blksWord es ((blks.drop a).take j)).count LH =
        ((List.range' a j).filter fun i => decide (i % N = 0)).length := by
    intro a j haj
    rw [hdt a j haj, count_H_blksWord, List.filter_map, List.length_map]
    rfl
  have hL0 : 0 < L := by positivity
  have hb0 : blks = bk blks 0 :: blks.drop 1 := by
    rw [← drop_cons blks (k := 0) (by omega), List.drop_zero]
  intro u hu hM
  rcases hM with (rfl | ⟨S, c1, c2, hS, rfl, hie⟩ | ⟨mid, c, hmid, rfl, hbad⟩) | ⟨hV, hG⟩
  · -- `$!` is not a factor
    obtain ⟨p, q, hpq⟩ := hu
    rcases p with _ | ⟨ℓ, p'⟩
    · simp only [wd, List.nil_append, List.cons_append, List.cons.injEq] at hpq
      obtain ⟨-, hpq⟩ := hpq
      rw [hb0] at hpq
      simp only [blksWord_cons, blkWord, List.cons_append, List.cons.injEq] at hpq
      have := hpq.1
      cases hb : (bk blks 0).1 <;> rw [hb] at this <;> revert this <;> decide
    · simp only [wd, List.cons_append, List.cons.injEq, List.append_assoc] at hpq
      exact dol_not_mem (es := es) blks (by rw [← hpq.2]; simp)
  · -- increment errors
    obtain ⟨k, hk, q, hq⟩ := infix_start blks hS hu
    rw [hlen] at hk
    rw [drop_cons blks (by omega)] at hq
    obtain ⟨-, h1, h2⟩ := align_block es hs.mem [LBang] _ _ S c1 (LD :: (cellWord es c2 ++ q))
      (hq.trans (by simp))
    by_cases hk1 : k + 1 < L
    · rw [drop_cons blks (by omega)] at h2
      obtain ⟨h3, h4, -⟩ := align_block es hs.mem [LBang] _ _ _ _ q h2.symm
      have e1 : c1 = encC hs hlin (y0 := y0) τ k := h1.symm.trans (hcell k hk).2
      have e2 : c2 = encC hs hlin (y0 := y0) τ (k + 1) := h4.symm.trans (hcell (k + 1) hk1).2
      subst e1 e2
      have hb : (bk blks (k + 1)).1 = false := by
        cases hh : (bk blks (k + 1)).1
        · rfl
        · rw [hh] at h3; exact absurd h3 (by decide)
      have hb' := (hcell (k + 1) hk1).1
      rw [hb] at hb'
      have hne : (k + 1) % N ≠ 0 := by simpa using hb'.symm
      obtain ⟨hpm, -⟩ := prev_mod_ne (k + 1) N hN hne
      simp only [Nat.add_sub_cancel] at hpm
      apply (incErr_iff hs hlin _ _).mpr ?_ hie
      rw [hvc, hvc, if_neg]
      · omega
      · intro hao
        have := (allOnes_iff hs hlin _).mp hao
        rw [hvc] at this
        have := Nat.mod_lt (k + 1) hN
        omega
    · have : blks.drop (k + 1) = [] := List.drop_eq_nil_of_le (by rw [hlen]; omega)
      rw [this] at h2
      simp only [blksWord_nil, List.nil_append, List.cons.injEq] at h2
      exact absurd h2.1 (by decide)
  · -- bottom-row errors
    obtain ⟨p, q, hpq⟩ := hu
    rcases p with _ | ⟨ℓ, p'⟩
    swap
    · simp only [wd, List.cons_append, List.cons.injEq, List.append_assoc] at hpq
      exact dol_not_mem (es := es) blks (by rw [← hpq.2]; simp)
    simp only [wd, List.nil_append, List.cons_append, List.cons.injEq] at hpq
    obtain ⟨-, hpq⟩ := hpq
    rw [hb0, blksWord_cons, blkWord] at hpq
    simp only [List.cons_append, List.cons.injEq, List.append_assoc] at hpq
    obtain ⟨-, hpq⟩ := hpq
    obtain ⟨mid', rfl, h2⟩ := no_start_split (cellWord_noStart es _) (by decide : isStart LD = true)
      hpq.symm
    obtain ⟨j, hj, hmid'⟩ := align_prefix es [LBang] (by simp [isStart, LBang, LH, LD])
      (blks.drop 1) mid' LD (cellWord es c ++ q) (by decide) h2
    rw [List.length_drop, hlen] at hj
    have e2 : blksWord es (blks.drop 1) = blksWord es ((blks.drop 1).take j) ++
        blksWord es ((blks.drop 1).drop j) := by
      rw [← blksWord_append, List.take_append_drop]
    rw [e2, hmid', List.append_assoc] at h2
    have h3 := (List.append_cancel_left h2)
    rw [List.drop_drop, drop_cons blks (k := 1 + j) (by omega)] at h3
    obtain ⟨h4, h5, -⟩ := align_block es hs.mem [LBang] _ _ LD c q h3
    set m := 1 + j with hm
    have hcm : c = encC hs hlin (y0 := y0) τ m := h5.symm.trans (hcell m (by omega)).2
    subst hcm
    have hbm : (bk blks m).1 = false := by
      cases hh : (bk blks m).1
      · rfl
      · rw [hh] at h4; exact absurd h4 (by decide)
    have hmN : m % N ≠ 0 := by
      have := (hcell m (by omega)).1
      rw [hbm] at this
      simpa using this.symm
    have hnoH : NoH (blksWord es ((blks.drop 1).take j)) := by
      rw [← hmid']; exact fun ℓ h => hmid ℓ (by simp [h])
    have hc0 := hcnt 1 j (by omega)
    rw [hnoH.count, eq_comm, List.length_eq_zero_iff, List.filter_eq_nil_iff] at hc0
    have hmlt : m < N := by
      by_contra hc
      by_cases hNj : N ≤ j
      · exact hc0 N (List.mem_range'_1.mpr ⟨by omega, by omega⟩) (by simp)
      · have : m = N := by omega
        rw [this, Nat.mod_self] at hmN; exact hmN rfl
    have hmm : m % N = m := Nat.mod_eq_of_lt hmlt
    have hmd : m / N = 0 := Nat.div_eq_of_lt hmlt
    have hft := (hfirst (Sum.inl (addr hs hlin m)) ((posn_iff _).mpr ⟨_, rfl, hpos m⟩)).2
      (fun hmin => by
        have := ((minPos_iff hs hlin _).mp hmin).2
        rw [hvs, hmm] at this; omega)
    have hτm := (hτ m (by omega)).1
    rw [hmd] at hτm
    rw [hτm, ← hbits m] at hft
    have hne : ∃ y, (encC hs hlin (y0 := y0) τ m y).1 = true := by
      by_contra hc
      simp only [not_exists, Bool.not_eq_true] at hc
      have := (zero_iff hs hlin _ (fun y hy => hpos m y (by simpa [encC] using hy))).mp hc
      rw [hvc, hmm] at this; omega
    exact (firstTile_iff hs hlin _ hne _ ⟨by simp [encC], fun z hz => by simpa [encC] using hz⟩).mp
      hft hbad
  · -- vertical errors
    rcases hV with rfl | ⟨S, c1, v, c2, t1, t2, hS, rfl, hv, hm1, hm2, hnv⟩
    · rcases hG y0 with h' | ⟨S', c1', v', c2', hS', h', -⟩
      · exact absurd h' (by decide)
      · simp only [List.cons.injEq] at h'
        rw [← h'.1] at hS'; exact absurd hS' (by decide)
    -- the two blocks have the same address
    have hsame : ∀ y, (c1 y).1 = (c2 y).1 := by
      intro y
      rcases hG y with h' | ⟨S', c1', v', c2', hS', h', -, hb⟩
      · simp only [List.cons.injEq] at h'
        rw [h'.1] at hS; exact absurd hS (by decide)
      · obtain ⟨rfl, rfl⟩ := decomp_unique hs h'
        exact hb
    -- alignment
    obtain ⟨k, hk, q, hq⟩ := infix_start blks hS hu
    rw [hlen] at hk
    rw [drop_cons blks (by omega)] at hq
    obtain ⟨-, h1, h2⟩ := align_block es hs.mem [LBang] _ _ S c1 (v ++ (cellWord es c2 ++ q))
      (hq.trans (by simp))
    obtain ⟨v0, S', rfl, hS'⟩ := shapeV_last hv
    obtain ⟨j, hj, hv0⟩ := align_prefix es [LBang] (by simp [isStart, LBang, LH, LD])
      (blks.drop (k + 1)) v0 S' (cellWord es c2 ++ q) hS' (by rw [← h2]; simp)
    rw [List.length_drop, hlen] at hj
    have e2 : blksWord es (blks.drop (k + 1)) = blksWord es ((blks.drop (k + 1)).take j) ++
        blksWord es ((blks.drop (k + 1)).drop j) := by
      rw [← blksWord_append, List.take_append_drop]
    rw [e2, hv0] at h2
    simp only [List.append_assoc, List.singleton_append] at h2
    have h3 := (List.append_cancel_left h2).symm
    rw [List.drop_drop, drop_cons blks (k := k + 1 + j) (by omega)] at h3
    obtain ⟨h4, h5, -⟩ := align_block es hs.mem [LBang] _ _ S' c2 q (by rw [← h3])
    set k' := k + 1 + j with hk'
    have hc1 : c1 = encC hs hlin (y0 := y0) τ k := h1.symm.trans (hcell k hk).2
    have hc2 : c2 = encC hs hlin (y0 := y0) τ k' := h5.symm.trans (hcell k' (by omega)).2
    subst hc1 hc2
    -- equal residues
    have hres : k % N = k' % N := by
      rw [← hvc, ← hvc]
      unfold vC
      congr 1
      funext y
      rw [hsame y]
    -- exactly one row start in between
    have hcount := count_of_shapeV hv
    rw [List.count_append, hv0, hcnt (k + 1) j (by omega)] at hcount
    have hS'k : S' = startL (bk blks k').1 := h4.symm
    rw [hS'k, (hcell k' (by omega)).1] at hcount
    have hc2' : ((List.range' (k + 1) (j + 1)).filter fun i => decide (i % N = 0)).length = 1 := by
      rw [List.range'_concat, List.filter_append, List.length_append]
      simp only [Nat.one_mul]
      rw [show k + 1 + j = k' from rfl]
      convert hcount using 2
      by_cases hz : k' % N = 0 <;> simp [hz, startL, LH, LD]
    have hdiv : (j + 1) % N = 0 := by
      have := Nat.sub_mod_eq_zero_of_mod_eq hres.symm
      rwa [show k' - k = j + 1 by omega] at this
    obtain ⟨m', hm'⟩ : ∃ m', j + 1 = N * m' := ⟨(j + 1) / N, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)).symm⟩
    rw [hm', count_mult_mul N hN] at hc2'
    rw [hc2', mul_one] at hm'
    -- the two cells are one above the other
    have hk'v : k' = k + N := by omega
    have hr : k / N < h := by
      have := hrow k' (by omega)
      rw [hk'v, Nat.add_div_right _ hN] at this
      omega
    have haddr : addr hs hlin k' = addr hs hlin k := by
      funext y
      exact propext ((vS_eq_iff hs hlin (hpos k') (hpos k)).mp (by rw [hvs, hvs, hres]) y)
    have hv' := hvert (k / N) (Sum.inl (addr hs hlin k)) hr ((posn_iff _).mpr ⟨_, rfl, hpos k⟩)
    have hτ1 := (hτ k hk).1
    have hτ2 := (hτ k' (by omega)).1
    rw [haddr, hk'v, Nat.add_div_right _ hN, ← hk'v] at hτ2
    rw [hτ1, hτ2] at hv'
    rw [hmark k t1 hm1, hmark k' t2 hm2] at hnv
    exact hnv hv'

end EncNo

end Proof
