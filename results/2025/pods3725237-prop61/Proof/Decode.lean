import Proof.BlkList

/-! # Decoding: a word of `K` without error factor describes a tiling of the corridor -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

variable {B : Type} [Language.wtile.Structure B] [LinearOrder B] [Finite B] [Nonempty B]
  {es : List B} (hs : IsScan es) (hlin : IsLinOrd (WTLe (A := B))) {y0 : B} {rest : List B}
  (hes : es = y0 :: rest)

theorem succ_mod (k N : ℕ) (hN : 0 < N) :
    (k + 1) % N = if k % N = N - 1 then 0 else k % N + 1 := by
  have h1 := Nat.mod_lt k hN
  have h2 := Nat.div_add_mod k N
  split_ifs with h
  · rw [show k + 1 = N * (k / N + 1) by rw [Nat.mul_succ]; omega, Nat.mul_mod_right]
  · rw [show k + 1 = (k % N + 1) + N * (k / N) by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]

theorem oneMark_of (c : B → Bool × Bool) (t : B) (h : OneMarkK c t) : OneMark c t := h

/-- The error-free condition. -/
def NoErr (es : List B) (w : List (Fin 8)) : Prop :=
  ∀ u, u <:+: w → ¬ (Eset es u ∨ (LVset es u ∧ ∀ y, LGset es y u))

include hs hlin in
/-- The structure of the rows. -/
theorem decode_rows {blks : List (Blk B)} (T : ℕ → B) (hlen : 0 < blks.length)
    (h0 : hdK blks 0 = true)
    (hcell : ∀ k < blks.length, CellFacts (hdK blks k) (cdK blks k) (T k))
    (hbound : ∀ k, 0 < k → k < blks.length →
      Bound (AllOnes (cdK blks (k - 1))) (T (k - 1)) (hdK blks k) (T k))
    (hlastA : AllOnes (cdK blks (blks.length - 1)))
    (hno : NoErr es (wd es blks)) :
    (∀ k < blks.length, vC es (cdK blks k) = k % 2 ^ (digs es).length ∧
      (hdK blks k = true ↔ k % 2 ^ (digs es).length = 0)) ∧
    blks.length % 2 ^ (digs es).length = 0 := by
  set N := 2 ^ (digs es).length with hNdef
  have hN : 0 < N := Nat.two_pow_pos _
  have hinc : ∀ k, k + 1 < blks.length → hdK blks (k + 1) = false →
      ¬ IncErr (cdK blks k) (cdK blks (k + 1)) := by
    intro k hk hd hie
    apply hno _ (infix_range es blks k 2 (by omega))
    left; right; left
    refine ⟨startL (hdK blks k), cdK blks k, cdK blks (k + 1), isStart_startL _, ?_, hie⟩
    have e : (List.range' k 2).map (bk blks) = [bk blks k, bk blks (k + 1)] := by
      simp [List.range'_succ]
    have e2 : (bk blks (k + 1)).1 = false := hd
    rw [e]
    simp only [blksWord_cons, blksWord_nil, blkWord, List.append_nil, e2, startL_false,
      List.cons_append]
  have key : ∀ k < blks.length, vC es (cdK blks k) = k % N ∧ (hdK blks k = true ↔ k % N = 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨hb, -, -, hH⟩ := hcell 0 hlen
      refine ⟨?_, by simp [h0]⟩
      rw [Nat.zero_mod]
      exact (zero_iff hs hlin _ hb).mp (hH h0).1
    | succ k ih =>
      intro hk
      obtain ⟨ihv, ihh⟩ := ih (by omega)
      obtain ⟨hb, -, -, hH⟩ := hcell (k + 1) hk
      have hbd := hbound (k + 1) (by omega) hk
      simp only [Nat.add_sub_cancel] at hbd
      have hlt := vC_lt hs hlin (es := es) (cdK blks k)
      rw [succ_mod k N hN]
      cases hd : hdK blks (k + 1)
      · obtain ⟨hno1, -⟩ := hbd.2 hd
        have hne : k % N ≠ N - 1 := by
          intro h
          exact hno1 ((allOnes_iff hs hlin _).mpr (by rw [ihv, h]))
        have := (incErr_iff hs hlin _ _).mp (hinc k hk hd)
        rw [if_neg hno1, ihv, ← hNdef] at this
        simp only [hne, ↓reduceIte]
        exact ⟨by omega, by simp⟩
      · obtain ⟨hon, -⟩ := hbd.1 hd
        have := (allOnes_iff hs hlin _).mp hon
        rw [ihv, ← hNdef] at this
        simp only [this, ↓reduceIte]
        exact ⟨(zero_iff hs hlin _ hb).mp (hH hd).1, by simp⟩
  refine ⟨key, ?_⟩
  have := (allOnes_iff hs hlin _).mp hlastA
  rw [(key _ (by omega)).1, ← hNdef] at this
  have h1 := succ_mod (blks.length - 1) N hN
  rw [show blks.length - 1 + 1 = blks.length by omega, if_pos this] at h1
  exact h1

theorem map_range'_succ {α : Type} (f : ℕ → α) (a n : ℕ) :
    (List.range' a (n + 1)).map f = f a :: (List.range' (a + 1) n).map f := by
  simp [List.range'_succ]

theorem map_range'_concat {α : Type} (f : ℕ → α) (a n : ℕ) :
    (List.range' a (n + 1)).map f = (List.range' a n).map f ++ [f (a + n)] := by
  simp [List.range'_concat]

theorem blksWord_letters (l : List (Blk B)) :
    ∀ ℓ ∈ blksWord es l, isCell ℓ = true ∨ ℓ = LD ∨ ℓ = LH := by
  intro ℓ hℓ
  simp only [blksWord, List.mem_flatMap] at hℓ
  obtain ⟨b, -, hℓ⟩ := hℓ
  simp only [blkWord, List.mem_cons] at hℓ
  rcases hℓ with rfl | hℓ
  · cases b.1 <;> simp
  · left
    have := cellWord_noStart es b.2 ℓ hℓ
    simp only [cellWord, List.mem_map] at hℓ
    obtain ⟨y, -, rfl⟩ := hℓ
    simp

theorem noH_blksWord (l : List (Blk B)) (h : ∀ b ∈ l, b.1 = false) : NoH (blksWord es l) := by
  intro ℓ hℓ
  simp only [blksWord, List.mem_flatMap] at hℓ
  obtain ⟨b, hb, hℓ⟩ := hℓ
  simp only [blkWord, List.mem_cons] at hℓ
  rcases hℓ with rfl | hℓ
  · simp [h b hb]
  · left
    simp only [cellWord, List.mem_map] at hℓ
    obtain ⟨y, -, rfl⟩ := hℓ
    simp

theorem noH_cellWord (c : B → Bool × Bool) : NoH (cellWord es c) := by
  intro ℓ hℓ
  left
  simp only [cellWord, List.mem_map] at hℓ
  obtain ⟨y, -, rfl⟩ := hℓ
  simp

include hs hlin in
/-- **Decoding.** -/
theorem decode {blks : List (Blk B)} (hv : KVflat blks) (hno : NoErr es (wd es blks)) :
    (wideTileData B).CorridorTileable := by
  classical
  obtain ⟨T, hlen, h0, hst, hcell, hbound, hlastA, hlastE, ka, hka, hacc, hnoH⟩ := hv
  obtain ⟨hrows, hLmod⟩ := decode_rows hs hlin T hlen h0 hcell hbound hlastA hno
  set N := 2 ^ (digs es).length with hNdef
  set L := blks.length with hLdef
  have hN : 0 < N := Nat.two_pow_pos _
  have hLN : N ≤ L := by
    rcases Nat.eq_zero_or_pos (L / N) with h | h
    · have := Nat.div_add_mod L N; rw [h, hLmod] at this; omega
    · have := Nat.div_add_mod L N
      rw [hLmod] at this
      nlinarith
  set h := L / N - 1 with hhdef
  have hL : L = (h + 1) * N := by
    have := Nat.div_add_mod L N
    rw [hLmod] at this
    have : 1 ≤ L / N := (Nat.one_le_div_iff hN).mpr hLN
    rw [hhdef, Nat.sub_add_cancel this]
    linarith [Nat.mul_comm N (L / N)]
  have hvS : ∀ s : B → Prop, vS es s < N := fun s => vS_lt hs hlin s
  have hidx : ∀ r s, r ≤ h → r * N + vS es s < L := by
    intro r s hr
    have := hvS s
    rw [hL]
    nlinarith
  have hmodidx : ∀ r s, (r * N + vS es s) % N = vS es s := by
    intro r s
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hvS s)]
  have hset : ∀ k < L, ∀ s : B → Prop, (∀ x, s x → WTDig x) → vS es s = k % N →
      (fun y => (cdK blks k y).1 = true) = s := by
    intro k hk s hs' hv'
    have hb := (hcell k hk).1
    have e : vS es (fun y => (cdK blks k y).1 = true) = vS es s := by
      rw [hv']; exact (hrows k hk).1
    funext y
    exact propext ((vS_eq_iff hs hlin hb hs').mp e y)
  -- the tiling
  let τ : ℕ → WPoint B → WPoint B := fun r x =>
    Sum.elim (fun s => Sum.inr (T (r * N + vS es s))) (fun _ => Sum.inr (T 0)) x
  have hτ : ∀ r s, τ r (Sum.inl s) = Sum.inr (T (r * N + vS es s)) := fun _ _ => rfl
  have hposn := fun x => posn_iff (B := B) x
  refine ⟨h, τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- tiles
    intro k x hk hx
    obtain ⟨s, rfl, hs'⟩ := (hposn x).mp hx
    rw [hτ]
    exact (hcell _ (hidx k s hk)).2.2.1
  · -- the bottom row
    intro x hx
    obtain ⟨s, rfl, hs'⟩ := (hposn x).mp hx
    rw [hτ, minPos_iff hs hlin]
    simp only [zero_mul, zero_add]
    refine ⟨fun ⟨_, h0'⟩ => by rw [h0']; exact hst, fun hnm => ?_⟩
    have hm0 : vS es s ≠ 0 := fun h' => hnm ⟨hs', h'⟩
    set m := vS es s with hmdef
    have hmL : m < L := by have := hvS s; omega
    have hmod : m % N = m := Nat.mod_eq_of_lt (hvS s)
    have hseteq := hset m hmL s hs' (by rw [hmod])
    have hhm : hdK blks m = false := by
      cases hh : hdK blks m
      · rfl
      · exact absurd ((hrows m hmL).2.mp hh) (by rw [hmod]; exact hm0)
    have hne : ∃ y, (cdK blks m y).1 = true := by
      by_contra hc
      simp only [not_exists] at hc
      have := (zero_iff hs hlin _ (hcell m hmL).1).mp (fun y => by simpa using hc y)
      rw [(hrows m hmL).1, hmod] at this
      exact hm0 this
    rw [← hseteq, firstTile_iff hs hlin _ hne _ (hcell m hmL).2.1]
    intro hbad
    apply hno _ (prefix_range es blks (m + 1) (by omega))
    left; right; right
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    refine ⟨cellWord es (cdK blks 0) ++ blksWord es ((List.range' 1 m').map (bk blks)),
      cdK blks m, ?_, ?_, hbad⟩
    · refine NoH.append (noH_cellWord (es := es) _) (noH_blksWord (es := es) _ fun b hb => ?_)
      simp only [List.mem_map, List.mem_range'_1] at hb
      obtain ⟨j, hj, rfl⟩ := hb
      have hjL : j < L := by omega
      cases hh : hdK blks j
      · exact hh
      · have := (hrows j hjL).2.mp hh
        rw [Nat.mod_eq_of_lt (by have := hvS s; omega)] at this
        omega
    · rw [map_range'_succ, hm', map_range'_concat]
      have e0 : bk blks 0 = (true, cdK blks 0) := Prod.ext h0 rfl
      have em : bk blks (1 + m') = (false, cdK blks m) := by
        rw [show 1 + m' = m by omega]; exact Prod.ext hhm rfl
      rw [e0, em]
      simp only [blksWord_cons, blksWord_append, blksWord_nil, blkWord, startL_true, startL_false,
        List.cons_append, List.append_nil, List.append_assoc, zero_add, ← hm']
  · -- left edge
    intro k x hk hmin
    obtain ⟨s, rfl, hs'⟩ := (hposn x).mp hmin.1
    rw [minPos_iff hs hlin] at hmin
    rw [hτ]
    have hi := hidx k s hk
    have hH : hdK blks (k * N + vS es s) = true :=
      (hrows _ hi).2.mpr (by rw [hmodidx, hmin.2])
    exact ((hcell _ hi).2.2.2 hH).2
  · -- right edge
    intro k x hk hmax
    obtain ⟨s, rfl, hs'⟩ := (hposn x).mp hmax.1
    rw [maxPos_iff hs hlin] at hmax
    rw [hτ]
    have hi := hidx k s hk
    by_cases hlast : k * N + vS es s + 1 < L
    · have hH : hdK blks (k * N + vS es s + 1) = true := by
        refine (hrows _ hlast).2.mpr ?_
        rw [hmax.2, ← hNdef, show k * N + (N - 1) + 1 = (k + 1) * N by
          rw [Nat.add_mul, one_mul]; omega]
        exact Nat.mul_mod_left _ _
      have := ((hbound _ (by omega) hlast).1 hH).2
      simp only [Nat.add_sub_cancel] at this
      exact this
    · have : k * N + vS es s = L - 1 := by omega
      rw [this]; exact hlastE
  · -- horizontal neighbours
    intro k x x' hk hsucc
    obtain ⟨s, rfl, hs'⟩ := (hposn x).mp hsucc.1
    obtain ⟨s', rfl, hs''⟩ := (hposn x').mp hsucc.2.1
    rw [succPos_iff hs hlin] at hsucc
    rw [hτ, hτ]
    have hi' := hidx k s' hk
    have e : k * N + vS es s' = k * N + vS es s + 1 := by rw [hsucc.2.2]; omega
    have hH : hdK blks (k * N + vS es s') = false := by
      cases hh : hdK blks (k * N + vS es s')
      · rfl
      · have := (hrows _ hi').2.mp hh
        rw [hmodidx, hsucc.2.2] at this
        omega
    have := ((hbound _ (by omega) hi').2 hH).2
    rw [e] at this ⊢
    simp only [Nat.add_sub_cancel] at this
    exact this
  · -- vertical neighbours
    intro k x hk hx
    obtain ⟨s, rfl, hs'⟩ := (hposn x).mp hx
    rw [hτ, hτ]
    set i := k * N + vS es s with hidef
    have hi := hidx k s (by omega)
    have hi' := hidx (k + 1) s (by omega)
    have e' : (k + 1) * N + vS es s = i + N := by rw [Nat.add_mul, one_mul]; omega
    rw [e'] at hi' ⊢
    by_contra hnv
    apply hno _ (infix_range es blks i (N + 1) (by omega))
    right
    obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have hdec : (List.range' i (N + 1)).map (bk blks) =
        bk blks i :: ((List.range' (i + 1) M).map (bk blks) ++ [bk blks (i + N)]) := by
      rw [map_range'_succ, hM, map_range'_concat, show i + 1 + M = i + (M + 1) by omega]
    set mid := (List.range' (i + 1) M).map (bk blks) with hmid
    set v := blksWord es mid ++ [startL (hdK blks (i + N))] with hvdef
    have hu : blksWord es ((List.range' i (N + 1)).map (bk blks)) =
        startL (hdK blks i) :: (cellWord es (cdK blks i) ++ v ++ cellWord es (cdK blks (i + N))) := by
      rw [hdec]
      simp only [blksWord_cons, blksWord_append, blksWord_nil, blkWord, List.append_nil, hvdef,
        List.cons_append, List.append_assoc, List.singleton_append, List.nil_append]
    have hcount : v.count LH = 1 := by
      have e1 : v.count LH = (blksWord es ((List.range' (i + 1) N).map (bk blks))).count LH := by
        rw [hvdef, List.count_append, hM, map_range'_concat, blksWord_append, List.count_append,
          ← hM, ← hmid, show i + 1 + M = i + N by omega]
        congr 1
        simp only [blksWord_cons, blksWord_nil, List.append_nil, count_H_blkWord]
        show List.count LH [startL (bk blks (i + N)).1] = if (bk blks (i + N)).1 = true then 1 else 0
        cases (bk blks (i + N)).1 <;> decide
      rw [e1, count_H_blksWord, List.filter_map, List.length_map]
      refine Eq.trans ?_ (count_mult N hN (i + 1))
      congr 1
      apply List.filter_congr
      intro j hj
      rw [List.mem_range'_1] at hj
      have hjL : j < L := by omega
      simp only [Function.comp, bk]
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact (hrows j hjL).2
    have hshape : ShapeV v := by
      refine shapeV_of_count v (fun ℓ hℓ => ?_) hcount ?_
        ⟨blksWord es mid, startL (hdK blks (i + N)), rfl, isStart_startL _⟩
      · rw [hvdef, List.mem_append, List.mem_singleton] at hℓ
        rcases hℓ with hℓ | rfl
        · exact blksWord_letters (es := es) mid ℓ hℓ
        · cases hdK blks (i + N) <;> simp
      · rcases M with _ | M
        · exact ⟨startL (hdK blks (i + N)), [], by simp [hvdef, hmid], isStart_startL _⟩
        · rw [hvdef, hmid, map_range'_succ]
          exact ⟨startL (bk blks (i + 1)).1, cellWord es (bk blks (i + 1)).2 ++
            (blksWord es ((List.range' (i + 1 + 1) M).map (bk blks)) ++
              [startL (hdK blks (i + N))]), by simp [blkWord], isStart_startL _⟩
    have hseti := hset i hi s hs' (by rw [hmodidx])
    have hseti' := hset (i + N) hi' s hs' (by rw [Nat.add_mod_right, hmodidx])
    refine ⟨Or.inr ⟨startL (hdK blks i), cdK blks i, v, cdK blks (i + N), T i, T (i + N),
      isStart_startL _, hu, hshape, (hcell i hi).2.1, (hcell _ hi').2.1, hnv⟩, fun y => ?_⟩
    refine Or.inr ⟨startL (hdK blks i), cdK blks i, v, cdK blks (i + N), isStart_startL _, hu,
      hshape, ?_⟩
    have h1 : ((cdK blks i y).1 = true) = s y := congrFun hseti y
    have h2 : ((cdK blks (i + N) y).1 = true) = s y := congrFun hseti' y
    rw [Bool.eq_iff_iff, h1, ← h2]
  · -- acceptance
    have hring : (h + 1) * N = h * N + N := by ring
    have hka' : h * N ≤ ka := by
      by_contra hc
      have hH : hdK blks (h * N) = true := (hrows _ (by omega)).2.mpr
        (Nat.mul_mod_left _ _)
      rw [hnoH (h * N) (by omega) (by omega)] at hH
      cases hH
    obtain ⟨s, hs', hsv⟩ := exists_vS hs hlin (ka - h * N) (by rw [← hNdef]; omega)
    refine ⟨Sum.inl s, (hposn _).mpr ⟨s, rfl, hs'⟩, ?_⟩
    rw [hτ, hsv, show h * N + (ka - h * N) = ka by omega]
    exact hacc

end Proof
