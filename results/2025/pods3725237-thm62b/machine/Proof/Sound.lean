import Proof.Succ

/-!
# Soundness: a candidate word without error factor encodes a run
-/

namespace Red

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

section Pats

variable {rl : Rules Γ} {N : ℕ}

theorem fPats_U {γ : Γ} (h : ¬ rl.U γ) : cellP (bitsP N) γ ∈ fPats rl N := by
  simp only [fPats, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨γ, mem_notUL.2 h, rfl⟩))))))

theorem fPats_H {γ γ' : Γ} (h : ¬ rl.H γ γ') :
    cellP (bitsP N) γ ++ cellP (bitsP N) γ' ∈ fPats rl N := by
  simp only [fPats, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
    ⟨(γ, γ'), mem_badHL.2 h, rfl⟩))))))

theorem fPats_D0 {γ : Γ} (h : ¬ rl.D γ) : cellP (zeroP N) γ ∈ fPats rl N := by
  simp only [fPats, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨γ, mem_notDL.2 h, rfl⟩)))))

theorem fPats_D1 {γ : Γ} (h : ¬ rl.D γ) : cellP (oneP N) γ ∈ fPats rl N := by
  simp only [fPats, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨γ, mem_notDL.2 h, rfl⟩))))

theorem fPats_first {i : ℕ} (hi : i < N) : firstP N i ∈ fPats rl N := by
  simp only [fPats, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩)))

theorem fPats_last {i : ℕ} (hi : i < N) : lastP N Γ i ∈ fPats rl N := by
  simp only [fPats, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩))

theorem fPats_succ {P : List (List ℕ)} (h : P ∈ succPats N Γ) : P ∈ fPats rl N := by
  simp only [fPats, List.mem_append]
  exact Or.inl (Or.inr h)

end Pats

theorem firstP_eq (N i : ℕ) : firstP N i = [5] :: [4] :: nextP i true := by
  simp [firstP, nextP, bitL, b1]

theorem lastP_eq (N i : ℕ) : lastP N Γ i = [4] :: (bitjP N i false ++ (anyCodeP Γ ++ [[5]])) := by
  simp [lastP, bitjP, bitL, b0]

theorem take_drop_app {α : Type} (l X : List α) (k : ℕ) : l.take k ++ (l.drop k ++ X) = l ++ X := by
  rw [← List.append_assoc, List.take_append_drop]

theorem rowW_drop_cons {R : List (List Ltr × Γ)} {c : ℕ} (hc : c < R.length) :
    rowW (R.drop c) = cellW R[c].1 R[c].2 ++ rowW (R.drop (c + 1)) := by
  rw [List.drop_eq_getElem_cons hc, rowW_cons]

theorem not_all_b0 {N : ℕ} {cw : List Ltr} (hcw : IsBits N cw) (h : cw ≠ List.replicate N b0) :
    ∃ i, ∃ hi : i < cw.length, cw[i] = b1 := by
  by_contra hc
  push Not at hc
  apply h
  refine List.eq_replicate_iff.2 ⟨hcw.length, fun a ha => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  exact (bits_getElem hcw hi).resolve_right (hc i hi)

theorem not_all_b1 {N : ℕ} {cw : List Ltr} (hcw : IsBits N cw) (h : cw ≠ List.replicate N b1) :
    ∃ i, ∃ hi : i < cw.length, cw[i] = b0 := by
  by_contra hc
  push Not at hc
  apply h
  refine List.eq_replicate_iff.2 ⟨hcw.length, fun a ha => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  exact (bits_getElem hcw hi).resolve_left (hc i hi)

/-- Counters of a row, from the absence of counter errors. -/
theorem row_counters {N : ℕ} (R : List (List Ltr × Γ)) (hne : R ≠ [])
    (h0 : (R[0]'(List.length_pos_of_ne_nil hne)).1 = ctr N 0)
    (hsucc : ∀ c (h : c + 1 < R.length), c < 2 ^ N → R[c].1 = ctr N c →
      c + 1 < 2 ^ N ∧ R[c + 1].1 = ctr N (c + 1))
    (hlast : (R[R.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega)).1 =
      ctr N (2 ^ N - 1)) :
    R.length = 2 ^ N ∧ ∀ c (h : c < R.length), R[c].1 = ctr N c := by
  have key : ∀ c (h : c < R.length), c < 2 ^ N ∧ R[c].1 = ctr N c := by
    intro c
    induction c with
    | zero => intro h; exact ⟨Nat.one_le_two_pow, h0⟩
    | succ c ih =>
      intro h
      obtain ⟨h1, h2⟩ := ih (by omega)
      exact hsucc c h h1 h2
  refine ⟨?_, fun c h => (key c h).2⟩
  have hl := List.length_pos_of_ne_nil hne
  obtain ⟨k1, k2⟩ := key (R.length - 1) (by omega)
  have := ctr_inj k1 (by have := Nat.one_le_two_pow (n := N); omega) (k2.symm.trans hlast)
  have := Nat.one_le_two_pow (n := N)
  omega

theorem sound {rl : Rules Γ} {N : ℕ} (hN : 1 ≤ N) {ex : List Γ} (hex : ex ≠ [])
    (hex2 : ex.length ≤ 2 ^ (N - 1)) {γb γh : Γ} {u : List Ltr}
    (hu : u ∈ (K0N N ex γb γh (finL rl)).lang 8)
    (hgood : ∀ v, v <:+: u → ¬ (v ∈ (FN rl N).lang 8 ∨ ∀ j < N, v ∈ (GN rl N j).lang 8)) :
    ∃ T R, IsRun rl N ex γb γh T R := by
  obtain ⟨R0, Rmid, D, γf, ⟨A, B, C, hR0, hA, hBC⟩, hmid, hD, hγf, rfl⟩ := (mem_K0N hN).1 hu
  set Rl := D ++ [(List.replicate N b1, γf)] with hRl
  set Rs := Rmid ++ [Rl] with hRs
  have noF : ∀ v, v <:+: rowsW R0 Rs → ∀ P ∈ fPats rl N, ¬ Mt v P :=
    fun v hv P hP hm => hgood v hv (Or.inl (mem_FN.2 ⟨P, hP, hm⟩))
  have noG : ∀ v, v <:+: rowsW R0 Rs → ¬ ∀ j < N, v ∈ (GN rl N j).lang 8 :=
    fun v hv h => hgood v hv (Or.inr h)
  have hWl : (R0 :: Rs).length = Rmid.length + 2 := by simp [hRs]
  -- rows have bit counters and are nonempty
  have hbits : ∀ t (ht : t < (R0 :: Rs).length), RowBits N (R0 :: Rs)[t] := by
    intro t ht
    rcases t with _ | t
    · simp only [List.getElem_cons_zero]
      intro x hx
      rw [hR0] at hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with (hx | hx) | rfl | hx
      · exact hA.2.1 x hx
      · exact (hBC x (by simp [hx])).1
      · exact isBits_ctr N _
      · exact (hBC x (by simp [hx])).1
    · simp only [List.getElem_cons_succ, hRs]
      rw [List.getElem_append]
      split_ifs with h
      · exact (hmid _ (List.getElem_mem h)).2
      · simp only [List.getElem_singleton, hRl]
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hD x hx
        · exact mt_replicate.2 ⟨by simp, by simp [bitS, b1]⟩
  have hne : ∀ t (ht : t < (R0 :: Rs).length), (R0 :: Rs)[t] ≠ [] := by
    intro t ht
    rcases t with _ | t
    · simp only [List.getElem_cons_zero, hR0]; simp
    · simp only [List.getElem_cons_succ, hRs]
      rw [List.getElem_append]
      split_ifs with h
      · exact (hmid _ (List.getElem_mem h)).1
      · simp [hRl]
  -- factors
  have hcell : ∀ t (ht : t < (R0 :: Rs).length) c (hc : c < (R0 :: Rs)[t].length),
      cellW (R0 :: Rs)[t][c].1 (R0 :: Rs)[t][c].2 <:+: rowsW R0 Rs := by
    intro t ht c hc
    refine List.IsInfix.trans ?_ (row_infix ht)
    rw [rowW_split hc]
    exact List.infix_append _ _ _
  have hcell2 : ∀ t (ht : t < (R0 :: Rs).length) c (hc : c + 1 < (R0 :: Rs)[t].length),
      cellW (R0 :: Rs)[t][c].1 (R0 :: Rs)[t][c].2 ++
        cellW (R0 :: Rs)[t][c + 1].1 (R0 :: Rs)[t][c + 1].2 <:+: rowsW R0 Rs := by
    intro t ht c hc
    refine List.IsInfix.trans ?_ (row_infix ht)
    rw [rowW_split (show c < (R0 :: Rs)[t].length by omega), rowW_drop_cons hc]
    exact ⟨rowW ((R0 :: Rs)[t].take c), rowW ((R0 :: Rs)[t].drop (c + 2)), by simp⟩
  -- counters
  have hcnt : ∀ t (ht : t < (R0 :: Rs).length),
      (R0 :: Rs)[t].length = 2 ^ N ∧ ∀ c (h : c < (R0 :: Rs)[t].length),
        (R0 :: Rs)[t][c].1 = ctr N c := by
    intro t ht
    have hb := hbits t ht
    have hn := hne t ht
    have hlpos : 0 < (R0 :: Rs)[t].length := List.length_pos_of_ne_nil hn
    refine row_counters _ hn ?_ ?_ ?_
    · -- first cell
      rw [ctr_zero]
      rcases t with _ | t
      · simp only [List.getElem_cons_zero]
        have hAne : A ≠ [] := by
          intro h; apply hex; rw [← hA.1, h]; rfl
        obtain ⟨a, A', rfl⟩ := List.exists_cons_of_ne_nil hAne
        simp only [hR0, List.cons_append, List.getElem_cons_zero]
        exact hA.2.2 a (by simp)
      · by_contra hc
        obtain ⟨i, hi, hi1⟩ := not_all_b0 (hb _ (List.getElem_mem _)) hc
        have hiN : i < N := by rw [(hb _ (List.getElem_mem _)).length] at hi; exact hi
        apply noF (dl :: hs :: ((R0 :: Rs)[t + 1][0].1.take (i + 1))) ?_ _ (fPats_first hiN)
        · rw [firstP_eq]
          refine mt_cons.2 ⟨dl, _, rfl, by simp [dl], mt_cons.2 ⟨hs, _, rfl, by simp [hs], ?_⟩⟩
          refine mt_nextP.2 ⟨by rw [List.length_take]; omega, fun k hk _ => ?_,
            by rw [List.length_take]; omega, ?_⟩
          · rw [List.getElem_take]
            exact mem_bitS_of_bits (hb _ (List.getElem_mem _)) (by rw [List.length_take] at hk; omega)
          · rw [List.getElem_take]; exact hi1
        · refine List.IsInfix.trans ?_ (rows_infix (t := t) ht)
          have : rowW (R0 :: Rs)[t + 1] = rowW ((R0 :: Rs)[t + 1].take 0) ++
              cellW (R0 :: Rs)[t + 1][0].1 (R0 :: Rs)[t + 1][0].2 ++
              rowW ((R0 :: Rs)[t + 1].drop 1) :=
            rowW_split (List.length_pos_of_ne_nil hn)
          rw [this]
          refine ⟨rowW (R0 :: Rs)[t] , ((R0 :: Rs)[t + 1][0].1.drop (i + 1)) ++
            code (R0 :: Rs)[t + 1][0].2 ++ rowW ((R0 :: Rs)[t + 1].drop 1), ?_⟩
          simp [cellW, take_drop_app, rowW_nil]
    · -- successors
      intro c hc hc2 hcw
      have h2 := hcell2 t ht c hc
      refine succ_sound hN hc2 (mt_code_any (R0 :: Rs)[t][c].2)
        (hb _ (List.getElem_mem _)) ?_
      intro P hP k hm
      apply noF _ ?_ P (fPats_succ hP) hm
      refine List.IsInfix.trans ?_ h2
      rw [← hcw]
      refine ⟨[], ((R0 :: Rs)[t][c + 1].1.drop k) ++ code (R0 :: Rs)[t][c + 1].2, ?_⟩
      simp [sw, cellW, take_drop_app]
    · -- last cell
      rcases Nat.lt_or_ge (t + 1) (R0 :: Rs).length with ht1 | ht1
      · rw [ctr_max]
        by_contra hc
        obtain ⟨i, hi, hi0⟩ := not_all_b1 (hb _ (List.getElem_mem _)) hc
        have hiN : i < N := by rw [(hb _ (List.getElem_mem _)).length] at hi; exact hi
        set x := (R0 :: Rs)[t][(R0 :: Rs)[t].length - 1] with hx
        apply noF (cellW x.1 x.2 ++ [dl]) ?_ _ (fPats_last hiN)
        · have hxw : cellW x.1 x.2 ++ [dl] = hs :: (x.1 ++ (code x.2 ++ [dl])) := by simp [cellW]
          rw [lastP_eq, hxw]
          refine mt_cons.2 ⟨hs, _, rfl, by simp [hs], ?_⟩
          have hlx : x.1.length = (bitjP N i false).length := by
            rw [(hb _ (List.getElem_mem _)).length]; simp [bitjP]; omega
          rw [mt_append_left hlx]
          refine ⟨(mt_bitjP hiN).2 ⟨hb _ (List.getElem_mem _), hi, hi0⟩, ?_⟩
          rw [mt_append_left (by rw [length_code, length_anyCodeP])]
          exact ⟨mt_code_any _, mt_cons.2 ⟨dl, [], rfl, by simp [dl], mt_nil.2 rfl⟩⟩
        · refine List.IsInfix.trans ?_ (rows_infix (t := t) ht1)
          have hl := List.length_pos_of_ne_nil hn
          have : rowW (R0 :: Rs)[t] = rowW ((R0 :: Rs)[t].take ((R0 :: Rs)[t].length - 1)) ++
              cellW x.1 x.2 := by
            rw [rowW_split (show (R0 :: Rs)[t].length - 1 < (R0 :: Rs)[t].length by omega)]
            rw [List.drop_eq_nil_of_le (by omega), rowW_nil, List.append_nil]
          rw [this]
          exact ⟨rowW ((R0 :: Rs)[t].take ((R0 :: Rs)[t].length - 1)),
            rowW (R0 :: Rs)[t + 1], by simp⟩
      · have htl : t = Rmid.length + 1 := by omega
        subst htl
        have : (R0 :: Rs)[Rmid.length + 1] = Rl := by simp [hRs]
        simp only [this, hRl, List.length_append, List.length_singleton, Nat.add_sub_cancel]
        rw [List.getElem_append_right (by omega)]
        simp [ctr_max]
  -- the run
  have hTl : (R0 :: Rs).length = (Rmid.length + 1) + 1 := by rw [hWl]
  let R : ℕ → ℕ → Γ := fun t c => (((R0 :: Rs).getD t []).getD c ([], γb)).2
  have hR : ∀ t (ht : t < (R0 :: Rs).length) c (hc : c < (R0 :: Rs)[t].length),
      R t c = (R0 :: Rs)[t][c].2 := by
    intro t ht c hc
    simp only [R, List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ hc]
  have hlen : ∀ t (ht : t < (R0 :: Rs).length), (R0 :: Rs)[t].length = 2 ^ N :=
    fun t ht => (hcnt t ht).1
  have hctr : ∀ t (ht : t < (R0 :: Rs).length) c (hc : c < (R0 :: Rs)[t].length),
      (R0 :: Rs)[t][c].1 = ctr N c := fun t ht => (hcnt t ht).2
  have hpow : 2 ^ (N - 1) < 2 ^ N := Nat.pow_lt_pow_right (by omega) (by omega)
  refine ⟨Rmid.length + 1, R, ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- initial row
    intro c hc
    have h0 : (0 : ℕ) < (R0 :: Rs).length := by omega
    have hl0 := hlen 0 h0
    simp only [List.getElem_cons_zero] at hl0
    have hAl : A.length = ex.length := by rw [← hA.1, List.length_map]
    have hR0l : R0.length = A.length + B.length + 1 + C.length := by
      rw [hR0]; simp; omega
    -- position of the head cell
    have hpos : A.length + B.length = 2 ^ (N - 1) := by
      have hlt : A.length + B.length < R0.length := by omega
      have e := hctr 0 h0 (A.length + B.length) (by simpa using hlt)
      simp only [List.getElem_cons_zero] at e
      have : R0[A.length + B.length] = (ctr N (2 ^ (N - 1)), γh) := by
        simp only [hR0]
        rw [List.getElem_append_right (by simp)]
        simp
      rw [this] at e
      exact (ctr_inj hpow (by omega) e).symm
    have hc' : c < R0.length := by omega
    rw [hR 0 h0 c (by simpa using hc')]
    simp only [List.getElem_cons_zero, initCell]
    by_cases hca : c < ex.length
    · rw [dif_pos hca]
      have : R0[c] = A[c]'(by omega) := by
        simp only [hR0, List.append_assoc]
        rw [List.getElem_append_left (by omega)]
      rw [this]
      have := congrArg (fun l => l[c]?) hA.1
      simp only [List.getElem?_map, List.getElem?_eq_getElem (show c < A.length by omega),
        List.getElem?_eq_getElem hca, Option.map_some, Option.some.injEq] at this
      exact this
    · rw [dif_neg hca]
      have hmem : ∀ x ∈ B ++ C, x.2 = γb := fun x hx => (hBC x hx).2
      by_cases hch : c = 2 ^ (N - 1)
      · rw [if_pos hch]
        subst hch
        simp only [hR0]
        rw [List.getElem_append_right (by simp; omega)]
        simp [hpos]
      · rw [if_neg hch]
        rcases Nat.lt_or_ge c (A.length + B.length) with hlt | hge
        · simp only [hR0]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
          exact hmem _ (List.mem_append_left _ (List.getElem_mem _))
        · simp only [hR0]
          rw [List.getElem_append_right (by simp; omega)]
          have hgt : c - (A ++ B).length ≠ 0 := by simp; omega
          rw [List.getElem_cons, dif_neg hgt]
          exact hmem _ (List.mem_append_right _ (List.getElem_mem _))
  · -- unary rule
    intro t ht c hc
    have ht' : t < (R0 :: Rs).length := by omega
    have hc' : c < (R0 :: Rs)[t].length := by rw [hlen t ht']; exact hc
    rw [hR t ht' c hc']
    by_contra hU
    exact noF _ (hcell t ht' c hc') _ (fPats_U hU)
      (mt_cellP_iff.2 ⟨_, hbits t ht' _ (List.getElem_mem _), rfl⟩)
  · -- horizontal rule
    intro t ht c hc
    have ht' : t < (R0 :: Rs).length := by omega
    have hc' : c + 1 < (R0 :: Rs)[t].length := by rw [hlen t ht']; exact hc
    rw [hR t ht' c (by omega), hR t ht' (c + 1) hc']
    by_contra hH
    exact noF _ (hcell2 t ht' c hc') _ (fPats_H hH)
      (mt_append_of (mt_cellP_iff.2 ⟨_, hbits t ht' _ (List.getElem_mem _), rfl⟩)
        (mt_cellP_iff.2 ⟨_, hbits t ht' _ (List.getElem_mem _), rfl⟩))
  · -- first cells
    intro t ht
    have ht' : t < (R0 :: Rs).length := by omega
    have hc' : 0 < (R0 :: Rs)[t].length := by rw [hlen t ht']; exact Nat.one_le_two_pow
    rw [hR t ht' 0 hc']
    by_contra hD'
    refine noF _ (hcell t ht' 0 hc') _ (fPats_D0 hD') (mt_cellP_iff.2 ⟨_, ?_, rfl⟩)
    rw [mt_zeroP, hctr t ht' 0 hc', ctr_zero]
  · -- last cells
    intro t ht
    have ht' : t < (R0 :: Rs).length := by omega
    have hc' : 2 ^ N - 1 < (R0 :: Rs)[t].length := by
      rw [hlen t ht']; have := Nat.one_le_two_pow (n := N); omega
    rw [hR t ht' _ hc']
    by_contra hD'
    refine noF _ (hcell t ht' _ hc') _ (fPats_D1 hD') (mt_cellP_iff.2 ⟨_, ?_, rfl⟩)
    rw [mt_oneP, hctr t ht' _ hc', ctr_max]
  · -- vertical rule
    intro t ht c hc1 hc2
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have ht' : t + 1 < (R0 :: Rs).length := by omega
    have ht0 : t < (R0 :: Rs).length := by omega
    have hcl : c + 2 < (R0 :: Rs)[t].length := by rw [hlen t ht0]; exact hc2
    have hcl' : c + 1 < (R0 :: Rs)[t + 1].length := by rw [hlen (t + 1) ht']; omega
    rw [hR t ht0 c (by omega), hR t ht0 (c + 1) (by omega), hR t ht0 (c + 2) hcl,
      hR (t + 1) ht' (c + 1) hcl']
    by_contra hV
    set Rt := (R0 :: Rs)[t] with hRt
    set Rt1 := (R0 :: Rs)[t + 1] with hRt1
    have hbt : RowBits N Rt := hbits t ht0
    have hbt1 : RowBits N Rt1 := hbits (t + 1) ht'
    apply noG (cellW Rt[c].1 Rt[c].2 ++ cellW Rt[c + 1].1 Rt[c + 1].2 ++
      cellW Rt[c + 2].1 Rt[c + 2].2 ++ rowW (Rt.drop (c + 3)) ++
      dl :: rowW (Rt1.take (c + 1)) ++ cellW Rt1[c + 1].1 Rt1[c + 1].2)
    · refine List.IsInfix.trans ?_ (rows_infix ht')
      show _ <:+: rowW Rt ++ dl :: rowW Rt1
      have e1 : rowW Rt = rowW (Rt.take c) ++ cellW Rt[c].1 Rt[c].2 ++ cellW Rt[c + 1].1 Rt[c + 1].2 ++
          cellW Rt[c + 2].1 Rt[c + 2].2 ++ rowW (Rt.drop (c + 3)) := by
        rw [rowW_split (show c < Rt.length by omega), rowW_drop_cons (show c + 1 < Rt.length by omega),
          rowW_drop_cons hcl]
        simp
      have e2 : rowW Rt1 = rowW (Rt1.take (c + 1)) ++ cellW Rt1[c + 1].1 Rt1[c + 1].2 ++
          rowW (Rt1.drop (c + 2)) := rowW_split hcl'
      rw [e1, e2]
      exact ⟨rowW (Rt.take c), rowW (Rt1.drop (c + 2)), by simp⟩
    · intro j hj
      rw [mem_GN]
      refine ⟨(Rt[c].2, Rt[c + 1].2, Rt[c + 2].2, Rt1[c + 1].2), mem_badVL.2 hV,
        (c + 1).testBit j, Rt[c].1, Rt[c + 1].1, Rt[c + 2].1, Rt1[c + 1].1,
        rowW (Rt.drop (c + 3)), rowW (Rt1.take (c + 1)), hbt _ (List.getElem_mem _), ?_,
        hbt _ (List.getElem_mem _), ?_, dl_not_mem_rowW (fun x hx => hbt x (List.mem_of_mem_drop hx)),
        dl_not_mem_rowW (fun x hx => hbt1 x (List.mem_of_mem_take hx)), by simp⟩
      · rw [mt_bitjP hj, hctr t ht0 (c + 1) (by omega)]
        exact ⟨isBits_ctr N _, by rw [length_ctr]; exact hj, getElem_ctr _⟩
      · rw [mt_bitjP hj, hctr (t + 1) ht' (c + 1) hcl']
        exact ⟨isBits_ctr N _, by rw [length_ctr]; exact hj, getElem_ctr _⟩
  · -- final cell
    have ht' : Rmid.length + 1 < (R0 :: Rs).length := by omega
    have hc' : 2 ^ N - 1 < (R0 :: Rs)[Rmid.length + 1].length := by
      rw [hlen _ ht']; have := Nat.one_le_two_pow (n := N); omega
    rw [hR _ ht' _ hc']
    have e : (R0 :: Rs)[Rmid.length + 1] = Rl := by simp [hRs]
    have hl := hlen _ ht'
    simp only [e] at hl hc' ⊢
    have : 2 ^ N - 1 = D.length := by rw [hRl] at hl; simp at hl; omega
    simp only [this, hRl]
    rw [List.getElem_append_right (by omega)]
    simpa [mem_finL] using hγf

end Red
