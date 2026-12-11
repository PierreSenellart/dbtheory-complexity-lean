import Proof.Complete

/-!
# Completeness: the word of a run has no error factor
-/

namespace Red

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

section

variable {N : ℕ} {R : ℕ → ℕ → Γ} {T : ℕ}

theorem allBits_run : AllBits N (runRow N R 0 :: (List.range T).map fun t => runRow N R (t + 1)) := by
  rw [runRows_eq]
  intro R' hR'
  simp only [List.mem_map, List.mem_range] at hR'
  obtain ⟨t, -, rfl⟩ := hR'
  exact rowBits_runRow N R t

theorem getElem_runRows {t : ℕ}
    (ht : t < (runRow N R 0 :: (List.range T).map fun t => runRow N R (t + 1)).length) :
    (runRow N R 0 :: (List.range T).map fun t => runRow N R (t + 1))[t] = runRow N R t := by
  rcases t with _ | t
  · rfl
  · simp

theorem length_runRows :
    (runRow N R 0 :: (List.range T).map fun t => runRow N R (t + 1)).length = T + 1 := by simp

/-- A factor without `$` lies in a row. -/
theorem in_row {v : List Ltr} (hv : v <:+: runWord N R T) (hdl : dl ∉ v) :
    ∃ t ≤ T, v <:+: rowW (runRow N R t) := by
  obtain ⟨p, s, h⟩ := hv
  obtain ⟨t, ht, h⟩ := jn_infix_row allBits_run hdl h.symm
  rw [getElem_runRows] at h
  exact ⟨t, by rw [length_runRows] at ht; omega, h⟩

/-- A cell factor of a row of a run. -/
theorem cell_in_runRow {t : ℕ} {p s cw : List Ltr} {γ : Γ} (hcw : IsBits N cw)
    (h : rowW (runRow N R t) = p ++ cellW cw γ ++ s) :
    ∃ c < 2 ^ N, cw = ctr N c ∧ γ = R t c ∧ s = rowW ((runRow N R t).drop (c + 1)) := by
  obtain ⟨c, hc, e, -, hs⟩ := cell_of_rowW (rowBits_runRow N R t) hcw h
  rw [getElem_runRow, Prod.ext_iff] at e
  exact ⟨c, by rw [length_runRow] at hc; exact hc, e.1.symm, e.2.symm, hs⟩

/-- The cell at the start of the rest of a row. -/
theorem cell_first_drop {t c : ℕ} {s cw : List Ltr} {γ : Γ} (hcw : IsBits N cw)
    (h : rowW ((runRow N R t).drop c) = cellW cw γ ++ s) :
    c < 2 ^ N ∧ cw = ctr N c ∧ γ = R t c ∧ s = rowW ((runRow N R t).drop (c + 1)) := by
  have hb : RowBits N ((runRow N R t).drop c) :=
    fun x hx => rowBits_runRow N R t x (List.mem_of_mem_drop hx)
  obtain ⟨k, hk, e, hp, hs⟩ := cell_of_rowW hb hcw (p := []) (by simpa using h)
  have hk0 : k = 0 := by
    by_contra hne
    have : (List.take k (List.drop c (runRow N R t))) ≠ [] := by
      simp only [ne_eq, List.take_eq_nil_iff, not_or]
      exact ⟨hne, by rintro h; simp [h] at hk⟩
    exact this (rowW_eq_nil.1 hp.symm)
  subst hk0
  simp only [List.length_drop, length_runRow] at hk
  simp only [List.getElem_drop, Nat.add_zero, getElem_runRow, Prod.ext_iff] at e
  refine ⟨by omega, e.1.symm, e.2.symm, ?_⟩
  rw [hs, List.drop_drop]

theorem letters_rowW {N : ℕ} {Rr : List (List Ltr × Γ)} (hb : RowBits N Rr) {a : Ltr}
    (ha : a ∈ rowW Rr) : a = hs ∨ a = b0 ∨ a = b1 ∨ a = la ∨ a = lb := by
  obtain ⟨w, hw, haw⟩ := List.mem_flatten.1 ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
  simp only [cellW, List.mem_cons, List.mem_append] at haw
  rcases haw with rfl | h | h
  · exact Or.inl rfl
  · rcases (hb x hx).mem h with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · rcases mem_code h with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem qm_not_mem_runWord : qm ∉ runWord N R T := by
  intro h
  rw [runWord, rowsW, jn] at h
  simp only [List.mem_append, List.mem_flatten, List.mem_map] at h
  rcases h with h | ⟨_, ⟨w, ⟨Rr, hRr, rfl⟩, rfl⟩, h⟩
  · rcases letters_rowW (rowBits_runRow N R 0) h with h | h | h | h | h <;> exact absurd h (by decide)
  · rw [List.mem_cons] at h
    rcases h with h | h
    · exact absurd h (by decide)
    · obtain ⟨t, -, rfl⟩ := hRr
      rcases letters_rowW (rowBits_runRow N R _) h with h | h | h | h | h <;>
        exact absurd h (by decide)

theorem getLast_runRows {t : ℕ} (ht : t ≤ T) (h) :
    (runRow N R 0 :: ((List.range T).map fun t => runRow N R (t + 1)).take t).getLast h =
      runRow N R t := by
  have e : runRow N R 0 :: ((List.range T).map fun t => runRow N R (t + 1)).take t =
      (List.range (t + 1)).map (runRow N R) := by
    rw [← List.take_succ_cons, runRows_eq, ← List.map_take, List.take_range]
    rw [Nat.min_eq_left (by omega)]
  simp only [e, List.getLast_map, List.getLast_range, Nat.add_sub_cancel]

theorem mt_sp_inv {v : List Ltr} {C A B : List (List ℕ)} (h : Mt v (sp C A B)) :
    ∃ cw cc w', v = sw cw cc w' ∧ Mt cw C ∧ Mt cc A ∧ Mt w' B := by
  obtain ⟨a, v1, rfl, ha, h1⟩ := mt_cons.1 h
  obtain ⟨cw, v2, rfl, hcw, h2⟩ := mt_append.1 h1
  obtain ⟨cc, v3, rfl, hcc, h3⟩ := mt_append.1 h2
  obtain ⟨b, w', rfl, hb, hw'⟩ := mt_cons.1 h3
  refine ⟨cw, cc, w', ?_, hcw, hcc, hw'⟩
  rw [sw, show a = hs from Fin.ext (List.mem_singleton.1 ha),
    show b = hs from Fin.ext (List.mem_singleton.1 hb)]

theorem isBits_of_mt {N : ℕ} {C : List (List ℕ)} (hC : ∀ S ∈ C, ∀ a ∈ S, a ∈ bitS)
    (hl : C.length = N) {cw : List Ltr} (h : Mt cw C) : IsBits N cw := by
  rw [← mem_chain_iff_mt, mem_chain] at h
  refine mt_replicate.2 ⟨by omega, fun a ha => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  exact hC _ (List.getElem_mem (by omega)) _ (h.2 i hi (by omega))

theorem bits_of_mt_le {C : List (List ℕ)} (hC : ∀ S ∈ C, ∀ a ∈ S, a ∈ bitS)
    {w : List Ltr} (h : Mt w C) : ∀ a ∈ w, a = b0 ∨ a = b1 := by
  rw [← mem_chain_iff_mt, mem_chain] at h
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  exact mem_bitS.1 (hC _ (List.getElem_mem (by omega)) _ (h.2 i hi (by omega)))

theorem bitS_sub_rep {n : ℕ} {S : List ℕ} (hS : ∀ a ∈ S, a ∈ bitS) :
    ∀ S' ∈ List.replicate n S, ∀ a ∈ S', a ∈ bitS := by
  intro S' hS' a ha
  rw [List.eq_of_mem_replicate hS'] at ha
  exact hS a ha

theorem succPats_form {N : ℕ} {P : List (List ℕ)} (hP : P ∈ succPats N Γ) :
    ∃ C B, P = sp C (anyCodeP Γ) B ∧ C.length = N ∧ (∀ S ∈ C, ∀ a ∈ S, a ∈ bitS) ∧
      B.length ≤ N ∧ (∀ S ∈ B, ∀ a ∈ S, a ∈ bitS) := by
  have hb : ∀ a ∈ bitS, a ∈ bitS := fun a h => h
  have h1 : ∀ a ∈ [1], a ∈ bitS := by simp [bitS]
  have h0 : ∀ a ∈ [0], a ∈ bitS := by simp [bitS]
  have hx : ∀ x : Bool, ∀ a ∈ [(bitL x).val], a ∈ bitS := by
    intro x a ha; rw [List.mem_singleton] at ha; subst ha; exact bitL_mem_bitS x
  simp only [succPats, List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map] at hP
  rcases hP with rfl | ⟨j, hj, x, -, rfl | ⟨i, hi, rfl⟩⟩
  · refine ⟨oneP N, [], overflowP_eq N, by simp [oneP], bitS_sub_rep h1, by simp, by simp⟩
  · refine ⟨cntCarry N j x, nextP j x, carryP_eq N j x, length_cntCarry hj x, ?_,
      by rw [length_nextP]; omega, ?_⟩
    · intro S hS
      simp only [cntCarry, List.mem_append, List.mem_cons] at hS
      rcases hS with hS | rfl | hS
      · exact bitS_sub_rep h1 S hS
      · exact hx x
      · exact bitS_sub_rep hb S hS
    · intro S hS
      simp only [nextP, List.mem_append, List.mem_singleton] at hS
      rcases hS with hS | rfl
      · exact bitS_sub_rep hb S hS
      · exact hx x
  · refine ⟨cntNo N j i x, nextP j (!x), nocarryP_eq N j i x, length_cntNo hi hj x, ?_,
      by rw [length_nextP]; omega, ?_⟩
    · intro S hS
      simp only [cntNo, List.mem_append, List.mem_cons] at hS
      rcases hS with (hS | rfl | hS) | rfl | hS
      · exact bitS_sub_rep hb S hS
      · exact h0
      · exact bitS_sub_rep hb S hS
      · exact hx x
      · exact bitS_sub_rep hb S hS
    · intro S hS
      simp only [nextP, List.mem_append, List.mem_singleton] at hS
      rcases hS with hS | rfl
      · exact bitS_sub_rep hb S hS
      · exact hx (!x)

theorem cells_prefix_eq {N : ℕ} {a b a' b' : List Ltr} {α β α' β' : Γ} {X X' : List Ltr}
    (ha : a.length = N) (hb : b.length = N) (ha' : a'.length = N) (hb' : b'.length = N)
    (h : cellW a α ++ (cellW b β ++ X) = cellW a' α' ++ (cellW b' β' ++ X')) :
    (a = a' ∧ α = α') ∧ (b = b' ∧ β = β') ∧ X = X' := by
  obtain ⟨e1, e2⟩ := List.append_inj h (by rw [length_cellW, length_cellW, ha, ha'])
  obtain ⟨e3, e4⟩ := List.append_inj e2 (by rw [length_cellW, length_cellW, hb, hb'])
  exact ⟨cellW_inj (by rw [ha, ha']) e1, cellW_inj (by rw [hb, hb']) e3, e4⟩

end

/-- **Completeness**: the word of a run has no error factor. -/
theorem complete_noErr {rl : Rules Γ} {N : ℕ} (hN : 1 ≤ N) {ex : List Γ} {γb γh : Γ} {T : ℕ}
    {R : ℕ → ℕ → Γ} (hrun : IsRun rl N ex γb γh T R) :
    ∀ v, v <:+: runWord N R T → ¬ (v ∈ (FN rl N).lang 8 ∨ ∀ j < N, v ∈ (GN rl N j).lang 8) := by
  intro v hv h
  rcases h with hF | hG
  · obtain ⟨P, hP, hm⟩ := mem_FN.1 hF
    rw [fPats, List.mem_append, List.mem_append, List.mem_append, List.mem_append,
      List.mem_append, List.mem_append, List.mem_append] at hP
    rcases hP with ((((((hP | hP) | hP) | hP) | hP) | hP) | hP) | hP
    · -- unary
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hP
      obtain ⟨cw, hcw, rfl⟩ := mt_cellP_iff.1 hm
      obtain ⟨t, ht, p, s, he⟩ := in_row hv (dl_not_mem_cellW hcw γ)
      obtain ⟨c, hc, -, rfl, -⟩ := cell_in_runRow hcw he.symm
      exact (mem_notUL.1 hγ) (hrun.U t ht c hc)
    · -- horizontal
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hP
      obtain ⟨w1, w2, rfl, h1, h2⟩ := mt_append.1 hm
      obtain ⟨cw, hcw, rfl⟩ := mt_cellP_iff.1 h1
      obtain ⟨cw', hcw', rfl⟩ := mt_cellP_iff.1 h2
      obtain ⟨t, ht, p, s, he⟩ := in_row hv (by
        simp only [List.mem_append, not_or]
        exact ⟨dl_not_mem_cellW hcw _, dl_not_mem_cellW hcw' _⟩)
      obtain ⟨c, hc, -, e1, hs⟩ := cell_in_runRow (γ := q.1) (p := p)
        (s := cellW cw' q.2 ++ s) hcw (by rw [← he]; simp)
      obtain ⟨hc1, -, e2, -⟩ := cell_first_drop hcw' hs.symm
      apply (mem_badHL.1 hq)
      rw [e1, e2]
      exact hrun.H t ht c hc1
    · -- first cells
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hP
      obtain ⟨cw, hcw, rfl⟩ := mt_cellP_iff.1 hm
      have hcw0 := mt_zeroP.1 hcw
      have hb : IsBits N cw := by rw [hcw0, ← ctr_zero]; exact isBits_ctr N 0
      obtain ⟨t, ht, p, s, he⟩ := in_row hv (dl_not_mem_cellW hb γ)
      obtain ⟨c, hc, e1, rfl, -⟩ := cell_in_runRow hb he.symm
      rw [hcw0, ← ctr_zero] at e1
      have := ctr_inj Nat.one_le_two_pow hc e1
      subst this
      exact (mem_notDL.1 hγ) (hrun.D0 t ht)
    · -- last cells
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hP
      obtain ⟨cw, hcw, rfl⟩ := mt_cellP_iff.1 hm
      have hcw0 := mt_oneP.1 hcw
      have hb : IsBits N cw := by rw [hcw0, ← ctr_max]; exact isBits_ctr N _
      obtain ⟨t, ht, p, s, he⟩ := in_row hv (dl_not_mem_cellW hb γ)
      obtain ⟨c, hc, e1, rfl, -⟩ := cell_in_runRow hb he.symm
      rw [hcw0, ← ctr_max] at e1
      have := ctr_inj (by have := Nat.one_le_two_pow (n := N); omega) hc e1
      subst this
      exact (mem_notDL.1 hγ) (hrun.D1 t ht)
    · -- counter of a first cell
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hP
      rw [List.mem_range] at hi
      rw [firstP_eq] at hm
      obtain ⟨a, v1, rfl, ha, h1⟩ := mt_cons.1 hm
      obtain ⟨b, w, rfl, hb, h2⟩ := mt_cons.1 h1
      rw [show a = dl from Fin.ext (List.mem_singleton.1 ha),
        show b = hs from Fin.ext (List.mem_singleton.1 hb)] at hv
      obtain ⟨hwl, hwb, hwi, hw1⟩ := mt_nextP.1 h2
      have hwbits : ∀ a ∈ w, a = b0 ∨ a = b1 := bits_of_mt_le (C := nextP i true) (by
        intro S hS
        simp only [nextP, List.mem_append, List.mem_singleton] at hS
        rcases hS with hS | rfl
        · exact bitS_sub_rep (fun a h => h) S hS
        · intro a ha; rw [List.mem_singleton] at ha; subst ha; exact bitL_mem_bitS true) h2
      obtain ⟨p, s, he⟩ := hv
      have he' : runWord N R T = p ++ dl :: (hs :: w ++ s) := by rw [← he]; simp
      obtain ⟨t, ht, -, e2⟩ := jn_split_row allBits_run he'
      have hpre := jn_prefix (σ := dl) (v := hs :: w) (by
        simp only [List.mem_cons, not_or]
        refine ⟨by decide, fun hd => ?_⟩
        rcases hwbits dl hd with h | h <;> exact absurd h (by decide)) e2.symm
      rw [getElem_runRows] at hpre
      obtain ⟨s'', hs''⟩ := hpre
      obtain ⟨x, L, hxL, hwx⟩ := first_of_rowW (rowBits_runRow N R _) (by omega) hs''.symm
      have hx : x = (ctr N 0, R (t + 1) 0) := by
        have h0 : 0 < (runRow N R (t + 1)).length := by rw [hxL]; simp
        have := getElem_runRow (N := N) (R := R) (t := t + 1) h0
        simp only [hxL, List.getElem_cons_zero] at this
        exact this
      rw [hx, ctr_zero] at hwx
      obtain ⟨r, hr⟩ := hwx
      have h3 : (w ++ r)[i]? = some b1 := by
        rw [List.getElem?_append_left hwi, List.getElem?_eq_getElem hwi, hw1]; rfl
      rw [hr, List.getElem?_replicate, if_pos hi] at h3
      exact absurd h3 (by decide)
    · -- counter of a last cell
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hP
      rw [List.mem_range] at hi
      rw [lastP_eq] at hm
      obtain ⟨a, v1, rfl, ha, h1⟩ := mt_cons.1 hm
      obtain ⟨cw, v2, rfl, hcw, h2⟩ := mt_append.1 h1
      obtain ⟨cc, v3, rfl, hcc, h3⟩ := mt_append.1 h2
      obtain ⟨b, v4, rfl, hb, h4⟩ := mt_cons.1 h3
      rw [mt_nil] at h4
      subst h4
      rw [show a = hs from Fin.ext (List.mem_singleton.1 ha),
        show b = dl from Fin.ext (List.mem_singleton.1 hb)] at hv
      obtain ⟨hcwb, hci, hci0⟩ := (mt_bitjP hi).1 hcw
      have hccl : cc.length = Fintype.card Γ := by rw [hcc.length_eq, length_anyCodeP]
      have hccab : ∀ a ∈ cc, a = la ∨ a = lb := by
        intro a ha
        have := (mt_replicate.1 hcc).2 a ha
        simp only [contS, List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      have hdl : dl ∉ hs :: (cw ++ cc) := by
        simp only [List.mem_cons, List.mem_append, not_or]
        refine ⟨by decide, dl_not_mem_bits hcwb, fun hd => ?_⟩
        rcases hccab dl hd with h | h <;> exact absurd h (by decide)
      obtain ⟨p, s, he⟩ := hv
      have he' : runWord N R T = (p ++ hs :: (cw ++ cc)) ++ dl :: s := by rw [← he]; simp
      obtain ⟨t, ht, e1, -⟩ := jn_split_row allBits_run he'
      unfold rowsW at e1
      have hsuf := jn_suffix hdl e1.symm
      rw [rowsW_last_row, getLast_runRows (by rw [length_runRows] at ht; omega)] at hsuf
      obtain ⟨p', hp'⟩ := hsuf
      obtain ⟨hl, hl'⟩ := last_of_rowW (rowBits_runRow N R t) hcwb.length hccl hp'.symm
      rw [getElem_runRow, length_runRow, ctr_max] at hl'
      simp only at hl'
      have h5 : (List.replicate N b1)[i]? = some b0 := by
        rw [hl', List.getElem?_eq_getElem hci, hci0]; rfl
      rw [List.getElem?_replicate, if_pos hi] at h5
      exact absurd h5 (by decide)
    · -- successor errors
      obtain ⟨C, B, rfl, hCl, hCb, hBl, hBb⟩ := succPats_form (Γ := Γ) hP
      obtain ⟨cw, cc, w', rfl, hcw, hcc, hw'⟩ := mt_sp_inv hm
      have hcwb : IsBits N cw := isBits_of_mt hCb hCl hcw
      have hccl : cc.length = Fintype.card Γ := by rw [hcc.length_eq, length_anyCodeP]
      have hccab : ∀ a ∈ cc, a = la ∨ a = lb := by
        intro a ha
        have := (mt_replicate.1 hcc).2 a ha
        simp only [contS, List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      have hw'b := bits_of_mt_le hBb hw'
      have hw'l : w'.length ≤ N := by rw [hw'.length_eq]; exact hBl
      have hdl : dl ∉ sw cw cc w' := by
        simp only [sw, List.mem_cons, List.mem_append, not_or]
        refine ⟨by decide, dl_not_mem_bits hcwb, fun hd => ?_, by decide, fun hd => ?_⟩
        · rcases hccab dl hd with h | h <;> exact absurd h (by decide)
        · rcases hw'b dl hd with h | h <;> exact absurd h (by decide)
      obtain ⟨t, ht, p, s, he⟩ := in_row hv hdl
      have he2 : rowW (runRow N R t) = p ++ hs :: (cw ++ (cc ++ (hs :: w' ++ s))) := by
        rw [← he]; simp [sw]
      obtain ⟨c, hc, -, e2⟩ := rowW_split_at_hs (rowBits_runRow N R t) he2
      rw [List.drop_eq_getElem_cons hc, rowW_cons, getElem_runRow] at e2
      simp only [cellW, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at e2
      obtain ⟨e3, e4⟩ := List.append_inj e2 (by rw [hcwb.length, length_ctr])
      obtain ⟨-, e6⟩ := List.append_inj e4 (by rw [hccl, length_code])
      have hbd : RowBits N ((runRow N R t).drop (c + 1)) :=
        fun x hx => rowBits_runRow N R t x (List.mem_of_mem_drop hx)
      obtain ⟨x, L, hxL, hwx⟩ := first_of_rowW hbd hw'l (s := s) (by rw [← e6]; simp)
      have h' : ((runRow N R t).drop (c + 1))[0]? = some x := by rw [hxL]; rfl
      rw [List.getElem?_drop, Nat.add_zero] at h'
      obtain ⟨hlt, hx⟩ := List.getElem?_eq_some_iff.1 h'
      rw [getElem_runRow] at hx
      rw [← hx] at hwx
      rw [length_runRow] at hlt
      exact succ_complete hlt hccl hwx _ hP (by rw [← e3]; exact hm)
    · -- the letter `?`
      rw [List.mem_singleton] at hP
      subst hP
      obtain ⟨a, v1, rfl, ha, h1⟩ := mt_cons.1 hm
      rw [mt_nil] at h1
      subst h1
      have : a = qm := Fin.ext (List.mem_singleton.1 ha)
      subst this
      exact qm_not_mem_runWord (hv.subset (List.mem_singleton_self _))
  · -- vertical errors
    obtain ⟨q, hq, x0, cl, cm, cr, cn, z1, z2, hcl, hcm, hcr, hcn, hz1, hz2, rfl⟩ :=
      mem_GN.1 (hG 0 (by omega))
    have hcmb := ((mt_bitjP (show 0 < N by omega)).1 hcm).1
    have hcnb := ((mt_bitjP (show 0 < N by omega)).1 hcn).1
    have hmn : cm = cn := by
      apply List.ext_getElem (by rw [hcmb.length, hcnb.length])
      intro j hj hj'
      have hjN : j < N := by rw [hcmb.length] at hj; exact hj
      obtain ⟨q', hq', x, cl', cm', cr', cn', z1', z2', hcl', hcm', hcr', hcn', -, -, he⟩ :=
        mem_GN.1 (hG j hjN)
      have hcm'b := ((mt_bitjP hjN).1 hcm').1
      have hcn'b := ((mt_bitjP hjN).1 hcn').1
      have he1 := he
      simp only [List.append_assoc, List.cons_append] at he1
      obtain ⟨-, ⟨e1, -⟩, -⟩ := cells_prefix_eq hcl.length hcmb.length hcl'.length hcm'b.length he1
      obtain ⟨-, e3⟩ := List.append_inj' he
        (by rw [length_cellW, length_cellW, hcnb.length, hcn'b.length])
      obtain ⟨e4, -⟩ := cellW_inj (by rw [hcnb.length, hcn'b.length]) e3
      obtain ⟨_, _, h1⟩ := (mt_bitjP hjN).1 hcm'
      obtain ⟨_, _, h2⟩ := (mt_bitjP hjN).1 hcn'
      subst e1 e4
      rw [h1, h2]
    subst hmn
    have hX : dl ∉ cellW cl q.1 ++ cellW cm q.2.1 ++ cellW cr q.2.2.1 ++ z1 := by
      simp only [List.mem_append, not_or]
      exact ⟨⟨⟨dl_not_mem_cellW hcl _, dl_not_mem_cellW hcmb _⟩, dl_not_mem_cellW hcr _⟩, hz1⟩
    have hY : dl ∉ z2 ++ cellW cm q.2.2.2 := by
      simp only [List.mem_append, not_or]
      exact ⟨hz2, dl_not_mem_cellW hcmb _⟩
    obtain ⟨p, s, he⟩ := hv
    have he' : runWord N R T = (p ++ (cellW cl q.1 ++ cellW cm q.2.1 ++ cellW cr q.2.2.1 ++ z1)) ++
        dl :: (z2 ++ cellW cm q.2.2.2 ++ s) := by rw [← he]; simp
    obtain ⟨t, ht, e1, e2⟩ := jn_split_row allBits_run he'
    rw [length_runRows] at ht
    unfold rowsW at e1 e2
    have hsuf := jn_suffix hX e1.symm
    rw [rowsW_last_row, getLast_runRows (by omega)] at hsuf
    obtain ⟨p', hp'⟩ := hsuf
    obtain ⟨c0, hc0, -, hl0, hs3⟩ := cell_in_runRow (γ := q.1) (p := p')
      (s := cellW cm q.2.1 ++ cellW cr q.2.2.1 ++ z1) hcl (by rw [← hp']; simp)
    obtain ⟨hc1, e4, hm4, hs4⟩ := cell_first_drop (γ := q.2.1) (s := cellW cr q.2.2.1 ++ z1)
      hcmb (by rw [← hs3]; simp)
    obtain ⟨hc2, -, hr5, -⟩ := cell_first_drop (γ := q.2.2.1) (s := z1) hcr (by rw [← hs4])
    have hpre := jn_prefix hY (by rw [← e2])
    rw [getElem_runRows] at hpre
    obtain ⟨s'', hs''⟩ := hpre
    obtain ⟨d, hd, e6, hn6, -⟩ := cell_in_runRow (p := z2) (γ := q.2.2.2) (s := s'') hcmb
      (by rw [← hs''])
    have hdc : d = c0 + 1 := ctr_inj hd hc1 (e6.symm.trans e4)
    subst hdc
    apply mem_badVL.1 hq
    have hv := hrun.V t (by omega) (c0 + 1) (by omega) hc2
    simp only [Nat.add_sub_cancel] at hv
    rw [hl0, hm4, hr5, hn6]
    exact hv

end Red
