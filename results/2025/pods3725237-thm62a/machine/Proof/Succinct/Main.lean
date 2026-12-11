import Proof.Succinct.Complete5

/-!
# The main theorem on succinct encodings

`Proof.Sys.exists_word_iff_valid`: some word of `K` has no factor in `⋂ⱼ Lⱼ` iff some table is
valid.
-/

namespace Proof

namespace Sys

variable {S : Sys}

open Sym

theorem infix_of_eq {α : Type} {l f : List α} (pre post : List α) (h : l = pre ++ f ++ post) :
    f <:+: l := ⟨pre, post, h.symm⟩

theorem valid_of_word (hG : Good S) {w : List (Sym S.C)} (hK : PMatch S.Kpat w)
    (hno : ∀ f, f <:+: w → ¬ ∀ j < S.m, ∃ pat ∈ S.Lpats j, PMatch pat f) :
    ∃ B, S.Valid B := by
  have hm : 1 ≤ S.m := by have := hG.two_le_m; omega
  have hF : ∀ f, f <:+: w → ∀ pat ∈ S.Fpats, ¬ PMatch pat f := by
    intro f hf pat hpat hmt
    exact hno f hf fun j _ => ⟨pat, by simp [Lpats, hpat], hmt⟩
  have hw := kword_of hG hK hF
  obtain ⟨X0, D, Y, M, cacc, hwe, hX0, hD, hDL, hY, hM, hc, hacc⟩ := kmatch_decomp hG hK
  obtain ⟨B, rfl, hB⟩ := hw.exists_table hm
  have hsepX0 : Sym.sep ∉ X0 := fun h => S.sep_notMem_c0bitsL (hX0 _ h)
  have hsepY : Sym.sep ∉ Y := fun h => S.sep_notMem_c0bitsL (hY _ h)
  -- at least two rows
  have htwo : 2 ≤ B.length := by
    by_contra hlt
    have hsep : Sym.sep ∈ S.wordOf B := by rw [hwe]; simp
    simp only [wordOf, tailFrom, List.mem_cons, List.mem_append] at hsep
    rcases hsep with h | h | h
    · cases h
    · exact S.sep_notMem_blockFrom h
    · rw [S.after_drop_of_ge (by omega)] at h; simp at h
  have hB0 : 0 < B.length := by omega
  have hrow0 := hB.length_eq _ (List.getElem_mem hB0)
  refine ⟨B, htwo, hB.length_eq, hB.mem_cells, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- adjacent cells
    intro t a x y hx hy
    by_contra hne
    have hne' : S.adj x y = false := by simpa using hne
    have hxc := (hB.cellAt_lt hx).2.2
    have hinf : Sym.cell x :: (S.bitsOf (a + 1) ++ [.cell y]) <:+: S.wordOf B :=
      (infix_of_eq (S.bitsOf a) (S.tailFrom B t (a + 2))
        (by rw [S.tailFrom_of_lt hx, S.tailFrom_of_lt hy]; simp)).trans
        (S.tailFrom_suffix_wordOf B t a).isInfix
    apply hF _ hinf (S.f5Pat x) (f5_mem_Fpats hxc)
    exact PMatch.cons (S := [Sym.cell x]) (T := S.bitsL) (u := S.bitsOf (a + 1)) (v := [.cell y])
      (List.mem_singleton_self _) (S.bitsOf_subset_bitsL _)
      (PMatch.cons (u := []) (v := []) (T := [])
        (by simp only [List.mem_map, List.mem_filter]; exact ⟨y, ⟨(hB.cellAt_lt hy).2.2, by simp [hne']⟩, rfl⟩)
        (by simp) .nil)
  · -- first cells
    intro t x hx
    by_contra hne
    have hne' : S.first x = false := by simpa using hne
    have ht := (hB.cellAt_lt hx).1
    obtain ⟨z, hz, hinf⟩ : ∃ z ∈ [Sym.start, Sym.sep],
        z :: (S.bitsOf 0 ++ [.cell x]) <:+: S.wordOf B := by
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · exact ⟨.start, by simp, infix_of_eq [] (S.tailFrom B 0 1)
          (by rw [wordOf, S.tailFrom_of_lt hx]; simp)⟩
      · refine ⟨.sep, by simp, ?_⟩
        have hs : Sym.sep :: S.tailFrom B t 0 <:+ S.wordOf B := by
          have := S.tailFrom_suffix_wordOf B (t - 1) 0
          refine List.IsSuffix.trans ?_ this
          have e : S.tailFrom B (t - 1) 0 = S.blockFrom ((B.getD (t - 1) []).drop 0) 0 ++
              S.after (B.drop t) := by
            rw [tailFrom, show t - 1 + 1 = t by omega]
          rw [e, S.after_drop_of_lt ht]
          exact List.suffix_append _ _
        exact (infix_of_eq [] (S.tailFrom B t 1) (by rw [S.tailFrom_of_lt hx]; simp)).trans
          hs.isInfix
    refine hF _ hinf [([Sym.start, Sym.sep], S.bitsL),
      ((S.cells.filter fun y => !S.first y).map Sym.cell, [])] (f6_mem_Fpats (by simp [f6Pats])) ?_
    exact PMatch.cons (S := [Sym.start, Sym.sep]) (T := S.bitsL) (u := S.bitsOf 0)
      (v := [.cell x]) hz (S.bitsOf_subset_bitsL _)
      (PMatch.cons (u := []) (v := []) (T := [])
        (by simp only [List.mem_map, List.mem_filter]; exact ⟨x, ⟨(hB.cellAt_lt hx).2.2, by simp [hne']⟩, rfl⟩)
        (by simp) .nil)
  · -- last cells
    intro t x hx
    by_contra hne
    have hne' : S.last x = false := by simpa using hne
    have ht := (hB.cellAt_lt hx).1
    obtain ⟨z, hz, rest, hrest⟩ : ∃ z ∈ [Sym.sep, Sym.stop], ∃ rest,
        S.tailFrom B t (2 ^ S.m - 1 + 1) = z :: rest := by
      rcases hB.tail_cases hx with ⟨c', hc', -⟩ | ⟨-, he | ⟨-, he⟩⟩
      · have := (hB.cellAt_lt hc').2.1; have := Nat.two_pow_pos S.m; omega
      · exact ⟨.stop, by simp, [], he⟩
      · exact ⟨.sep, by simp, _, he⟩
    have hinf : [Sym.cell x, z] <:+: S.wordOf B :=
      (infix_of_eq (S.bitsOf (2 ^ S.m - 1)) rest (by rw [S.tailFrom_of_lt hx, hrest]; simp)).trans
        (S.tailFrom_suffix_wordOf B t _).isInfix
    refine hF _ hinf [((S.cells.filter fun y => !S.last y).map Sym.cell, []),
      ([Sym.sep, Sym.stop], [])] (f6_mem_Fpats (by simp [f6Pats])) ?_
    refine pmatch_two_iff.2 ⟨_, ?_, z, hz, rfl⟩
    simp only [List.mem_map, List.mem_filter]
    exact ⟨x, ⟨(hB.cellAt_lt hx).2.2, by simp [hne']⟩, rfl⟩
  · -- the first row
    intro a x hx
    obtain ⟨-, ha, -⟩ := hB.cellAt_lt hx
    have hlen1 : 0 < S.initSets.length := List.length_pos_iff.2 hG.initSets_ne_nil
    have hle := hG.init_le
    set len := S.initSets.length with hlen
    set row := B.getD 0 [] with hrowdef
    have hrowlen : row.length = 2 ^ S.m := by rw [hrowdef, S.getD_eq_getElem' hB0, hrow0]
    set R := M ++ [Sym.cell cacc, Sym.stop] with hR
    set Z := Y ++ Sym.sep :: R with hZ
    have htail0 : S.tailFrom B 0 0 = X0 ++ (S.blockFrom D S.a0 ++ Z) := by
      have h := hwe
      rw [wordOf] at h
      simp only [List.cons.injEq, true_and] at h
      rw [h]; simp [hZ]
    obtain ⟨d0, D', rfl⟩ : ∃ d0 D', D = d0 :: D' := by
      rcases D with _ | ⟨d0, D'⟩
      · simp at hD; omega
      · exact ⟨d0, D', rfl⟩
    have hs1 : S.blockFrom (d0 :: D') S.a0 ++ Z <:+ S.wordOf B := by
      rw [wordOf, htail0]; exact (List.suffix_append _ _).trans (List.suffix_cons _ _)
    have hs1' : Sym.bit 0 (S.a0.testBit 0) :: ((S.bitsOf S.a0).drop 1 ++ Sym.cell d0 ::
        (S.blockFrom D' (S.a0 + 1) ++ Z)) <:+ S.wordOf B := by
      have e : S.blockFrom (d0 :: D') S.a0 ++ Z = Sym.bit 0 (S.a0.testBit 0) ::
          ((S.bitsOf S.a0).drop 1 ++ Sym.cell d0 :: (S.blockFrom D' (S.a0 + 1) ++ Z)) := by
        rw [blockFrom]; conv_lhs => rw [hB.bitsOf_eq]
        simp
      rw [← e]; exact hs1
    obtain ⟨t, i, c, hci, -, he⟩ := suffix_wordOf_bit0 hs1'
    have he' : S.blockFrom (d0 :: D') S.a0 ++ Z = S.tailFrom B t i := by
      rw [S.tailFrom_of_lt hci, ← he]
      rw [blockFrom]; conv_lhs => rw [hB.bitsOf_eq]
      simp
    have hia : i = S.a0 := by
      have h2 := he'
      rw [S.tailFrom_of_lt hci, blockFrom, List.append_assoc] at h2
      have := (List.append_inj h2 (by simp)).1
      exact (S.eq_of_bitsOf_eq (hB.cellAt_lt hci).2.1 (by simp at hD; omega) this.symm)
    subst hia
    have ht0 : t = 0 := by
      have hc1 := congrArg (List.count Sym.sep) htail0
      rw [he', List.count_append, List.count_eq_zero.2 hsepX0, count_sep_tailFrom _ hB0,
        count_sep_tailFrom _ (hB.cellAt_lt hci).1] at hc1
      have := (hB.cellAt_lt hci).1
      omega
    subst ht0
    obtain ⟨hcells, hZe⟩ := hB.blockFrom_prefix hB0 (d0 :: D') S.a0 Z he'
    -- the default cells before the explicit ones
    have hX0e : X0 = S.blockFrom (row.take S.a0) 0 := by
      have h1 := S.tailFrom_split (B := B) (t := 0) (a := S.a0) (by rw [← hrowdef, hrowlen]; omega)
      rw [htail0, he'] at h1
      exact List.append_cancel_right h1
    -- the default cells after the explicit ones
    have hYe : Y = S.blockFrom (row.drop (S.a0 + len)) (S.a0 + len) := by
      have h1 : S.tailFrom B 0 (S.a0 + len) = S.blockFrom (row.drop (S.a0 + len)) (S.a0 + len) ++
          Sym.sep :: S.tailFrom B 1 0 := by
        simp only [tailFrom, Nat.zero_add]
        rw [S.after_drop_of_lt (show 1 < B.length by omega)]
        simp [tailFrom, hrowdef]
      have h2 : Y ++ Sym.sep :: R = S.blockFrom (row.drop (S.a0 + len)) (S.a0 + len) ++
          Sym.sep :: S.tailFrom B 1 0 := by
        rw [← h1, ← hZ, hZe, hD]
      exact (first_sep_eq h2 hsepY S.sep_notMem_blockFrom).1
    obtain ⟨ht0', har, hxr⟩ := (S.cellAt_eq_some).1 hx
    have hxrow : row[a]'(by omega) = x := by
      rw [← hxr]; simp [hrowdef, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hB0]
    refine ⟨fun h1 h2 => ?_, fun hn => ?_⟩
    · have hk : a - S.a0 < (d0 :: D').length := by rw [hD]; omega
      have hc := hcells (a - S.a0) hk
      rw [show S.a0 + (a - S.a0) = a by omega, hx] at hc
      cases hc
      have := hDL (a - S.a0) hk (by omega)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show a - S.a0 < len by omega)]
        using this
    · rcases Nat.lt_or_ge a S.a0 with h1 | h1
      · have hmem : x ∈ row.take S.a0 := by
          rw [← hxrow]
          have : (row.take S.a0)[a]'(by simp; omega) = row[a]'(by omega) := List.getElem_take ..
          rw [← this]; exact List.getElem_mem _
        exact S.c0_of_mem_c0bitsL (hX0 _ (by rw [hX0e]; exact S.cell_mem_blockFrom hmem 0))
      · have h2 : S.a0 + len ≤ a := by omega
        have hmem : x ∈ row.drop (S.a0 + len) := by
          rw [← hxrow]
          have : (row.drop (S.a0 + len))[a - (S.a0 + len)]'(by simp; omega) = row[a]'(by omega) := by
            rw [List.getElem_drop]; congr 1; omega
          rw [← this]; exact List.getElem_mem _
        exact S.c0_of_mem_c0bitsL (hY _ (by rw [hYe]; exact S.cell_mem_blockFrom hmem _))

  · -- vertical errors
    intro t a x y hx hy
    by_contra hne
    have hbad : S.bad x y = true := by simpa using hne
    apply hno _ (hB.vertical_factor hx hy)
    intro j hj
    exact ⟨_, gPat_mem_Lpats (hB.cellAt_lt hx).2.2 (a.testBit j), hB.vertical_match hx hy hbad hj⟩
  · -- the last cell
    intro x hx
    have hs : [Sym.cell cacc, Sym.stop] <:+ S.wordOf B :=
      ⟨Sym.start :: (X0 ++ (S.blockFrom D S.a0 ++ Y) ++ Sym.sep :: M), by rw [hwe]; simp⟩
    obtain ⟨t, i, hci, he⟩ := S.suffix_wordOf_cell hs
    have ht := (hB.cellAt_lt hci).1
    have hi1 : i + 1 = 2 ^ S.m := by
      rcases hB.tail_cases hci with ⟨c', -, he'⟩ | ⟨h, -⟩
      · rw [he', hB.bitsOf_eq] at he; simp at he
      · exact h
    have ht1 : t + 1 = B.length := by
      by_contra hne
      have hlt : t + 1 < B.length := by omega
      rw [S.tailFrom_of_ge (by rw [S.getD_eq_getElem' ht, hB.length_eq _ (List.getElem_mem ht)]; omega),
        S.after_drop_of_lt hlt] at he
      simp at he
    have e1 : t = B.length - 1 := by omega
    have e2 : i = 2 ^ S.m - 1 := by omega
    rw [← e1, ← e2, hci] at hx
    cases hx
    exact hacc

/-- **The succinct encoding.** Some word of `K` has no factor in `⋂ⱼ Lⱼ` iff some table is
valid. -/
theorem exists_word_iff_valid (hG : Good S) :
    (∃ w, PMatch S.Kpat w ∧ ∀ f, f <:+: w → ¬ ∀ j < S.m, ∃ pat ∈ S.Lpats j, PMatch pat f) ↔
      ∃ B, S.Valid B := by
  constructor
  · rintro ⟨w, hK, hno⟩; exact valid_of_word hG hK hno
  · rintro ⟨B, hB⟩; exact exists_word_of_valid hG hB

end Sys

end Proof
