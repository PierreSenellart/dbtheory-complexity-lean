import Proof.Succinct.KSound

/-!
# Soundness: the word of a valid table is in `K` and has no factor in `⋂ⱼ Lⱼ`
-/

namespace Proof

namespace Sys

variable {S : Sys}

open Sym

/-- The hypotheses on the system. -/
structure Good (S : Sys) : Prop where
  two_le_m : 2 ≤ S.m
  initSets_ne_nil : S.initSets ≠ []
  init_le : S.a0 + S.initSets.length ≤ 2 ^ S.m
  initSets_cells : ∀ D ∈ S.initSets, ∀ c ∈ D, c ∈ S.cells

variable {B : List (List S.C)}

theorem Valid.shape (hV : S.Valid B) (hm : 1 ≤ S.m) : Shape S B where
  one_le_m := hm
  ne_nil := by intro h; have := hV.two_le; simp [h] at this
  length_eq := hV.length_eq
  mem_cells := hV.mem_cells

theorem Valid.rowsOK (hV : S.Valid B) : RowsOK S B := ⟨hV.adj, hV.first, hV.last⟩

theorem cellAt_cons_zero {b : List S.C} {bs : List (List S.C)} {a : ℕ} (h : a < b.length) :
    S.cellAt (b :: bs) 0 a = some b[a] :=
  (S.cellAt_eq_some).2 ⟨by simp, h, rfl⟩

theorem Valid.kmatch (hG : Good S) (hV : S.Valid B) : PMatch S.Kpat (S.wordOf B) := by
  obtain ⟨B0, B1, Brest, rfl⟩ : ∃ B0 B1 Brest, B = B0 :: B1 :: Brest := by
    rcases B with _ | ⟨B0, _ | ⟨B1, Brest⟩⟩
    · have := hV.two_le; simp at this
    · have := hV.two_le; simp at this
    · exact ⟨B0, B1, Brest, rfl⟩
  have hW0 : B0.length = 2 ^ S.m := hV.length_eq _ (by simp)
  set len := S.initSets.length with hlen
  have hle := hG.init_le
  have hsplit : B0 = B0.take S.a0 ++ (B0.drop S.a0).take len ++ B0.drop (S.a0 + len) := by
    conv_lhs => rw [← List.take_append_drop S.a0 B0]
    rw [List.append_assoc]
    congr 1
    conv_lhs => rw [← List.take_append_drop len (B0.drop S.a0)]
    rw [List.drop_drop]
  have hlX : (B0.take S.a0).length = S.a0 := by simp; omega
  have hlD : ((B0.drop S.a0).take len).length = len := by simp; omega
  have hb0 : S.blockFrom B0 0 = S.blockFrom (B0.take S.a0) 0 ++
      (S.blockFrom ((B0.drop S.a0).take len) S.a0 ++ S.blockFrom (B0.drop (S.a0 + len))
        (S.a0 + len)) := by
    conv_lhs => rw [hsplit]
    rw [blockFrom_append, blockFrom_append, List.length_append, hlX, hlD]
    simp
  have hword : S.wordOf (B0 :: B1 :: Brest) = .start :: (S.blockFrom (B0.take S.a0) 0 ++
      (S.blockFrom ((B0.drop S.a0).take len) S.a0 ++ (S.blockFrom (B0.drop (S.a0 + len))
        (S.a0 + len) ++ .sep :: (S.blockFrom B1 0 ++ S.after Brest)))) := by
    simp [wordOf, tailFrom, after, hb0]
  rw [hword, Kpat, List.append_assoc, pmatch_append_iff]
  -- the cells of the first row
  have hcell0 : ∀ a (h : a < B0.length), (¬ (S.a0 ≤ a ∧ a < S.a0 + len) → S.c0 B0[a] = true) ∧
      (S.a0 ≤ a → a < S.a0 + len → B0[a] ∈ S.initSets.getD (a - S.a0) []) := by
    intro a h
    have := hV.init a B0[a] (cellAt_cons_zero h)
    exact ⟨this.2, this.1⟩
  have hc0mem : ∀ c ∈ B0, c ∈ S.cells := hV.mem_cells B0 (by simp)
  have hc0bits : ∀ (cs : List S.C) a, (∀ c ∈ cs, c ∈ S.cells ∧ S.c0 c = true) →
      ∀ y ∈ S.blockFrom cs a, y ∈ S.c0bitsL := by
    intro cs a hcs y hy
    simp only [c0bitsL, List.mem_append, List.mem_map, List.mem_filter]
    rcases S.mem_blockFrom' hy with h | ⟨c, hc, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨c, hcs c hc, rfl⟩
  refine ⟨.start :: S.blockFrom (B0.take S.a0) 0, _, rfl, ?_, ?_⟩
  · -- `start`, then the default cells before the explicit ones
    have hX : ∀ y ∈ S.blockFrom (B0.take S.a0) 0, y ∈ S.c0bitsL := by
      apply hc0bits
      intro c hc
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hc
      simp only [List.length_take] at ha
      rw [List.getElem_take]
      exact ⟨hc0mem _ (List.getElem_mem _), (hcell0 a (by omega)).1 (by omega)⟩
    have := PMatch.cons (S := [Sym.start]) (T := S.c0bitsL) (rest := []) (a := .start)
      (u := S.blockFrom (B0.take S.a0) 0) (v := []) (by simp) hX .nil
    simpa using this
  rw [pmatch_append_iff]
  refine ⟨S.blockFrom ((B0.drop S.a0).take len) S.a0 ++ S.blockFrom (B0.drop (S.a0 + len))
    (S.a0 + len), .sep :: (S.blockFrom B1 0 ++ S.after Brest), by simp, ?_, ?_⟩
  · rw [pmatch_initPat_iff hG.initSets_ne_nil]
    refine ⟨(B0.drop S.a0).take len, _, hlD, ?_, hc0bits _ _ ?_, rfl⟩
    · intro i h h'
      rw [List.getElem_take, List.getElem_drop]
      have := (hcell0 (S.a0 + i) (by omega)).2 (by omega) (by omega)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h'] using this
    · intro c hc
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hc
      simp only [List.length_drop] at ha
      rw [List.getElem_drop]
      exact ⟨hc0mem _ (List.getElem_mem _), (hcell0 (S.a0 + len + a) (by omega)).1 (by omega)⟩
  · -- the rest of the word
    have hne : ∀ r ∈ B1 :: Brest, r ≠ [] := by
      intro r hr h
      have := hV.length_eq r (by simp [hr])
      rw [h, List.length_nil] at this; have := Nat.two_pow_pos S.m; omega
    obtain ⟨M, hM, hMm⟩ := S.blockFrom_after_eq B1 Brest hne
      (fun r hr => hV.mem_cells r (List.mem_cons_of_mem _ hr))
    rw [hM]
    set c := ((B1 :: Brest).getLast (by simp)).getLast (hne _ (List.getLast_mem _)) with hc
    have hlast : ∀ (L : List (List S.C)) (hL : L ≠ []) (hr : L.getLast hL ≠ []),
        S.cellAt L (L.length - 1) ((L.getLast hL).length - 1) = some ((L.getLast hL).getLast hr) := by
      intro L hL hr
      unfold cellAt
      rw [← List.getLast?_eq_getElem?, List.getLast?_eq_some_getLast hL, Option.bind_some,
        ← List.getLast?_eq_getElem?, List.getLast?_eq_some_getLast hr]
    have hcB : S.cellAt (B0 :: B1 :: Brest) ((B0 :: B1 :: Brest).length - 1) (2 ^ S.m - 1) =
        some c := by
      have hl := hV.length_eq ((B1 :: Brest).getLast (by simp))
        (List.mem_cons_of_mem _ (List.getLast_mem _))
      have h1 := hlast (B0 :: B1 :: Brest) (by simp)
        (by rw [List.getLast_cons_cons]; exact hne _ (List.getLast_mem _))
      simp only [List.getLast_cons_cons] at h1
      rw [hl] at h1
      exact h1
    have hacc := hV.acc c hcB
    have hrow : (B1 :: Brest).getLast (by simp) ∈ B0 :: B1 :: Brest :=
      List.mem_cons_of_mem _ (List.getLast_mem _)
    have hcmem : c ∈ S.cells := hV.mem_cells _ hrow c (List.getLast_mem _)
    have hcs : Sym.cell c ∈ (S.cells.filter S.acc).map Sym.cell := by
      simp only [List.mem_map, List.mem_filter]
      exact ⟨c, ⟨hcmem, hacc⟩, rfl⟩
    have := PMatch.cons (S := [Sym.sep]) (T := S.midL) (a := .sep) (u := M)
      (v := [Sym.cell c, Sym.stop]) (by simp) hMm
      (PMatch.cons (u := []) (v := [Sym.stop]) (T := []) hcs (by simp)
        (PMatch.cons (u := []) (v := []) (S := [Sym.stop]) (T := []) (by simp) (by simp) .nil))
    simpa using this

theorem Valid.noFactor (hG : Good S) (hV : S.Valid B) :
    ∀ f, f <:+: S.wordOf B → ¬ ∀ j < S.m, ∃ pat ∈ S.Lpats j, PMatch pat f := by
  intro f hf hall
  have hB := hV.shape (by have := hG.two_le_m; omega)
  obtain ⟨r, hs⟩ := infix_iff_append_suffix.1 hf
  have hG' : ∀ j < S.m, ∃ x b, PMatch (S.gPat j x b) f := by
    intro j hj
    obtain ⟨pat, hpat, hm⟩ := hall j hj
    simp only [Lpats, List.mem_append, List.mem_singleton] at hpat
    rcases hpat with (h | h) | rfl
    · exact absurd hm (hB.not_F hV.rowsOK hf pat h)
    · simp only [Gpats, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
      obtain ⟨x, -, rfl | rfl⟩ := h
      · exact ⟨x, false, hm⟩
      · exact ⟨x, true, hm⟩
    · simp only [pmatch_cons_iff, gap_nil_iff, pmatch_nil_iff, List.mem_singleton] at hm
      obtain ⟨_, _, _, rfl, rfl, rfl, rfl⟩ := hm
      exact absurd (hf.subset (List.mem_cons_self ..)) S.dollar_notMem_wordOf
  obtain ⟨t, a, x, y, hx, hy, hbad⟩ := hB.G_bad hs hG'
  have := hV.bad t a x y hx hy
  rw [this] at hbad
  cases hbad

/-- **Soundness.** A valid table gives a word of `K` without factor in `⋂ⱼ Lⱼ`. -/
theorem exists_word_of_valid (hG : Good S) (hV : S.Valid B) :
    ∃ w, PMatch S.Kpat w ∧ ∀ f, f <:+: w → ¬ ∀ j < S.m, ∃ pat ∈ S.Lpats j, PMatch pat f :=
  ⟨S.wordOf B, hV.kmatch hG, hV.noFactor hG⟩

end Sys

end Proof
