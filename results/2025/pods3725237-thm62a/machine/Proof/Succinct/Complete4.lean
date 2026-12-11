import Proof.Succinct.Complete3

/-!
# Completeness: a word of `K` without factor in `⋂ⱼ Lⱼ` encodes a valid table
-/

namespace Proof

namespace Sys

variable {S : Sys}

open Sym

variable {w : List (Sym S.C)}

theorem stop_notMem_c0bitsL : (Sym.stop : Sym S.C) ∉ S.c0bitsL := by
  simp [c0bitsL, bitsL]

theorem sep_notMem_c0bitsL : (Sym.sep : Sym S.C) ∉ S.c0bitsL := by
  simp [c0bitsL, bitsL]

theorem stop_notMem_midL : (Sym.stop : Sym S.C) ∉ S.midL := by
  simp [midL, bitsL, cellsL]

theorem alph_of_c0bitsL {x : Sym S.C} (h : x ∈ S.c0bitsL) : x ∈ S.alph := by
  simp only [c0bitsL, List.mem_append, List.mem_map, List.mem_filter] at h
  rcases h with h | ⟨c, ⟨hc, -⟩, rfl⟩
  · obtain ⟨j, hj, b, rfl⟩ := S.mem_bitsL.1 h
    exact S.mem_alph.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, b, rfl⟩))))
  · exact S.mem_alph.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, hc, rfl⟩)))))

theorem alph_of_midL {x : Sym S.C} (h : x ∈ S.midL) : x ∈ S.alph := by
  simp only [midL, List.mem_append, List.mem_singleton] at h
  rcases h with (rfl | h) | h
  · exact S.mem_alph.2 (Or.inr (Or.inr (Or.inl rfl)))
  · obtain ⟨j, hj, b, rfl⟩ := S.mem_bitsL.1 h
    exact S.mem_alph.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, b, rfl⟩))))
  · obtain ⟨c, hc, rfl⟩ := S.mem_cellsL.1 h
    exact S.mem_alph.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, hc, rfl⟩)))))

theorem alph_of_blockFrom {cs : List S.C} {a : ℕ} (hcs : ∀ c ∈ cs, c ∈ S.cells) {x : Sym S.C}
    (h : x ∈ S.blockFrom cs a) : x ∈ S.alph := by
  rcases S.mem_blockFrom' h with h | ⟨c, hc, rfl⟩
  · obtain ⟨j, hj, b, rfl⟩ := S.mem_bitsL.1 h
    exact S.mem_alph.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, b, rfl⟩))))
  · exact S.mem_alph.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, hcs c hc, rfl⟩)))))

theorem nonSep_of_blockFrom {cs : List S.C} {a : ℕ} (hcs : ∀ c ∈ cs, c ∈ S.cells) {x : Sym S.C}
    (h : x ∈ S.blockFrom cs a) : x ∈ S.nonSep :=
  S.mem_nonSep.2 ⟨S.alph_of_blockFrom hcs h, fun he => S.sep_notMem_blockFrom (he ▸ h)⟩

/-- The decomposition of a word of `K`. -/
theorem kmatch_decomp (hG : Good S) (hK : PMatch S.Kpat w) :
    ∃ X0 D Y M cacc, w = .start :: (X0 ++ (S.blockFrom D S.a0 ++ Y) ++
        .sep :: (M ++ [.cell cacc, .stop])) ∧
      (∀ y ∈ X0, y ∈ S.c0bitsL) ∧ D.length = S.initSets.length ∧
      (∀ i (h : i < D.length) (h' : i < S.initSets.length), D[i] ∈ S.initSets[i]) ∧
      (∀ y ∈ Y, y ∈ S.c0bitsL) ∧ (∀ y ∈ M, y ∈ S.midL) ∧ cacc ∈ S.cells ∧
      S.acc cacc = true := by
  rw [Kpat, List.append_assoc, pmatch_append_iff] at hK
  obtain ⟨w1, w2, rfl, h1, h2⟩ := hK
  rw [pmatch_append_iff] at h2
  obtain ⟨v, w3, rfl, hv, h3⟩ := h2
  simp only [pmatch_cons_iff, gap_nil_iff, pmatch_nil_iff, List.mem_singleton, List.mem_map,
    List.mem_filter] at h1 h3
  obtain ⟨_, X0, _, rfl, rfl, hX0, rfl⟩ := h1
  obtain ⟨_, M, _, rfl, rfl, hM, _, _, _, rfl, ⟨cacc, ⟨hc, hacc⟩, rfl⟩, rfl, _, _, _, rfl, rfl,
    rfl, rfl⟩ := h3
  obtain ⟨D, Y, hD, hDL, hY, rfl⟩ := (S.pmatch_initPat_iff hG.initSets_ne_nil v).1 hv
  exact ⟨X0, D, Y, M, cacc, by simp, hX0, hD, hDL, hY, hM, hc, hacc⟩

/-- A word of `K` without local errors is a `KWord`. -/
theorem kword_of (hG : Good S) (hK : PMatch S.Kpat w)
    (hF : ∀ f, f <:+: w → ∀ pat ∈ S.Fpats, ¬ PMatch pat f) : KWord S w := by
  obtain ⟨X0, D, Y, M, cacc, rfl, hX0, hD, hDL, hY, hM, hc, hacc⟩ := kmatch_decomp hG hK
  have hDc : ∀ d ∈ D, d ∈ S.cells := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    exact hG.initSets_cells _ (List.getElem_mem (by omega)) _ (hDL i hi (by omega))
  have hmid : ∀ x ∈ X0 ++ (S.blockFrom D S.a0 ++ Y) ++ .sep :: M ++ [.cell cacc],
      x ∈ S.alph ∧ x ≠ .stop := by
    intro x hx
    rw [List.mem_append, List.mem_append, List.mem_cons, List.mem_append, List.mem_append,
      List.mem_singleton] at hx
    rcases hx with ((hx | hx | hx) | rfl | hx) | rfl
    · exact ⟨S.alph_of_c0bitsL (hX0 x hx), fun h => S.stop_notMem_c0bitsL (h ▸ hX0 x hx)⟩
    · exact ⟨S.alph_of_blockFrom hDc hx, fun h => S.stop_notMem_blockFrom (h ▸ hx)⟩
    · exact ⟨S.alph_of_c0bitsL (hY x hx), fun h => S.stop_notMem_c0bitsL (h ▸ hY x hx)⟩
    · exact ⟨by simp [alph], by simp⟩
    · exact ⟨S.alph_of_midL (hM x hx), fun h => S.stop_notMem_midL (h ▸ hM x hx)⟩
    · exact ⟨S.mem_alph.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨cacc, hc, rfl⟩))))), by simp⟩
  refine ⟨⟨_, rfl⟩, ⟨.start :: (X0 ++ (S.blockFrom D S.a0 ++ Y) ++ .sep :: M ++ [.cell cacc]),
    by simp, ?_⟩, ?_, hF⟩
  · intro h
    rw [List.mem_cons] at h
    rcases h with h | h
    · cases h
    · exact (hmid _ h).2 rfl
  · intro x hx
    have e : Sym.start :: (X0 ++ (S.blockFrom D S.a0 ++ Y) ++ .sep :: (M ++ [.cell cacc, .stop])) =
        .start :: (X0 ++ (S.blockFrom D S.a0 ++ Y) ++ .sep :: M ++ [.cell cacc]) ++ [.stop] := by
      simp
    rw [e, List.mem_append, List.mem_cons, List.mem_singleton] at hx
    rcases hx with (rfl | hx) | rfl
    · simp [alph]
    · exact (hmid x hx).1
    · simp [alph]

end Sys

end Proof
