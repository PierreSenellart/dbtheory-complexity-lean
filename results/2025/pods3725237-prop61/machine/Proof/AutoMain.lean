import Proof.KMem
import Proof.NFAPoly
import Proof.Semantics

/-! # The instance built from a tile system, and its correctness -/

namespace Proof

open Problem

/-- The words `$ ⋯ $` with `j + 1` letters. -/
def dolNFA (j : ℕ) : NFAData := chain (List.replicate (j + 1) [4])

/-- The letter `$`. -/
def dol : Fin 5 := 4

theorem mem_dolNFA (j : ℕ) (x : List (Fin 5)) :
    x ∈ (dolNFA j).lang 5 ↔ x = List.replicate (j + 1) dol := by
  rw [dolNFA, mem_chain_lang]
  constructor
  · intro h
    have hl := h.length_eq
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    have := List.forall₂_iff_get.1 h |>.2 i h1 (by simpa [hl] using h1)
    simp at this
    simp [dol]; exact Fin.ext this
  · rintro rfl
    rw [List.forall₂_iff_get]
    simp [dol]

/-! ## Well-formedness -/

theorem bpat_wf (bc : List (Option Bool)) : ∀ S ∈ bpat bc, ∀ a ∈ S, a < 5 := by
  intro S hS a ha
  simp only [bpat, List.mem_map] at hS
  obtain ⟨o, -, rfl⟩ := hS
  cases o with
  | none => simp at ha; omega
  | some b => simp at ha; subst ha; cases b <;> simp [bitN]

theorem cellPat_wf (c : List Bool) (bc : List (Option Bool)) :
    ∀ S ∈ cellPat c bc, ∀ a ∈ S, a < 5 := by
  intro S hS a ha
  rcases List.mem_cons.1 hS with rfl | hS
  · simp at ha; omega
  · exact bpat_wf _ S hS a ha

theorem cellNFA_wf (cs : List (List Bool)) (bc : List (Option Bool)) :
    (cellNFA cs bc).WellFormed 5 := by
  apply union_wf
  intro A hA
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hA
  exact chain_wf _ (cellPat_wf c bc)

theorem dolNFA_wf (j : ℕ) : (dolNFA j).WellFormed 5 :=
  chain_wf _ (by intro S hS a ha; rw [List.eq_of_mem_replicate hS] at ha; simp at ha; omega)

theorem sepNFA_wf : sepNFA.WellFormed 5 := chain_wf _ (by simp)

namespace Sys

variable (S : Sys) (N : ℕ)

theorem FNFA_wf : (S.FNFA N).WellFormed 5 := by
  apply union_wf
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro A (rfl | rfl | rfl | rfl)
  · apply union_wf
    intro A hA
    simp only [List.mem_flatMap, List.mem_append, List.mem_map] at hA
    obtain ⟨i, -, (⟨b, -, rfl⟩ | ⟨l, -, b, -, rfl⟩)⟩ := hA <;>
      exact concat_wf _ _ (cellNFA_wf _ _) (cellNFA_wf _ _)
  · exact cellNFA_wf _ _
  · apply union_wf
    intro A hA
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hA
    exact concat_wf _ _ (cellNFA_wf _ _) (cellNFA_wf _ _)
  · exact cellNFA_wf _ _

theorem GNFA_wf (j : ℕ) : (S.GNFA N j).WellFormed 5 := by
  apply union_wf
  intro A hA
  simp only [List.mem_flatMap, List.mem_map] at hA
  obtain ⟨q, -, b, -, rfl⟩ := hA
  have hl : ∀ a, a < 5 → (loopThen nonSep a).WellFormed 5 := fun a ha =>
    loopThen_wf _ _ (by simp [nonSep]) ha
  exact concat_wf _ _ (cellNFA_wf _ _) (concat_wf _ _ (cellNFA_wf _ _) (concat_wf _ _
    (cellNFA_wf _ _) (concat_wf _ _ (hl 3 (by omega)) (concat_wf _ _ (hl 2 (by omega))
      (chain_wf _ (bpat_wf _))))))

theorem KNFA_wf (M0 : ℕ) (pcs : List (List Bool)) : (S.KNFA N M0 pcs).WellFormed 5 := by
  have hw0 : (S.wall0NFA N).WellFormed 5 := cellNFA_wf _ _
  have hend : (S.endNFA N).WellFormed 5 := concat_wf _ _ (cellNFA_wf _ _) sepNFA_wf
  have hcells : ∀ ts, (S.cellsNFA N ts).WellFormed 5 := fun ts => plus_wf _ (cellNFA_wf _ _)
  have hpre : (preNFA N M0 pcs).WellFormed 5 := by
    apply chain_wf
    intro T hT a ha
    rcases List.mem_append.1 hT with hT | hT
    · exact cellPat_wf _ _ T hT a ha
    · obtain ⟨c, -, hc⟩ := List.mem_flatMap.1 hT
      exact cellPat_wf _ _ T hc a ha
  have h0 : (S.row0NFA N M0 pcs).WellFormed 5 :=
    concat_wf _ _ hw0 (concat_wf _ _ (hcells _) (concat_wf _ _ hpre
      (concat_wf _ _ (hcells _) hend)))
  have hf : (S.rowfNFA N).WellFormed 5 :=
    concat_wf _ _ hw0 (concat_wf _ _ (cellNFA_wf _ _) (concat_wf _ _ (hcells _) hend))
  have hr : (S.rowNFA N).WellFormed 5 := concat_wf _ _ hw0 (concat_wf _ _ (hcells _) hend)
  apply union_wf
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro A (rfl | rfl)
  · exact concat_wf _ _ h0 hf
  · exact concat_wf _ _ h0 (concat_wf _ _ (plus_wf _ hr) hf)

/-! ## The instance -/

/-- The language `L_j`. -/
noncomputable def Lj (j : ℕ) : NFAData := union [S.GNFA N j, S.FNFA N, dolNFA j]

/-- The instance built from the tile system. -/
noncomputable def inst (M0 : ℕ) (pre : List S.T) : Instance :=
  ⟨S.KNFA N M0 (S.codes pre), (List.range N).map (S.Lj N)⟩

theorem bar_mem_of_F (x : List (Fin 5)) (h : x ∈ (S.FNFA N).lang 5) : bar ∈ x := by
  rw [mem_FNFA] at h
  rcases h with ⟨t1, a1, t2, a2, -, -, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t1, a1, t2, a2, -, -, -, rfl⟩ |
    ⟨t, a, -, -, rfl⟩ <;> simp [cellW]

theorem bar_mem_of_G (j : ℕ) (x : List (Fin 5)) (h : x ∈ S.G N j) : bar ∈ x := by
  obtain ⟨l, a1, m, a2, r, a3, X, Y, m', a4, -, -, -, -, -, -, -, -, rfl⟩ := h
  simp [cellW]

omit S in
theorem bar_not_mem_dol (m : ℕ) : bar ∉ List.replicate m dol := by
  intro h; exact absurd (List.eq_of_mem_replicate h) (by decide)

theorem mem_Lj (j : ℕ) (hj : j < N) (x : List (Fin 5)) :
    x ∈ (S.Lj N j).lang 5 ↔ x ∈ S.G N j ∨ x ∈ (S.FNFA N).lang 5 ∨ x = List.replicate (j + 1) dol := by
  rw [Lj, mem_union_lang]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rw [← S.mem_GNFA N j hj, ← mem_dolNFA]
  constructor
  · rintro ⟨A, (rfl | rfl | rfl), h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h) <;> exact ⟨_, by simp, h⟩

/-- A factor is in every `L_j` exactly when it is an error. -/
theorem forall_Lj_iff (hN : 2 ≤ N) (x : List (Fin 5)) :
    (∀ A ∈ (List.range N).map (S.Lj N), x ∈ A.lang 5) ↔ x ∈ S.E N := by
  simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  have hE : x ∈ S.E N ↔ (x ∈ S.F1 N ∨ x ∈ S.F2 N ∨ x ∈ S.F3 N ∨ x ∈ S.F4 N) ∨ x ∈ S.Gall N := by
    simp only [E, Set.mem_union]; tauto
  rw [hE, ← mem_FNFA, ← S.forall_G_iff N (by omega)]
  constructor
  · intro h
    by_cases hF : x ∈ (S.FNFA N).lang 5
    · exact Or.inl hF
    · right
      intro j hj
      rcases (S.mem_Lj N j hj x).1 (h j hj) with h1 | h1 | h1
      · exact h1
      · exact absurd h1 hF
      · -- `x` is a word of `$`, but some other `L_{j'}` forces a `|`
        exfalso
        obtain ⟨j', hj', hne⟩ : ∃ j' < N, j' ≠ j := ⟨if j = 0 then 1 else 0, by split <;> omega,
          by split <;> omega⟩
        rcases (S.mem_Lj N j' hj' x).1 (h j' hj') with h2 | h2 | h2
        · exact bar_not_mem_dol _ (h1 ▸ S.bar_mem_of_G N j' x h2)
        · exact hF h2
        · rw [h1] at h2
          have := congrArg List.length h2
          simp at this; omega
  · rintro (hF | hG) j hj
    · exact (S.mem_Lj N j hj x).2 (Or.inr (Or.inl hF))
    · exact (S.mem_Lj N j hj x).2 (Or.inl (hG j hj))

theorem bar_mem_of_E (x : List (Fin 5)) (h : x ∈ S.E N) : bar ∈ x := by
  simp only [E, Set.mem_union] at h
  rcases h with (((h | h) | h) | h) | h
  · exact S.bar_mem_of_F N x ((S.mem_FNFA N x).2 (Or.inl h))
  · exact S.bar_mem_of_F N x ((S.mem_FNFA N x).2 (Or.inr (Or.inl h)))
  · exact S.bar_mem_of_F N x ((S.mem_FNFA N x).2 (Or.inr (Or.inr (Or.inl h))))
  · exact S.bar_mem_of_F N x ((S.mem_FNFA N x).2 (Or.inr (Or.inr (Or.inr h))))
  · obtain ⟨l, a1, m, a2, r, a3, X, Y, m', -, -, -, -, -, -, rfl⟩ := h
    simp [cellW]

/-- **The automata part of the reduction.** -/
theorem isYes_inst_iff (M0 : ℕ) (p0 : S.T) (ps : List S.T) (hN : 2 ≤ N) (hM : 2 ≤ M0)
    (hM' : M0 + ps.length + 3 ≤ 2 ^ N) (hout : S.tout ≠ S.wall) (hp0 : p0 ≠ S.wall)
    (hps : ∀ p ∈ ps, p ≠ S.wall) (hacc : ∃ t, S.acc t = true ∧ t ≠ S.wall) :
    IsYes 5 (S.inst N M0 (p0 :: ps)) ↔ ¬ ∃ rows, S.ValidHist N M0 (p0 :: ps) rows := by
  have h0 : [] ∉ (S.row0NFA N M0 (S.codes (p0 :: ps))).lang 5 :=
    nil_not_mem_concat _ _ (S.nil_not_mem_wall0NFA N)
  have hLj : ∀ j < N, NonemptyNoEps ((S.Lj N j).lang 5) := by
    intro j hj
    refine ⟨⟨_, (S.mem_Lj N j hj _).2 (Or.inr (Or.inr rfl))⟩, fun h => ?_⟩
    rcases (S.mem_Lj N j hj _).1 h with h | h | h
    · exact absurd (S.bar_mem_of_G N j _ h) (by simp)
    · exact absurd (S.bar_mem_of_F N _ h) (by simp)
    · simp at h
  have hvalid : (S.inst N M0 (p0 :: ps)).Valid 5 := by
    refine ⟨S.KNFA_wf N _ _, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro A hA
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hA
      exact union_wf _ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro B (rfl | rfl | rfl)
        · exact S.GNFA_wf N j
        · exact S.FNFA_wf N
        · exact dolNFA_wf j)
    · -- a word of `K`
      obtain ⟨ta, hta, htw⟩ := hacc
      let z := List.replicate N false
      refine ⟨S.preRowW ((S.wall, z) :: [(S.tout, z)] ++ (p0, addrBits N M0) ::
          ps.map (fun t => (t, z)) ++ [(S.tout, z)] ++ [(S.wall, List.replicate N true)]) ++
        S.preRowW ((S.wall, z) :: (ta, z) :: [(S.tout, z)] ++ [(S.wall, List.replicate N true)]), ?_⟩
      change _ ∈ (S.KNFA N M0 (S.codes (p0 :: ps))).lang 5
      rw [KNFA, mem_union_lang]
      refine ⟨concat (S.row0NFA N M0 (S.codes (p0 :: ps))) (S.rowfNFA N), by simp, ?_⟩
      rw [mem_concat_lang _ _ h0]
      refine ⟨_, _, rfl, ?_, ?_⟩
      · rw [mem_row0NFA]
        refine ⟨[(S.tout, z)], [(S.tout, z)], ps.map (fun t => (t, z)), by simp, by simp,
          by simp [z], by simp [z], by simp [Function.comp_def], by simp [z], rfl⟩
      · rw [mem_rowfNFA]
        exact ⟨(ta, z), [(S.tout, z)], hta, htw, by simp [z], by simp, by simp [z, hout], rfl⟩
    · change [] ∉ (S.KNFA N M0 (S.codes (p0 :: ps))).lang 5
      rw [KNFA, mem_union_lang]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro ⟨A, (rfl | rfl), h⟩ <;> exact nil_not_mem_concat _ _ h0 h
    · intro A hA
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hA
      exact hLj j (List.mem_range.1 hj)
    · rintro ⟨A, hA, heq⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hA
      have hj := List.mem_range.1 hj
      have hmem : List.replicate (j + 1) dol ∈ factorClosure ((S.Lj N j).lang 5) :=
        ⟨[], _, [], (S.mem_Lj N j hj _).2 (Or.inr (Or.inr rfl)), by simp⟩
      rw [heq] at hmem
      obtain ⟨u, x, v, hx, hw⟩ := hmem
      have hxE := (S.forall_Lj_iff N hN x).1 hx
      have := S.bar_mem_of_E N x hxE
      have : bar ∈ List.replicate (j + 1) dol := by rw [hw]; simp [this]
      exact bar_not_mem_dol _ this
  unfold IsYes
  rw [contained_iff]
  simp only [hvalid, true_and]
  change (∀ w ∈ (S.KNFA N M0 (S.codes (p0 :: ps))).lang 5, ∃ u x v, w = u ++ x ++ v ∧
    ∀ A ∈ (List.range N).map (S.Lj N), x ∈ A.lang 5) ↔ _
  simp only [S.forall_Lj_iff N hN]
  constructor
  · rintro h ⟨rows, hrows⟩
    obtain ⟨u, x, v, hw, hx⟩ := h _ (S.histW_mem_KNFA N M0 p0 ps rows hN hM hM' hrows)
    exact S.noFactor_of_valid N hrows u x v hw hx
  · intro h w hw
    by_contra hne
    obtain ⟨rs, hK, rfl⟩ := S.kshape_of_mem_KNFA N M0 p0 ps hout hp0 hps w hw
    have hnf : NoFactor (S.E N) (S.preW rs) := fun u x v hw hx => hne ⟨u, x, v, hw, hx⟩
    have h2N : 2 ^ N ≥ M0 + 1 := by omega
    exact h ⟨_, S.valid_of_noFactor N (by omega) (by omega) hK hnf⟩

end Sys

end Proof
