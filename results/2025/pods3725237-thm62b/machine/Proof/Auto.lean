import Proof.Lang

/-!
# The automata of the reduction and their languages
-/

namespace Red

open Problem

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

/-! ### Cells -/

/-- The codes of the contents in `S`. -/
noncomputable def codesN (S : List Γ) : NFAData := unionList (S.map fun γ => chain (wpat (code γ)))

theorem mem_codesN {S : List Γ} {w : List Ltr} :
    w ∈ (codesN S).lang 8 ↔ ∃ γ ∈ S, w = code γ := by
  rw [codesN, mem_unionList]
  simp only [List.mem_map]
  constructor
  · rintro ⟨M, ⟨γ, hγ, rfl⟩, hw⟩
    exact ⟨γ, hγ, mt_wpat.1 (mem_chain_iff_mt.1 hw)⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨_, ⟨γ, hγ, rfl⟩, mem_chain_iff_mt.2 (mt_wpat.2 rfl)⟩

/-- Cells with counter matching `cp` and content in `S`. -/
noncomputable def cellN (cp : List (List ℕ)) (S : List Γ) : NFAData :=
  concat (chain ([4] :: cp)) (codesN S)

theorem mem_cellN {cp : List (List ℕ)} {S : List Γ} {w : List Ltr} :
    w ∈ (cellN cp S).lang 8 ↔ ∃ cw γ, Mt cw cp ∧ γ ∈ S ∧ w = cellW cw γ := by
  rw [cellN, mem_concat]
  constructor
  · rintro ⟨w1, w2, h1, h2, rfl⟩
    obtain ⟨a, cw, rfl, ha, hcw⟩ := mt_cons.1 (mem_chain_iff_mt.1 h1)
    obtain ⟨γ, hγ, rfl⟩ := mem_codesN.1 h2
    refine ⟨cw, γ, hcw, hγ, ?_⟩
    rw [cellW, show a = hs from Fin.ext (List.mem_singleton.1 ha)]
    rfl
  · rintro ⟨cw, γ, hcw, hγ, rfl⟩
    exact ⟨hs :: cw, code γ, mem_chain_iff_mt.2 (mt_cons.2 ⟨hs, cw, rfl, by simp [hs], hcw⟩),
      mem_codesN.2 ⟨γ, hγ, rfl⟩, rfl⟩

theorem flatten_cells {P : List Ltr → Γ → Prop} (ws : List (List Ltr))
    (h : ∀ v ∈ ws, ∃ cw γ, P cw γ ∧ v = cellW cw γ) :
    ∃ R : List (List Ltr × Γ), R.length = ws.length ∧ (∀ x ∈ R, P x.1 x.2) ∧
      ws.flatten = rowW R := by
  induction ws with
  | nil => exact ⟨[], rfl, by simp, rfl⟩
  | cons v ws ih =>
    obtain ⟨cw, γ, hP, rfl⟩ := h v (by simp)
    obtain ⟨R, hl, hR, he⟩ := ih fun v hv => h v (by simp [hv])
    refine ⟨(cw, γ) :: R, by simp [hl], ?_, by simp [rowW_cons, he]⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hP
    · exact hR x hx

theorem mem_star_cellN {cp : List (List ℕ)} {S : List Γ} {w : List Ltr} :
    w ∈ (star (cellN cp S)).lang 8 ↔
      ∃ R : List (List Ltr × Γ), (∀ x ∈ R, Mt x.1 cp ∧ x.2 ∈ S) ∧ w = rowW R := by
  rw [mem_star]
  constructor
  · rintro ⟨ws, hws, rfl⟩
    obtain ⟨R, -, hR, he⟩ := flatten_cells (P := fun cw γ => Mt cw cp ∧ γ ∈ S) ws
      (fun v hv => by
        obtain ⟨cw, γ, h1, h2, h3⟩ := mem_cellN.1 (hws v hv)
        exact ⟨cw, γ, ⟨h1, h2⟩, h3⟩)
    exact ⟨R, hR, he⟩
  · rintro ⟨R, hR, rfl⟩
    refine ⟨R.map fun x => cellW x.1 x.2, ?_, rfl⟩
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    exact mem_cellN.2 ⟨x.1, x.2, (hR x hx).1, (hR x hx).2, rfl⟩

theorem mem_plus_cellN {cp : List (List ℕ)} {S : List Γ} {w : List Ltr} :
    w ∈ (plus (cellN cp S)).lang 8 ↔
      ∃ R : List (List Ltr × Γ), R ≠ [] ∧ (∀ x ∈ R, Mt x.1 cp ∧ x.2 ∈ S) ∧ w = rowW R := by
  rw [mem_plus]
  constructor
  · rintro ⟨ws, hne, hws, rfl⟩
    obtain ⟨R, hl, hR, he⟩ := flatten_cells (P := fun cw γ => Mt cw cp ∧ γ ∈ S) ws
      (fun v hv => by
        obtain ⟨cw, γ, h1, h2, h3⟩ := mem_cellN.1 (hws v hv)
        exact ⟨cw, γ, ⟨h1, h2⟩, h3⟩)
    refine ⟨R, ?_, hR, he⟩
    rintro rfl
    exact hne (List.length_eq_zero_iff.1 hl.symm)
  · rintro ⟨R, hne, hR, rfl⟩
    refine ⟨R.map fun x => cellW x.1 x.2, by simpa using hne, ?_, rfl⟩
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    exact mem_cellN.2 ⟨x.1, x.2, (hR x hx).1, (hR x hx).2, rfl⟩

/-! ### Words without `$` -/

theorem flatten_map_singleton {α : Type} (w : List α) : (w.map fun a => [a]).flatten = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [List.map_cons, List.flatten_cons, ih, List.singleton_append]

/-- Words without `$`. -/
def noDlN : NFAData := star (chain [noDlS])

theorem mem_noDlN {w : List Ltr} : w ∈ noDlN.lang 8 ↔ dl ∉ w := by
  rw [noDlN, mem_star]
  constructor
  · rintro ⟨ws, hws, rfl⟩
    intro hd
    obtain ⟨v, hv, hdv⟩ := List.mem_flatten.1 hd
    obtain ⟨a, w', rfl, ha, hw'⟩ := mt_cons.1 (mem_chain_iff_mt.1 (hws v hv))
    rw [mt_nil] at hw'
    subst hw'
    rw [List.mem_singleton] at hdv
    subst hdv
    exact (mem_noDlS.1 ha) rfl
  · intro hw
    refine ⟨w.map fun a => [a], ?_, (flatten_map_singleton w).symm⟩
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
    exact mem_chain_iff_mt.2 (mt_cons.2 ⟨a, [], rfl, mem_noDlS.2 (fun h => hw (h ▸ ha)),
      mt_nil.2 rfl⟩)

/-! ### The first automaton `K₀` -/

/-- Pattern of the explicit initial cells: the first one has counter `0`. -/
noncomputable def initPat (N : ℕ) : List Γ → List (List ℕ)
  | [] => []
  | γ0 :: rest => cellP (zeroP N) γ0 ++ (rest.map (cellP (bitsP N))).flatten

/-- The explicit initial cells: contents `ex`, bit counters, the first one `0`. -/
def InitA (N : ℕ) (ex : List Γ) (A : List (List Ltr × Γ)) : Prop :=
  A.map Prod.snd = ex ∧ (∀ x ∈ A, IsBits N x.1) ∧ ∀ x ∈ A.head?, x.1 = List.replicate N b0

theorem mt_flatten_cellP {N : ℕ} {rest : List Γ} {w : List Ltr} :
    Mt w (rest.map (cellP (bitsP N))).flatten ↔
      ∃ A : List (List Ltr × Γ), A.map Prod.snd = rest ∧ (∀ x ∈ A, IsBits N x.1) ∧
        w = rowW A := by
  induction rest generalizing w with
  | nil =>
    simp only [List.map_nil, List.flatten_nil, mt_nil]
    constructor
    · rintro rfl; exact ⟨[], rfl, by simp, rfl⟩
    · rintro ⟨A, hA, -, rfl⟩
      rw [List.map_eq_nil_iff] at hA
      subst hA; rfl
  | cons γ rest ih =>
    simp only [List.map_cons, List.flatten_cons]
    constructor
    · intro h
      obtain ⟨w1, w2, rfl, h1, h2⟩ := mt_append.1 h
      obtain ⟨cw, hcw, rfl⟩ := mt_cellP_iff.1 h1
      obtain ⟨A, hA, hb, rfl⟩ := ih.1 h2
      refine ⟨(cw, γ) :: A, by simp [hA], ?_, by simp [rowW_cons]⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hcw
      · exact hb x hx
    · rintro ⟨A, hA, hb, rfl⟩
      rcases A with _ | ⟨x, A⟩
      · simp at hA
      · simp only [List.map_cons, List.cons.injEq] at hA
        obtain ⟨rfl, hA⟩ := hA
        rw [rowW_cons]
        exact mt_append_of (mt_cellP_iff.2 ⟨x.1, hb x (by simp), rfl⟩)
          (ih.2 ⟨A, hA, fun y hy => hb y (by simp [hy]), rfl⟩)

theorem mt_initPat {N : ℕ} {ex : List Γ} {w : List Ltr} :
    Mt w (initPat N ex) ↔ ∃ A, InitA N ex A ∧ w = rowW A := by
  rcases ex with _ | ⟨γ0, rest⟩
  · simp only [initPat, mt_nil, InitA]
    constructor
    · rintro rfl; exact ⟨[], ⟨rfl, by simp, by simp⟩, rfl⟩
    · rintro ⟨A, ⟨hA, -, -⟩, rfl⟩
      rw [List.map_eq_nil_iff] at hA
      subst hA; rfl
  · simp only [initPat]
    constructor
    · intro h
      obtain ⟨w1, w2, rfl, h1, h2⟩ := mt_append.1 h
      obtain ⟨cw, hcw, rfl⟩ := mt_cellP_iff.1 h1
      obtain ⟨A, hA, hb, rfl⟩ := mt_flatten_cellP.1 h2
      have hcw' := mt_zeroP.1 hcw
      refine ⟨(cw, γ0) :: A, ⟨by simp [hA], ?_, by simp [hcw']⟩, by simp [rowW_cons]⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [hcw']; exact mt_replicate.2 ⟨by simp, by simp [bitS, b0]⟩
      · exact hb x hx
    · rintro ⟨A, ⟨hA, hb, h0⟩, rfl⟩
      rcases A with _ | ⟨x, A⟩
      · simp at hA
      · simp only [List.map_cons, List.cons.injEq] at hA
        obtain ⟨rfl, hA⟩ := hA
        rw [rowW_cons]
        exact mt_append_of (mt_cellP_iff.2 ⟨x.1, mt_zeroP.2 (h0 x (by simp)), rfl⟩)
          (mt_flatten_cellP.2 ⟨A, hA, fun y hy => hb y (by simp [hy]), rfl⟩)

/-- The initial row: explicit cells, blank cells, the head cell at `2 ^ (N - 1)`, blank cells. -/
noncomputable def initN (N : ℕ) (ex : List Γ) (γb γh : Γ) : NFAData :=
  concat (chain (initPat N ex)) (concat (star (cellN (bitsP N) [γb]))
    (concat (cellN (headP N) [γh]) (star (cellN (bitsP N) [γb]))))

/-- Shape of the initial row. -/
def InitShape (N : ℕ) (ex : List Γ) (γb γh : Γ) (R0 : List (List Ltr × Γ)) : Prop :=
  ∃ A B C, R0 = A ++ B ++ (ctr N (2 ^ (N - 1)), γh) :: C ∧ InitA N ex A ∧
    ∀ x ∈ B ++ C, IsBits N x.1 ∧ x.2 = γb

theorem mem_initN {N : ℕ} (hN : 1 ≤ N) {ex : List Γ} {γb γh : Γ} {w : List Ltr} :
    w ∈ (initN N ex γb γh).lang 8 ↔ ∃ R0, InitShape N ex γb γh R0 ∧ w = rowW R0 := by
  simp only [initN, mem_concat, mem_chain_iff_mt, mt_initPat, mem_star_cellN, mem_cellN,
    mt_headP hN, List.mem_singleton]
  constructor
  · rintro ⟨w1, w2, ⟨A, hA, rfl⟩, ⟨w3, w4, ⟨B, hB, rfl⟩, ⟨w5, w6, ⟨cw, γ, hcw, hγ, rfl⟩,
      ⟨C, hC, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    subst hcw
    rw [hγ]
    refine ⟨A ++ B ++ (ctr N (2 ^ (N - 1)), γh) :: C, ⟨A, B, C, rfl, hA, ?_⟩, ?_⟩
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact ⟨(hB x hx).1, (hB x hx).2⟩
      · exact ⟨(hC x hx).1, (hC x hx).2⟩
    · simp [rowW_append, rowW_cons]
  · rintro ⟨R0, ⟨A, B, C, rfl, hA, hBC⟩, rfl⟩
    refine ⟨rowW A, rowW B ++ (cellW (ctr N (2 ^ (N - 1))) γh ++ rowW C), ⟨A, hA, rfl⟩,
      ⟨rowW B, cellW (ctr N (2 ^ (N - 1))) γh ++ rowW C, ⟨B, fun x hx => ?_, rfl⟩,
        ⟨cellW (ctr N (2 ^ (N - 1))) γh, rowW C, ⟨_, γh, rfl, rfl, rfl⟩, ⟨C, fun x hx => ?_, rfl⟩,
          rfl⟩, rfl⟩, by simp [rowW_append, rowW_cons]⟩
    · exact hBC x (by simp [hx])
    · exact hBC x (by simp [hx])

/-- All contents. -/
noncomputable def allL (Γ : Type) [Fintype Γ] : List Γ := Finset.univ.toList

theorem mem_allL (γ : Γ) : γ ∈ allL Γ := by simp [allL]

/-- The middle rows. -/
noncomputable def midN (N : ℕ) (Γ : Type) [Fintype Γ] [DecidableEq Γ] : NFAData :=
  star (concat (chain [[5]]) (plus (cellN (bitsP N) (allL Γ))))

theorem mem_midN {N : ℕ} {w : List Ltr} :
    w ∈ (midN N Γ).lang 8 ↔ ∃ Rs : List (List (List Ltr × Γ)),
      (∀ R ∈ Rs, R ≠ [] ∧ RowBits N R) ∧ w = (Rs.map fun R => dl :: rowW R).flatten := by
  rw [midN, mem_star]
  constructor
  · rintro ⟨ws, hws, rfl⟩
    induction ws with
    | nil => exact ⟨[], by simp, rfl⟩
    | cons v ws ih =>
      obtain ⟨Rs, hRs, he⟩ := ih (fun v hv => hws v (by simp [hv]))
      obtain ⟨w1, w2, h1, h2, rfl⟩ := mem_concat.1 (hws v (by simp))
      obtain ⟨a, w', rfl, ha, hw'⟩ := mt_cons.1 (mem_chain_iff_mt.1 h1)
      rw [mt_nil] at hw'
      subst hw'
      obtain ⟨R, hne, hR, rfl⟩ := mem_plus_cellN.1 h2
      refine ⟨R :: Rs, ?_, ?_⟩
      · intro R' hR'
        rcases List.mem_cons.1 hR' with rfl | hR'
        · exact ⟨hne, fun x hx => (hR x hx).1⟩
        · exact hRs R' hR'
      · simp only [List.flatten_cons, he, List.map_cons]
        rw [show a = dl from Fin.ext (List.mem_singleton.1 ha)]
        rfl
  · rintro ⟨Rs, hRs, rfl⟩
    refine ⟨Rs.map fun R => dl :: rowW R, ?_, by simp⟩
    intro v hv
    obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hv
    refine mem_concat.2 ⟨[dl], rowW R, mem_chain_iff_mt.2 (mt_cons.2 ⟨dl, [], rfl, by simp [dl],
      mt_nil.2 rfl⟩), mem_plus_cellN.2 ⟨R, (hRs R hR).1, fun x hx => ⟨(hRs R hR).2 x hx,
      mem_allL _⟩, rfl⟩, rfl⟩

/-- The last row, ending with a final cell with counter `2 ^ N - 1`. -/
noncomputable def finN (N : ℕ) (fin : List Γ) : NFAData :=
  concat (chain [[5]]) (concat (star (cellN (bitsP N) (allL Γ))) (cellN (oneP N) fin))

theorem mem_finN {N : ℕ} {fin : List Γ} {w : List Ltr} :
    w ∈ (finN N fin).lang 8 ↔ ∃ (D : List (List Ltr × Γ)) (γf : Γ), RowBits N D ∧ γf ∈ fin ∧
      w = dl :: rowW (D ++ [(List.replicate N b1, γf)]) := by
  simp only [finN, mem_concat, mem_chain_iff_mt, mem_star_cellN, mem_cellN, mt_oneP]
  constructor
  · rintro ⟨w1, w2, h1, ⟨w3, w4, ⟨D, hD, rfl⟩, ⟨cw, γ, rfl, hγ, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨a, w', rfl, ha, hw'⟩ := mt_cons.1 h1
    rw [mt_nil] at hw'
    subst hw'
    refine ⟨D, γ, fun x hx => (hD x hx).1, hγ, ?_⟩
    rw [show a = dl from Fin.ext (List.mem_singleton.1 ha)]
    simp [rowW_append, rowW_cons, rowW_nil]
  · rintro ⟨D, γf, hD, hγ, rfl⟩
    refine ⟨[dl], rowW D ++ cellW (List.replicate N b1) γf,
      mt_cons.2 ⟨dl, [], rfl, by simp [dl], mt_nil.2 rfl⟩,
      ⟨rowW D, cellW (List.replicate N b1) γf, ⟨D, fun x hx => ⟨hD x hx, mem_allL _⟩, rfl⟩,
        ⟨_, γf, rfl, hγ, rfl⟩, rfl⟩, ?_⟩
    simp [rowW_append, rowW_cons, rowW_nil]

/-- The automaton `K₀`: candidate encodings of accepting computations. -/
noncomputable def K0N (N : ℕ) (ex : List Γ) (γb γh : Γ) (fin : List Γ) : NFAData :=
  concat (initN N ex γb γh) (concat (midN N Γ) (finN N fin))

theorem mem_K0N {N : ℕ} (hN : 1 ≤ N) {ex : List Γ} {γb γh : Γ} {fin : List Γ} {u : List Ltr} :
    u ∈ (K0N N ex γb γh fin).lang 8 ↔
      ∃ R0 Rmid D γf, InitShape N ex γb γh R0 ∧ (∀ R ∈ Rmid, R ≠ [] ∧ RowBits N R) ∧
        RowBits N D ∧ γf ∈ fin ∧
        u = rowsW R0 (Rmid ++ [D ++ [(List.replicate N b1, γf)]]) := by
  simp only [K0N, mem_concat, mem_initN hN, mem_midN, mem_finN]
  constructor
  · rintro ⟨w1, w2, ⟨R0, h0, rfl⟩, ⟨w3, w4, ⟨Rmid, hmid, rfl⟩, ⟨D, γf, hD, hγ, rfl⟩, rfl⟩, rfl⟩
    refine ⟨R0, Rmid, D, γf, h0, hmid, hD, hγ, ?_⟩
    simp [rowsW, jn, Function.comp_def]
  · rintro ⟨R0, Rmid, D, γf, h0, hmid, hD, hγ, rfl⟩
    exact ⟨_, _, ⟨R0, h0, rfl⟩, ⟨_, _, ⟨Rmid, hmid, rfl⟩, ⟨D, γf, hD, hγ, rfl⟩, rfl⟩,
      by simp [rowsW, jn, Function.comp_def]⟩

end Red
