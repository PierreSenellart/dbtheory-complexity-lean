import Proof.Concrete

/-! # The concrete instance is an instance of the schema (for a good machine) -/

namespace Proof

open DescriptiveComplexity Spec

namespace Conc

noncomputable section

open Classical

variable {A : Type} [LinearOrder A] [Fintype A] [Nonempty A] {M : TMData A}

/-- The good case: a well-formed deterministic machine with a start state. -/
def GoodM (M : TMData A) : Prop := M.WellFormed ∧ M.Deterministic ∧ ∃ q, M.Start q

theorem initCfg_isInit (h : GoodM M) : M.IsInit (initCfg M) := by
  obtain ⟨hwf, -, hq⟩ := h
  obtain ⟨c, hc, -⟩ := TMData.exists_isInit hwf hq.choose_spec
  have hmin : ∃ p, MinPos M.Le M.Posn p := ⟨c.head, hc.2.1⟩
  refine ⟨?_, ?_, fun p => ?_⟩
  · simp only [initCfg, startSt, dif_pos hq]; exact hq.choose_spec
  · simp only [initCfg, pminE, dif_pos hmin]; exact hmin.choose_spec
  · simp only [initCfg, initSym]
    split_ifs with h1 h2
    · exact Or.inl h1.choose_spec
    · push_neg at h1
      exact Or.inr ⟨h1, h2.choose_spec⟩
    · exact absurd hwf.2.2.2.1 h2

/-- The context of the run. -/
def ctx (h : GoodM M) : TMP.Ctx M :=
  have hp := TMP.exists_posL (M := M) h.1.1
  { posL := hp.choose
    nodup := hp.choose_spec.1
    mem := hp.choose_spec.2.1
    sorted := hp.choose_spec.2.2
    c0 := initCfg M
    init := initCfg_isInit h }

variable (h : GoodM M)

/-- The path variables, in order. -/
def pathVars : List (Slot A) := [Slot.Va, Slot.Vb] ++ (ctx h).posL.map Slot.Vp ++ [Slot.Vc, Slot.Vl]

theorem pathVars_length : (pathVars h).length = (ctx h).posL.length + 4 := by
  simp [pathVars]

theorem pathVars_nodup : (pathVars h).Nodup := by
  have hn := (ctx h).nodup
  simp only [pathVars, List.append_assoc, List.nodup_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, List.nodup_nil, List.mem_map, List.mem_append]
  refine ⟨⟨by simp, by simp⟩, ⟨List.Nodup.map (fun _ _ h => by cases h; rfl) hn, by simp, ?_⟩, ?_⟩
  · intro a ha b hb; obtain ⟨x, -, rfl⟩ := ha; rcases hb with rfl | rfl <;> simp
  · intro a ha b hb
    rcases ha with rfl | rfl <;> rcases hb with ⟨x, -, rfl⟩ | rfl | rfl <;> simp

def pv (i : ℕ) : Slot A := (pathVars h).getD i Slot.Vl

def W : ℕ := (ctx h).posL.length + 3

/-- The schema read by the instance. -/
def sch : Sch (Lab A) where
  nG := nm (Slot.G : Slot A)
  nF := nm (Slot.F : Slot A)
  nN := nm (Slot.N : Slot A)
  q ℓ := nm (Slot.Q ℓ)
  x i := nm (pv h i)
  W := W h
  path := pathA M
  InitErr k ℓ := ℓ ≠ initLabV M (pv h k)
  Err := ErrC M

theorem pv_lt (i : ℕ) (hi : i < (pathVars h).length) : pv h i = (pathVars h)[i] := by
  simp [pv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem pv_zero : pv h 0 = Slot.Va := by simp [pv, pathVars]
theorem pv_one : pv h 1 = Slot.Vb := by simp [pv, pathVars]
theorem pv_pos (j : ℕ) (hj : j < (ctx h).posL.length) : pv h (j + 2) = Slot.Vp (ctx h).posL[j] := by
  simp [pv, pathVars, List.getD_eq_getElem?_getD, List.getElem?_append_right, hj,
    List.getElem?_append_left]
theorem pv_c : pv h ((ctx h).posL.length + 2) = Slot.Vc := by
  simp [pv, pathVars, List.getD_eq_getElem?_getD, List.getElem?_append_right]
theorem pv_l : pv h (W h) = Slot.Vl := by
  simp [pv, pathVars, W, List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem pv_cases (i : ℕ) (hi : i ≤ W h) :
    i = 0 ∨ i = 1 ∨ (∃ j, ∃ hj : j < (ctx h).posL.length, i = j + 2) ∨
      i = (ctx h).posL.length + 2 ∨ i = W h := by
  simp only [W] at hi ⊢
  rcases Nat.lt_or_ge i 2 with h2 | h2
  · omega
  · rcases Nat.lt_or_ge i ((ctx h).posL.length + 2) with h3 | h3
    · exact Or.inr (Or.inr (Or.inl ⟨i - 2, by omega, by omega⟩))
    · omega

theorem minPos_choose (hex : ∃ p, MinPos M.Le M.Posn p) (hlen : 0 < (ctx h).posL.length) :
    hex.choose = (ctx h).posL[0] := by
  obtain ⟨_, he⟩ := ((ctx h).minPos_iff h.1.1 _).mp hex.choose_spec
  exact he.symm

theorem posL_ne : 0 < (ctx h).posL.length := by
  obtain ⟨p, hp⟩ := h.1.2.1
  have := ((ctx h).mem p).mpr hp
  exact List.length_pos_of_mem this

theorem pmin_eq : pmin M = Slot.Vp ((ctx h).posL[0]'(posL_ne h)) := by
  have hex : ∃ p, MinPos M.Le M.Posn p :=
    ⟨_, ((ctx h).minPos_iff h.1.1 _).mpr ⟨posL_ne h, rfl⟩⟩
  simp only [pmin, dif_pos hex, minPos_choose h hex (posL_ne h)]

theorem succV_pv (i : ℕ) (hi : i < W h) : succV M (pv h i) = pv h (i + 1) := by
  have hlin := h.1.1
  rcases pv_cases h i hi.le with rfl | rfl | ⟨j, hj, rfl⟩ | rfl | rfl
  · rw [pv_zero, pv_one]; rfl
  · rw [pv_one, show 1 + 1 = 0 + 2 from rfl, pv_pos h 0 (posL_ne h)]
    exact pmin_eq h
  · rw [pv_pos h j hj]
    simp only [succV]
    by_cases hj1 : j + 1 < (ctx h).posL.length
    · have hs : SuccPos M.Le M.Posn (ctx h).posL[j] (ctx h).posL[j + 1] :=
        ((ctx h).succPos_iff hlin _ _).mpr ⟨j, hj1, rfl, rfl⟩
      have hex : ∃ q, SuccPos M.Le M.Posn (ctx h).posL[j] q := ⟨_, hs⟩
      rw [dif_pos hex, show j + 2 + 1 = (j + 1) + 2 by omega, pv_pos h (j + 1) hj1]
      obtain ⟨k, hk, e1, e2⟩ := ((ctx h).succPos_iff hlin _ _).mp hex.choose_spec
      have := (ctx h).getElem_inj (by omega) hj e1
      subst this
      exact congrArg Slot.Vp e2.symm
    · have hex : ¬ ∃ q, SuccPos M.Le M.Posn (ctx h).posL[j] q := by
        rintro ⟨q, hq⟩
        obtain ⟨k, hk, e1, -⟩ := ((ctx h).succPos_iff hlin _ _).mp hq
        have := (ctx h).getElem_inj (by omega) hj e1
        omega
      rw [dif_neg hex, show j + 2 + 1 = (ctx h).posL.length + 2 by omega, pv_c]
  · rw [pv_c, show (ctx h).posL.length + 2 + 1 = W h from rfl, pv_l]; rfl
  · exact absurd hi (lt_irrefl _)

theorem mem_srcs (σ : Slot A) : σ ∈ srcs M ↔ ∃ i < W h, pv h i = σ := by
  constructor
  · intro hσ
    simp only [srcs, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
      or_false] at hσ
    rcases hσ with ((rfl | rfl) | ⟨x, hx, rfl⟩) | rfl
    · exact ⟨0, by simp [W], pv_zero h⟩
    · exact ⟨1, by simp [W], pv_one h⟩
    · simp only [posAs, List.mem_filter, decide_eq_true_eq] at hx
      obtain ⟨j, hj, rfl⟩ := (ctx h).exists_idx hx.2
      exact ⟨j + 2, by simp only [W]; omega, pv_pos h j hj⟩
    · exact ⟨_, by simp [W], pv_c h⟩
  · rintro ⟨i, hi, rfl⟩
    rcases pv_cases h i hi.le with rfl | rfl | ⟨j, hj, rfl⟩ | rfl | rfl
    · rw [pv_zero]; simp [srcs]
    · rw [pv_one]; simp [srcs]
    · rw [pv_pos h j hj]
      simp only [srcs, posAs, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq,
        Slot.Vp.injEq]
      exact Or.inl (Or.inr ⟨_, ⟨mem_as _, (ctx h).posn_get j hj⟩, rfl⟩)
    · rw [pv_c]; simp [srcs]
    · exact absurd hi (lt_irrefl _)

theorem pv_inj {i j : ℕ} (hi : i ≤ W h) (hj : j ≤ W h) (e : pv h i = pv h j) : i = j := by
  have hl := pathVars_length h
  rw [pv_lt h i (by simp only [W] at hi; omega), pv_lt h j (by simp only [W] at hj; omega)] at e
  exact (pathVars_nodup h).getElem_inj_iff.mp e

theorem sch_good : (sch h).Good (inst M).rules := by
  have hW : 3 ≤ W h := by simp [W]
  have hne : ∀ {σ τ : Slot A}, σ ≠ τ → nm σ ≠ nm τ := fun hst e => hst (nm_inj e)
  refine ⟨hW, fun i j hi hj e => pv_inj h hi hj (nm_inj e),
    fun a b e => by dsimp only [sch] at e; have := nm_inj e; cases this; rfl,
    by dsimp only [sch]; exact hne (by simp),
    by dsimp only [sch]; exact hne (by simp),
    by dsimp only [sch]; exact hne (by simp),
    fun ℓ => by dsimp only [sch]; exact hne (by simp),
    fun ℓ => by dsimp only [sch]; exact hne (by simp),
    fun ℓ => by dsimp only [sch]; exact hne (by simp),
    ?_, ?_, ⟨Lab.sep⟩⟩
  · intro a
    simp only [sch, pathA, List.mem_map]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      obtain ⟨i, hi, rfl⟩ := (mem_srcs h σ).mp hσ
      exact ⟨i, hi, by rw [succV_pv h i hi]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨pv h i, (mem_srcs h _).mpr ⟨i, hi, rfl⟩, by rw [succV_pv h i hi]⟩
  · intro r
    have p2 : pv h 2 = succV M Slot.Vb := by rw [← succV_pv h 1 (by omega), pv_one]
    have hgf : ruleOf M RD.gf = (sch h).gfR := by simp [Sch.gfR, ruleOf, sch, pv_zero]
    have hch : ∀ ℓ, ruleOf M (RD.ch ℓ) = (sch h).chR ℓ := fun ℓ => by
      simp [Sch.chR, ruleOf, sch, pv_zero, pv_one]
    have hini : ∀ i ℓ, ruleOf M (RD.ini (pv h i) ℓ) = (sch h).inR i ℓ := fun i ℓ => by
      simp [Sch.inR, ruleOf, sch, pv_zero]
    have hwin : ∀ a b c d, ruleOf M (RD.win a b c d) = (sch h).wiR a b c d := fun a b c d => by
      simp [Sch.wiR, ruleOf, sch, pv_zero, pv_one, p2, pv_l]
    simp only [inst, List.mem_map]
    constructor
    · rintro ⟨rd, hrd, rfl⟩
      rcases (mem_rdReal M rd).mp hrd with rfl | ⟨ℓ, rfl⟩ | ⟨σ, ℓ, hσ, herr, rfl⟩ |
        ⟨a, b, c, d, herr, rfl⟩
      · exact Or.inl hgf
      · exact Or.inr (Or.inl ⟨ℓ, hch ℓ⟩)
      · obtain ⟨i, hi, rfl⟩ := (mem_srcs h σ).mp hσ
        exact Or.inr (Or.inr (Or.inl ⟨i, ℓ, hi, herr, (hini i ℓ)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨a, b, c, d, herr, hwin a b c d⟩))
    · rintro (rfl | ⟨ℓ, rfl⟩ | ⟨i, ℓ, hi, herr, rfl⟩ | ⟨a, b, c, d, herr, rfl⟩)
      · exact ⟨_, (mem_rdReal M _).mpr (Or.inl rfl), hgf⟩
      · exact ⟨_, (mem_rdReal M _).mpr (Or.inr (Or.inl ⟨ℓ, rfl⟩)), hch ℓ⟩
      · exact ⟨_, (mem_rdReal M _).mpr (Or.inr (Or.inr (Or.inl
          ⟨pv h i, ℓ, (mem_srcs h _).mpr ⟨i, hi, rfl⟩, herr, rfl⟩))), hini i ℓ⟩
      · exact ⟨_, (mem_rdReal M _).mpr (Or.inr (Or.inr (Or.inr ⟨a, b, c, d, herr, rfl⟩))),
          hwin a b c d⟩

/-! ### The schema reads the run -/

theorem sch_W : (sch h).W = (ctx h).L + 1 := by simp [sch, W, TMP.Ctx.L]

theorem sch_init (k : ℕ) (hk : k < (sch h).W) (ℓ : Lab A) :
    (sch h).InitErr k ℓ ↔ ℓ ≠ (ctx h).u k := by
  have hL : (ctx h).L = (ctx h).posL.length + 2 := rfl
  have e : initLabV M (pv h k) = (ctx h).u k := by
    rcases pv_cases h k hk.le with rfl | rfl | ⟨j, hj, rfl⟩ | rfl | rfl
    · rw [pv_zero, (ctx h).u_init 0 (by omega), TMP.Ctx.rowLab_small _ _ _ (by omega)]; rfl
    · rw [pv_one, (ctx h).u_init 1 (by omega), TMP.Ctx.rowLab_small _ _ _ (by omega)]; rfl
    · rw [pv_pos h j hj, (ctx h).u_init _ (by omega), TMP.Ctx.rowLab_cell _ _ _ hj]; rfl
    · rw [pv_c, show (ctx h).posL.length + 2 = 1 * (ctx h).L by omega, (ctx h).u_sep]; rfl
    · exact absurd hk (lt_irrefl _)
  simp only [sch, e]

end

end Conc

end Proof
