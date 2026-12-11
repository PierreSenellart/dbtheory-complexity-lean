import Proof.LowerSound

/-!
# Soundness of the simulation, rule by rule
-/

namespace FCProof.Lower

open Problem FCProof Turing

noncomputable section

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable {tm : MultiTapeTM k Bool State} {x : List Bool} {m O : ℕ}

theorem moveInputPosNat_le (n j : ℕ) (d : SignType) : moveInputPosNat n j d ≤ n + 1 := by
  unfold moveInputPosNat; omega

theorem cfg_zero_inputPos : (cfg tm x 0).inputPos.val = 1 := by
  simp [cfg_zero, MultiTapeNTM.initCfg, Cfg.init]

theorem dir_cases (s : SignType) : s = 0 ∨ s = 1 ∨ s = -1 := by
  rcases s with _ | _ | _ <;> simp

section

variable (hm : 0 < m) {θ : Subst} (hθ : IsWSubst 0 w0 θ)
include hm hθ

local notation "V" => val (NB k) m θ

theorem one_lt_two_pow : 1 < 2 ^ m := Nat.one_lt_two_pow (by omega)

theorem sound_initCtl (hO : O < 2 ^ m)
    (hbody : ∀ φ ∈ (initCtlRule tm m O).body, AtomHolds w0 (M tm x m O) θ φ) :
    (initCtlRule tm m O).headArgs.map θ ∈ M tm x m O (initCtlRule tm m O).head := by
  apply head_mem hθ
  have h0 : V 0 = 0 := constA_val hθ (by positivity) fun φ hφ =>
    hbody φ (by simp only [initCtlRule, mkRule, List.mem_append]; exact Or.inl (Or.inl hφ))
  have h2 : V 2 = 1 := constA_val hθ (one_lt_two_pow hm hθ) fun φ hφ =>
    hbody φ (by simp only [initCtlRule, mkRule, List.mem_append]; exact Or.inl (Or.inr hφ))
  have hh : ∀ i : Fin k, V (hB i) = O := fun i => constA_val hθ hO fun φ hφ =>
    hbody φ (by
      simp only [initCtlRule, mkRule, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and]
      exact Or.inr ⟨i, hφ⟩)
  refine ⟨0, ?_, by simp [cfg_zero, MultiTapeNTM.initCfg, Cfg.init],
    by simp [cfg_zero, MultiTapeNTM.initCfg, Cfg.init, outAbs], fun i => ?_⟩
  · rw [ctlBs_map, ctlVals, h0, h2, cfg_zero_inputPos]
    congr 2
    apply List.map_congr_left
    intro i _
    rw [hh i]
    simp [hpos, cfg_zero, MultiTapeNTM.initCfg, Cfg.init]
  · simp [hpos, cfg_zero, MultiTapeNTM.initCfg, Cfg.init]

theorem sound_initCell {ρ : Rule} (hρ : ρ ∈ initCellRules k State m)
    (hbody : ∀ φ ∈ ρ.body, AtomHolds w0 (M tm x m O) θ φ) :
    ρ.headArgs.map θ ∈ M tm x m O ρ.head := by
  simp only [initCellRules, List.mem_map, List.mem_finRange, true_and] at hρ
  obtain ⟨i, rfl⟩ := hρ
  apply head_mem hθ
  have h0 : V 0 = 0 := constA_val hθ (by positivity) fun φ hφ =>
    hbody φ (by simp only [mkRule, List.mem_append]; exact Or.inl hφ)
  exact ⟨0, V 4, by simp [h0], by simp [cfg_zero, MultiTapeNTM.initCfg, Cfg.init]⟩

theorem sound_inSym (hx : x.length + 2 ≤ 2 ^ m) {ρ : Rule} (hρ : ρ ∈ inSymRules k State x m)
    (hbody : ∀ φ ∈ ρ.body, AtomHolds w0 (M tm x m O) θ φ) :
    ρ.headArgs.map θ ∈ M tm x m O ρ.head := by
  simp only [inSymRules, List.mem_map, List.mem_range] at hρ
  obtain ⟨j, hj, rfl⟩ := hρ
  apply head_mem hθ
  have h2 : V 2 = j := constA_val hθ (by omega) fun φ hφ => hbody φ hφ
  exact ⟨j, by simp [h2], by omega, rfl⟩

theorem sound_moveIn (hx : x.length + 2 ≤ 2 ^ m) {ρ : Rule} (hρ : ρ ∈ moveInRules k State x m)
    (hbody : ∀ φ ∈ ρ.body, AtomHolds w0 (M tm x m O) θ φ) :
    ρ.headArgs.map θ ∈ M tm x m O ρ.head := by
  simp only [moveInRules, List.mem_flatMap, List.mem_map, List.mem_range] at hρ
  obtain ⟨d, -, j, hj, rfl⟩ := hρ
  apply head_mem hθ
  have h2 : V 2 = j := constA_val hθ (by omega) fun φ hφ =>
    hbody φ (by simp only [mkRule, List.mem_append]; exact Or.inl hφ)
  have h3 : V 3 = moveInputPosNat x.length j d :=
    constA_val hθ (by have := moveInputPosNat_le x.length j d; omega) fun φ hφ =>
      hbody φ (by simp only [mkRule, List.mem_append]; exact Or.inr hφ)
  exact ⟨j, by simp [h2, h3], by omega⟩

theorem sound_succ {ρ : Rule} (hρ : ρ ∈ succRules k State m)
    (hbody : ∀ φ ∈ ρ.body, AtomHolds w0 (M tm x m O) θ φ) :
    ρ.headArgs.map θ ∈ M tm x m O ρ.head := by
  simp only [succRules, List.mem_map, List.mem_range] at hρ
  obtain ⟨j, hj, rfl⟩ := hρ
  apply head_mem hθ
  have hb0 : ∀ i, i < m → AtomHolds w0 (M tm x m O) θ
      (if i < j then eqBitA (vnum (NB k) 0 i) true
        else if i = j then eqBitA (vnum (NB k) 0 i) false
        else copyA (vnum (NB k) 0 i) (vnum (NB k) 0 i)) := fun i hi =>
    hbody _ (by
      simp only [mkRule, List.mem_append, succBody0, List.mem_map, List.mem_range]
      exact Or.inl ⟨i, hi, rfl⟩)
  have hb1 : ∀ i, i < m → AtomHolds w0 (M tm x m O) θ
      (if i < j then eqBitA (vnum (NB k) 1 i) false
        else if i = j then eqBitA (vnum (NB k) 1 i) true
        else copyA (vnum (NB k) 1 i) (vnum (NB k) 0 i)) := fun i hi =>
    hbody _ (by
      simp only [mkRule, List.mem_append, succBody1, List.mem_map, List.mem_range]
      exact Or.inr ⟨i, hi, rfl⟩)
  have key : V 1 = V 0 + 1 := by
    apply succ_of_bits hj (val_lt _ _ _ _) (val_lt _ _ _ _)
    · intro i hi
      have := hb0 i (by omega)
      rw [if_pos hi, eqBitA_holds_iff hθ] at this
      rw [testBit_val (by omega), this]
    · have := hb0 j hj
      rw [if_neg (lt_irrefl j), if_pos rfl, eqBitA_holds_iff hθ] at this
      rw [testBit_val hj, this]
    · intro i hi
      have := hb1 i (by omega)
      rw [if_pos hi, eqBitA_holds_iff hθ] at this
      rw [testBit_val (by omega), this]
    · have := hb1 j hj
      rw [if_neg (lt_irrefl j), if_pos rfl, eqBitA_holds_iff hθ] at this
      rw [testBit_val hj, this]
    · intro i hji him
      have := hb1 i him
      rw [if_neg (by omega), if_neg (by omega), copyA_holds_iff hθ] at this
      rw [testBit_val him, testBit_val him, bitOf, bitOf, this]
  exact ⟨V 0, by simp [key]⟩

theorem sound_neq {ρ : Rule} (hρ : ρ ∈ neqRules k State m)
    (hbody : ∀ φ ∈ ρ.body, AtomHolds w0 (M tm x m O) θ φ) :
    ρ.headArgs.map θ ∈ M tm x m O ρ.head := by
  simp only [neqRules, List.mem_flatMap, List.mem_map, List.mem_range] at hρ
  obtain ⟨j, hj, b, -, rfl⟩ := hρ
  apply head_mem hθ
  have h0 := hbody (eqBitA (vnum (NB k) 0 j) b) (by simp [mkRule])
  have h1 := hbody (eqBitA (vnum (NB k) 1 j) (!b)) (by simp [mkRule])
  rw [eqBitA_holds_iff hθ, ← testBit_val hj] at h0 h1
  refine ⟨V 0, V 1, rfl, fun h => ?_⟩
  rw [h, h1] at h0
  cases b <;> simp at h0

theorem sound_transCtl (d : TData k State)
    (hbody : ∀ φ ∈ (transCtlRule tm m d).body, AtomHolds w0 (M tm x m O) θ φ) :
    (transCtlRule tm m d).headArgs.map θ ∈ M tm x m O (transCtlRule tm m d).head := by
  apply head_mem hθ
  obtain ⟨t, h0, h1, h2, hh, hq, ho, hstep, h3, hpos1, hneg1⟩ := trans_sound hm hθ d hbody
  have hpos' : ∀ i : Fin k, hpos tm x O (t + 1) i = hpos tm x O t i + (dir (d.act tm) i : ℤ) := by
    intro i
    simp only [hpos, hstep, Action.apply_workTapePos, dir]
    ring
  refine ⟨t + 1, ?_, ?_, ?_, fun i => ?_⟩
  · simp only [List.map_cons, ctlVals, List.map_map]
    have hip : (cfg tm x (t + 1)).inputPos.val = V 3 := by
      rw [hstep, Action.apply_inputPos, val_moveInputPos_eq_moveInputPosNat, h3, h2]
    rw [h1, hip]
    congr 2
    · apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, newHB]
      rw [hpos' i]
      rcases dir_cases (dir (d.act tm) i) with hd | hd | hd
      · rw [if_pos hd, (hh i).1, hd]; simp
      · rw [if_neg (by rw [hd]; decide), hpos1 i hd, (hh i).1, hd]
        have := (hh i).2
        simp only [SignType.coe_one]
        omega
      · rw [if_neg (by rw [hd]; decide)]
        have e := hneg1 i hd
        rw [(hh i).1] at e
        have := (hh i).2
        rw [hd]
        simp only [SignType.coe_neg, SignType.coe_one]
        omega
  · rw [hstep, Action.apply_state]
  · rw [hstep, Action.apply_output, outAbs_append, ho]
  · rw [hpos' i]
    have := (hh i).2
    rcases dir_cases (dir (d.act tm) i) with hd | hd | hd
    · rw [hd]; simpa using this
    · rw [hd]; simp only [SignType.coe_one]; omega
    · have e := hneg1 i hd
      rw [(hh i).1] at e
      rw [hd]; simp only [SignType.coe_neg, SignType.coe_one]; omega

theorem sound_transCell (d : TData k State) (i : Fin k)
    (hbody : ∀ φ ∈ (transCellRule tm m d i).body, AtomHolds w0 (M tm x m O) θ φ) :
    (transCellRule tm m d i).headArgs.map θ ∈ M tm x m O (transCellRule tm m d i).head := by
  apply head_mem hθ
  obtain ⟨t, h0, h1, h2, hh, hq, ho, hstep, -, -, -⟩ := trans_sound hm hθ d hbody
  have hcell : (cfg tm x t).workTapeSymbols i = d.2.2.1 i := by
    obtain ⟨t', p, hp, hs⟩ := rel_pred hm hθ (hbody (relA k State m (.cell i (d.2.2.1 i)) [0, hB i])
      (by simp [transCellRule, mkRule, transBody]))
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨hp1, hp2⟩ := hp
    rw [← hp1, h0] at hs
    rw [← hp2, (hh i).1, Int.toNat_of_nonneg (hh i).2, hpos, add_sub_cancel_right] at hs
    exact hs
  refine ⟨t + 1, V (hB i), by simp [h1], ?_⟩
  rw [hstep, Action.apply_workTapes_eq_ite, (hh i).1, Int.toNat_of_nonneg (hh i).2, hpos,
    add_sub_cancel_right, if_pos rfl]
  rw [Cfg.workTapeSymbols] at hcell
  rw [hcell]

theorem sound_inertia (e : IData k State)
    (hbody : ∀ φ ∈ (inertiaRule m e).body, AtomHolds w0 (M tm x m O) θ φ) :
    (inertiaRule m e).headArgs.map θ ∈ M tm x m O (inertiaRule m e).head := by
  obtain ⟨i, s, q, o⟩ := e
  apply head_mem hθ
  obtain ⟨t', p, hp, hs⟩ := rel_pred hm hθ (hbody (relA k State m (.cell i s) [0, 4])
    (by simp [inertiaRule, mkRule]))
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
  obtain ⟨t, h0, -, hh, hq, -⟩ := ctl_pred hm hθ (hbody (relA k State m (.ctl (some q) o) (ctlBs k))
    (by simp [inertiaRule, mkRule]))
  obtain ⟨a, b, hab, hne⟩ := rel_pred hm hθ (hbody (relA k State m .neq [4, hB i])
    (by simp [inertiaRule, mkRule]))
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hab
  obtain ⟨c, hc⟩ := rel_pred hm hθ (hbody (relA k State m .succ [0, 1])
    (by simp [inertiaRule, mkRule]))
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hc
  refine ⟨t + 1, V 4, by simp only [List.map_cons, List.map_nil, hc.2, ← hc.1, h0], ?_⟩
  rw [cfg_succ, MultiTapeTM.step_of_state hq, Action.apply_workTapes_eq_ite]
  have hpne : ((V 4 : ℕ) : ℤ) - O ≠ (cfg tm x t).workTapePos i := by
    intro heq
    apply hne
    rw [← hab.1, ← hab.2, (hh i).1, hpos, ← heq]
    simp
  rw [if_neg hpne]
  rw [← hp.1, h0] at hs
  rw [hp.2]
  exact hs

theorem sound_ans {ρ : Rule} (hρ : ρ = ansRule k State m)
    (hbody : ∀ φ ∈ ρ.body, AtomHolds w0 (M tm x m O) θ φ) :
    ρ.headArgs.map θ ∈ M tm x m O ρ.head := by
  subst hρ
  apply head_mem hθ
  obtain ⟨t, -, -, -, hq, ho⟩ := ctl_pred hm hθ (hbody (relA k State m (.ctl none (.one true)) (ctlBs k))
    (by simp [ansRule, mkRule]))
  exact ⟨rfl, t, hq, outAbs_eq_one_true ho⟩

end

/-- **Soundness**: the true model is closed under all rules. -/
theorem M_closed (hm : 0 < m) (hO : O < 2 ^ m) (hx : x.length + 2 ≤ 2 ^ m) :
    ∀ ρ ∈ rules tm x m O, ∀ θ : Subst, IsWSubst 0 w0 θ →
      (∀ φ ∈ ρ.body, AtomHolds w0 (M tm x m O) θ φ) → ρ.headArgs.map θ ∈ M tm x m O ρ.head := by
  intro ρ hρ θ hθ hbody
  simp only [rules, List.mem_append, List.mem_singleton] at hρ
  rcases hρ with ((((((((hρ | hρ) | hρ) | hρ) | hρ) | hρ) | hρ) | hρ) | hρ)
  · subst hρ; exact sound_initCtl hm hθ hO hbody
  · exact sound_initCell hm hθ hρ hbody
  · exact sound_inSym hm hθ hx hρ hbody
  · exact sound_moveIn hm hθ hx hρ hbody
  · exact sound_succ hm hθ hρ hbody
  · exact sound_neq hm hθ hρ hbody
  · simp only [transRules, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_finRange,
      true_and] at hρ
    obtain ⟨d, -, rfl | ⟨i, rfl⟩⟩ := hρ
    · exact sound_transCtl hm hθ d hbody
    · exact sound_transCell hm hθ d i hbody
  · simp only [inertiaRules, List.mem_map] at hρ
    obtain ⟨e, -, rfl⟩ := hρ
    exact sound_inertia hm hθ e hbody
  · exact sound_ans hm hθ hρ hbody

end

end FCProof.Lower
