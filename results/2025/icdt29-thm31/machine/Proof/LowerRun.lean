import Proof.LowerComplete

/-!
# Completeness along the run, and correctness of the simulation
-/

namespace FCProof.Lower

open Problem FCProof Turing

noncomputable section

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable {tm : MultiTapeTM k Bool State} {x : List Bool} {m O : ℕ}

local notation "EE" => FCProof.E (prog tm x m O) w0

variable (tm x m O) in
def ctlFact (t : ℕ) : Prop :=
  tw m (ctlVals tm x O t) ∈
    EE (rnum (Rel.ctl (cfg tm x t).state (outAbs (cfg tm x t).output) : Rel k State))

variable (tm x m O) in
def cellFact (t : ℕ) (i : Fin k) (p : ℕ) : Prop :=
  tw m [t, p] ∈ EE (rnum (Rel.cell i ((cfg tm x t).workTapes i ((p : ℤ) - O)) : Rel k State))

theorem forall_of_map {l L : List ℕ} {f : ℕ → ℕ} {B : ℕ} (h : l.map f = L)
    (hL : ∀ v ∈ L, v < B) : ∀ b ∈ l, f b < B :=
  fun _ hb => hL _ (h ▸ List.mem_map_of_mem hb)

theorem inputPos_le (t : ℕ) : (cfg tm x t).inputPos.val ≤ x.length + 1 := by
  have := (cfg tm x t).inputPos.isLt; omega

section

variable {T : ℕ} (hm : 0 < m) (hTO : T < O) (hOT : O + T < 2 ^ m) (hx : x.length + 2 ≤ 2 ^ m)
include hm hTO hOT hx

theorem hpos_bounds {t : ℕ} (ht : t ≤ T) (i : Fin k) :
    0 ≤ hpos tm x O t i ∧ (hpos tm x O t i).toNat < 2 ^ m := by
  have := MultiTapeTM.abs_workTapePos_runFrom_le (tm := tm) x t i
  rw [abs_le] at this
  unfold hpos cfg
  constructor <;> omega

theorem ctlVals_lt {t : ℕ} (ht : t ≤ T) : ∀ v ∈ ctlVals tm x O t, v < 2 ^ m := by
  intro v hv
  simp only [ctlVals, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hv
  rcases hv with rfl | rfl | ⟨i, rfl⟩
  · omega
  · have := inputPos_le (tm := tm) (x := x) t; omega
  · exact (hpos_bounds hm hTO hOT hx ht i).2

omit hm hTO hOT hx in
theorem mem_rules_initCtl : mkRule k State m (.ctl (some tm.q₀) .nil) (ctlBs k)
    (constA (NB k) m 0 0 ++ constA (NB k) m 2 1 ++
      (List.finRange k).flatMap fun i : Fin k => constA (NB k) m (hB i.val) O) ∈ rules tm x m O := by
  simp [rules, initCtlRule]

theorem ctlFact_zero : ctlFact tm x m O 0 := by
  have hO : O < 2 ^ m := by omega
  have h1 : 1 < 2 ^ m := Nat.one_lt_two_pow (by omega)
  have := fire (f := bf (k := k) 0 0 1 0 0 (fun _ => O) (fun _ => 0))
    (mem_rules_initCtl (tm := tm) (x := x) (m := m) (O := O)) ctlBs_lt (by
      intro b hb
      simp only [ctlBs, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hb
      rcases hb with rfl | rfl | ⟨i, rfl⟩ <;> simp <;> omega) (by
      intro φ hφ
      simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at hφ
      rcases hφ with (hφ | hφ) | ⟨i, hφ⟩
      · exact constA_thetaOf (by simp [NB]) (by simp) φ hφ
      · exact constA_thetaOf (by simp [NB]) (by simp) φ hφ
      · exact constA_thetaOf (hB_lt i) (by simp) φ hφ)
  have e1 : (ctlBs k).map (bf (k := k) 0 0 1 0 0 (fun _ => O) (fun _ => 0)) = ctlVals tm x O 0 := by
    rw [ctlBs_map, ctlVals, cfg_zero_inputPos]
    simp [hpos, cfg_zero, MultiTapeNTM.initCfg, Cfg.init]
  have e2 : (cfg tm x 0).state = some tm.q₀ := by simp [cfg_zero, MultiTapeNTM.initCfg, Cfg.init]
  have e3 : outAbs (cfg tm x 0).output = .nil := by
    simp [cfg_zero, MultiTapeNTM.initCfg, Cfg.init, outAbs]
  unfold ctlFact
  rw [e2, e3, ← e1]
  exact this

theorem cellFact_zero (i : Fin k) {p : ℕ} (hp : p < 2 ^ m) : cellFact tm x m O 0 i p := by
  have hmem : mkRule k State m (.cell i none) [0, 4] (constA (NB k) m 0 0 ++ trivA (NB k) m 4) ∈
      rules tm x m O := by
    simp only [rules, List.mem_append, List.mem_singleton]
    left; left; left; left; left; left; left; right
    simp [initCellRules]
  have := fire (f := bf (k := k) 0 0 0 0 p (fun _ => 0) (fun _ => 0)) hmem (by simp [NB])
    (by simp; omega) (by
      intro φ hφ
      rcases List.mem_append.mp hφ with hφ | hφ
      · exact constA_thetaOf (by simp [NB]) (by simp) φ hφ
      · exact trivA_holds (isWSubst_thetaOf _ _) φ hφ)
  unfold cellFact
  simpa [cfg_zero, MultiTapeNTM.initCfg, Cfg.init] using this

theorem fact_succ {t : ℕ} (ht : t + 1 ≤ T) {q : State} (hq : (cfg tm x t).state = some q)
    (hctl : ctlFact tm x m O t) (hcell : ∀ i, ∀ p < 2 ^ m, cellFact tm x m O t i p) :
    ctlFact tm x m O (t + 1) ∧ ∀ i, ∀ p < 2 ^ m, cellFact tm x m O (t + 1) i p := by
  set c := cfg tm x t with hc
  let d : TData k State := (q, c.inputSymbol, c.workTapeSymbols, outAbs c.output)
  have hact : d.act tm = tm.tr q c.inputSymbol c.workTapeSymbols := rfl
  have hstep : cfg tm x (t + 1) = (d.act tm).apply c := by
    rw [cfg_succ, MultiTapeTM.step_of_state hq]; rfl
  have hd : d ∈ (allTData : List (TData k State)) := Finset.mem_toList.mpr (Finset.mem_univ _)
  have htT : t ≤ T := by omega
  have hpos' : ∀ i : Fin k, hpos tm x O (t + 1) i = hpos tm x O t i + (dir (d.act tm) i : ℤ) := by
    intro i
    simp only [hpos, hstep, Action.apply_workTapePos, dir]
    ring
  have hb := hpos_bounds (tm := tm) hm hTO hOT hx htT
  have hb1 := hpos_bounds (tm := tm) hm hTO hOT hx ht
  have hip : (cfg tm x (t + 1)).inputPos.val =
      moveInputPosNat x.length c.inputPos.val (d.act tm).inputTape := by
    rw [hstep, Action.apply_inputPos, val_moveInputPos_eq_moveInputPosNat]
  -- the block valuation
  let f : ℕ → ℕ → ℕ := fun p => bf t (t + 1) c.inputPos.val (cfg tm x (t + 1)).inputPos.val p
    (fun i => (hpos tm x O t i).toNat) (fun i => (hpos tm x O (t + 1) i).toNat)
  have hctlBs : ∀ p, (ctlBs k).map (f p) = ctlVals tm x O t := by
    intro p
    rw [ctlBs_map, ctlVals]
    simp [f, c]
  have hbody : ∀ p, ∀ φ ∈ transBody tm m d, AtomHolds w0 EE (thetaOf (NB k) (f p)) φ := by
    intro p φ hφ
    simp only [transBody, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_finRange, true_and, List.mem_flatMap] at hφ
    rcases hφ with ((((rfl | rfl | rfl) | ⟨i, rfl⟩) | rfl) | ⟨i, hφ⟩)
    · refine relA_holds_E ctlBs_lt (forall_of_map (hctlBs p) (ctlVals_lt hm hTO hOT hx htT)) ?_
      rw [hctlBs p]
      unfold ctlFact at hctl
      rw [hq] at hctl
      exact hctl
    · exact relA_holds_E (by simp [NB]) (by simp [f]; omega) (by simpa [f] using (E_succ (k := k)
        (tm := tm) (x := x) (O := O) (v := t) (by omega)))
    · exact relA_holds_E (by simp [NB]) (by simp [f]; have := inputPos_le (tm := tm) (x := x) t; omega)
        (by
          have := E_inSym (k := k) (tm := tm) (O := O) hx (inputPos_le (tm := tm) (x := x) t)
          simpa [f, ← Cfg.inputSymbol_eq_inputAt] using this)
    · refine relA_holds_E (by simp [NB, hB]; omega) (by
        intro b hb'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
        rcases hb' with rfl | rfl
        · simp [f]; omega
        · simp only [f, bfh]; exact (hb i).2) ?_
      have := hcell i _ (hb i).2
      unfold cellFact at this
      simp only [List.map_cons, List.map_nil, f, bf0, bfh]
      rwa [Int.toNat_of_nonneg (hb i).1, hpos, add_sub_cancel_right] at this
    · refine relA_holds_E (by simp [NB]) (by
        have h1 := inputPos_le (tm := tm) (x := x) t
        have h2 := inputPos_le (tm := tm) (x := x) (t + 1)
        have h3 := moveInputPosNat_le x.length c.inputPos.val (d.act tm).inputTape
        simp [f]; omega) ?_
      have := E_moveIn (k := k) (tm := tm) (O := O) hx (inputPos_le (tm := tm) (x := x) t)
        (d.act tm).inputTape
      simpa [f, hip] using this
    · unfold moveAtoms at hφ
      split_ifs at hφ with h1 h2
      · simp only [List.mem_singleton] at hφ
        subst hφ
        refine relA_holds_E (by simp [hB_lt, h'B_lt]) (by simp [f, (hb i).2, (hb1 i).2]) ?_
        have e : (hpos tm x O (t + 1) i).toNat = (hpos tm x O t i).toNat + 1 := by
          rw [hpos' i, h1]; have := (hb i).1; simp only [SignType.coe_one]; omega
        simpa [f, e] using (E_succ (k := k) (tm := tm) (x := x) (O := O)
          (v := (hpos tm x O t i).toNat) (by rw [← e]; exact (hb1 i).2))
      · simp only [List.mem_singleton] at hφ
        subst hφ
        refine relA_holds_E (by simp [hB_lt, h'B_lt]) (by simp [f, (hb i).2, (hb1 i).2]) ?_
        have e : (hpos tm x O t i).toNat = (hpos tm x O (t + 1) i).toNat + 1 := by
          rw [hpos' i, h2]; have := (hb1 i).1; rw [hpos' i, h2] at this
          simp only [SignType.coe_neg, SignType.coe_one] at this ⊢; omega
        simpa [f, e] using (E_succ (k := k) (tm := tm) (x := x) (O := O)
          (v := (hpos tm x O (t + 1) i).toNat) (by rw [← e]; exact (hb i).2))
      · simp at hφ
  refine ⟨?_, fun i p hp => ?_⟩
  · -- the control fact
    have hmem : transCtlRule tm m d ∈ rules tm x m O := by
      simp only [rules, List.mem_append, List.mem_singleton]
      left; left; right
      simp only [transRules, List.mem_flatMap, List.mem_cons]
      exact ⟨d, hd, Or.inl rfl⟩
    have hbs : ∀ b ∈ 1 :: 3 :: (List.finRange k).map (newHB (d.act tm)), b < NB k := by
      intro b hb
      simp only [List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hb
      rcases hb with rfl | rfl | ⟨i, rfl⟩
      · simp [NB]
      · simp [NB]
      · unfold newHB; split_ifs
        · exact hB_lt i
        · exact h'B_lt i
    have hvals : (1 :: 3 :: (List.finRange k).map (newHB (d.act tm))).map (f 0) =
        ctlVals tm x O (t + 1) := by
      simp only [List.map_cons, List.map_map, ctlVals]
      congr 2
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, newHB]
      split_ifs with h0
      · simp [f, hpos' i, h0]
      · simp [f]
    have := fire hmem hbs (forall_of_map hvals (ctlVals_lt hm hTO hOT hx ht)) (hbody 0)
    rw [hvals] at this
    unfold ctlFact
    rw [hstep, Action.apply_state, Action.apply_output, outAbs_append]
    exact this
  · by_cases hpe : p = (hpos tm x O t i).toNat
    · -- the cell under the head
      have hmem : transCellRule tm m d i ∈ rules tm x m O := by
        simp only [rules, List.mem_append, List.mem_singleton]
        left; left; right
        simp only [transRules, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_finRange,
          true_and]
        exact ⟨d, hd, Or.inr ⟨i, rfl⟩⟩
      have := fire hmem (by have := hB_lt (k := k) i; simp [NB] at this ⊢; omega)
        (by
          intro b hb'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
          rcases hb' with rfl | rfl
          · simp [f]; omega
          · simp only [f, bfh]; exact (hb i).2) (hbody 0)
      unfold cellFact
      simp only [List.map_cons, List.map_nil, f, bf1, bfh] at this
      rw [← hpe] at this
      convert this using 3
      rw [hstep, Action.apply_workTapes_eq_ite, hpe, Int.toNat_of_nonneg (hb i).1, hpos,
        add_sub_cancel_right, if_pos rfl]
      rfl
    · -- inertia
      set s := c.workTapes i ((p : ℤ) - O) with hs
      have hmem : inertiaRule m (i, s, q, outAbs c.output) ∈ rules tm x m O := by
        simp only [rules, List.mem_append, List.mem_singleton]
        left; right
        simp only [inertiaRules, List.mem_map]
        exact ⟨(i, s, q, outAbs c.output), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
      have hpb : (hpos tm x O t i).toNat < 2 ^ m := (hb i).2
      have := fire (f := f p) hmem (by simp [NB]) (by simp [f]; constructor <;> omega) (by
        intro φ hφ
        simp only [inertiaRule, mkRule, List.mem_cons, List.not_mem_nil, or_false] at hφ
        rcases hφ with rfl | rfl | rfl | rfl
        · refine relA_holds_E (by simp [NB]) (by simp [f]; omega) ?_
          have := hcell i p hp
          unfold cellFact at this
          simpa [f] using this
        · refine relA_holds_E ctlBs_lt (forall_of_map (hctlBs p) (ctlVals_lt hm hTO hOT hx htT)) ?_
          rw [hctlBs p]
          unfold ctlFact at hctl
          rw [hq] at hctl
          exact hctl
        · refine relA_holds_E (by
            intro b hb'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
            rcases hb' with rfl | rfl
            · simp [NB]
            · exact hB_lt i) (by
            intro b hb'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
            rcases hb' with rfl | rfl
            · simp [f]; omega
            · simp only [f, bfh]; exact hpb) ?_
          simpa [f] using (E_neq (k := k) (tm := tm) (x := x) (O := O) hp hpb hpe)
        · exact relA_holds_E (by simp [NB]) (by simp [f]; omega) (by simpa [f] using (E_succ (k := k)
            (tm := tm) (x := x) (O := O) (v := t) (by omega))))
      unfold cellFact
      simp only [List.map_cons, List.map_nil, f, bf1, bf4] at this
      convert this using 3
      rw [hstep, Action.apply_workTapes_eq_ite, if_neg]
      intro heq
      apply hpe
      rw [show hpos tm x O t i = (p : ℤ) by unfold hpos; rw [← heq]; ring]
      simp

theorem complete_run : ∀ t ≤ T, (∀ t' < t, (cfg tm x t').state ≠ none) →
    ctlFact tm x m O t ∧ ∀ i, ∀ p < 2 ^ m, cellFact tm x m O t i p := by
  intro t
  induction t with
  | zero => exact fun _ _ => ⟨ctlFact_zero hm hTO hOT hx, fun i p hp => cellFact_zero hm hTO hOT hx i hp⟩
  | succ t ih =>
    intro ht hrun
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (hrun t (by omega))
    obtain ⟨h1, h2⟩ := ih (by omega) fun t' ht' => hrun t' (by omega)
    exact fact_succ hm hTO hOT hx ht hq h1 h2

end

/-- **Correctness of the simulation.** -/
theorem accepts_iff {T : ℕ} (hm : 0 < m) (hTO : T < O) (hOT : O + T < 2 ^ m)
    (hx : x.length + 2 ≤ 2 ^ m) (hT : (cfg tm x T).state = none) :
    Accepts (prog tm x m O) w0 ↔ (cfg tm x T).output = [true] := by
  have hhalt : ∀ t, (cfg tm x t).state = none → cfg tm x t = cfg tm x T := by
    intro t ht
    rcases le_total t T with h | h
    · exact (MultiTapeTM.runFrom_eq_of_halt tm _ h ht).symm
    · exact MultiTapeTM.runFrom_eq_of_halt tm _ h hT
  constructor
  · intro hacc
    have hsub := eval_subset (prog tm x m O) w0 (M tm x m O)
      (M_closed hm (by omega) hx) hacc
    obtain ⟨R, vs, hR, hτ, -, hP⟩ := hsub
    have : R = Rel.ans := rnum_injective hR
    subst this
    obtain ⟨-, t, ht, hout⟩ := hP
    rw [← hhalt t ht]; exact hout
  · intro hout
    classical
    have hex : ∃ t, (cfg tm x t).state = none := ⟨T, hT⟩
    let T' := Nat.find hex
    have hT' : (cfg tm x T').state = none := Nat.find_spec hex
    have hT'le : T' ≤ T := Nat.find_min' hex hT
    have hrun : ∀ t' < T', (cfg tm x t').state ≠ none := fun t' ht' => Nat.find_min hex ht'
    obtain ⟨hctl, -⟩ := complete_run hm (by omega : T' < O) (by omega) hx T' le_rfl hrun
    unfold ctlFact at hctl
    rw [hT', hhalt T' hT', hout] at hctl
    have hmem : ansRule k State m ∈ rules tm x m O := by simp [rules]
    have := fire (f := bf (k := k) T' 0 (cfg tm x T').inputPos.val 0 0
      (fun i => (hpos tm x O T' i).toNat) (fun _ => 0)) hmem (by simp) (by simp) (by
        intro φ hφ
        simp only [List.mem_singleton] at hφ
        subst hφ
        refine relA_holds_E ctlBs_lt (forall_of_map (by rw [ctlBs_map]; simp only [bf0, bf2, bfh]; rfl)
          (ctlVals_lt hm (by omega : T' < O) (by omega) hx le_rfl)) ?_
        rw [ctlBs_map]
        simp only [bf0, bf2, bfh]
        exact hctl)
    exact this

end

end FCProof.Lower
