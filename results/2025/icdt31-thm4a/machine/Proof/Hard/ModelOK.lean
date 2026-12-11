import Proof.Hard.Model

namespace Proof.Hard
open Problem Cslib Cslib.Logic.PL

variable {ps : List (ℕ × ℕ)} {ψ : CNF ℕ}

theorem ex_past (t : ℤ) (X : Prop) : (∃ t' < t, t' = 0 ∧ X) ↔ 0 < t ∧ X := by
  constructor
  · rintro ⟨t', h1, rfl, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨0, h1, rfl, h2⟩

theorem length_ww (t : ℤ) : (ww ps t).length = NN ps := length_wd _ _

theorem ww_succ {t : ℤ} (ht : 1 ≤ t - 1) : ww ps t = BitString.increment (ww ps (t - 1)) := by
  unfold ww
  rw [← wd_succ _ ht]; congr 1; ring

theorem take_all_iff (w : List Bool) {i : ℕ} (hi : i ≤ w.length) :
    (w.take i).all id = true ↔ ∀ j < i, w.getD j false = true := by
  simp only [List.all_eq_true, id_eq]
  constructor
  · intro h j hj
    have := h (w[j]) (List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp⟩)
    rwa [List.getD_eq_getElem _ _ (by omega)]
  · intro h x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    simp only [List.length_take] at hj
    have := h j (by omega)
    rwa [List.getD_eq_getElem _ _ (by omega), ← List.getElem_take] at this

/-- One step of the counter at index `i`. -/
theorem ww_getD_step {t : ℤ} (ht : 1 ≤ t - 1) {i : ℕ} (hi : i < NN ps) :
    (ww ps t).getD i false = ((ww ps (t - 1)).getD i false ^^ decide (∀ j < i, (ww ps (t - 1)).getD j false = true)) := by
  rw [ww_succ ht, getD_increment _ _ (by rw [length_ww]; exact hi)]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_eq, take_all_iff _ (by rw [length_ww]; omega)]

theorem ww_drop_step {t : ℤ} (ht : 1 ≤ t - 1) {i : ℕ}
    (h : ∃ j < i, (ww ps (t - 1)).getD j false = false) :
    (ww ps t).drop i = (ww ps (t - 1)).drop i := by
  rw [ww_succ ht, drop_increment _ _ h]

theorem drop_eq_cons (w : List Bool) {i : ℕ} (hi : i < w.length) :
    w.drop i = w.getD i false :: w.drop (i + 1) := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.drop_eq_getElem_cons hi

theorem Vf_succ {d : ℕ} (hd : d < NN ps) (u : List Bool) :
    Vf ps ψ (d + 1) u = if NN ps - d - 1 < NN ps ∧ (NN ps - d - 1) % 2 = 0 then
      Vf ps ψ d (false :: u) || Vf ps ψ d (true :: u)
      else Vf ps ψ d (false :: u) && Vf ps ψ d (true :: u) := by
  unfold Vf
  rw [V]
  have hl : (qlist ps).length = NN ps := by rw [length_qlist]; rfl
  rw [hl, snd_qlist ps _ (by rw [hl]; omega)]
  simp only [decide_eq_true_eq]
  split_ifs <;> first | rfl | omega

theorem asgt_eq (t : ℤ) {j : ℕ} (hj : j < NN ps) (hl : lastOcc ps j = true) :
    asgt ps t ((vs ps).getD j 0) = (ww ps t).getD (NN ps - (j + 1)) false := by
  unfold asgt
  have hvl : (vs ps).length = NN ps := by unfold vs NN; rw [QBF.length_roundVars]
  rw [updates_last (vs ps) _ (by rw [hvl, List.length_reverse, length_ww]) j (by omega) _ rfl
    (by simpa [lastOcc] using hl)]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse, length_ww]; omega),
    List.getElem_reverse, List.getD_eq_getElem _ _ (by rw [length_ww]; omega)]
  congr 1
  rw [length_ww]; omega

theorem getD_of_drop_eq {l l' : List Bool} {i : ℕ} (h : l.drop i = l'.drop i) :
    l.getD i false = l'.getD i false := by
  have := congrArg (fun x => x.getD 0 false) h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using this

theorem drop_succ_of_drop_eq {l l' : List Bool} {i : ℕ} (h : l.drop i = l'.drop i) :
    l.drop (i + 1) = l'.drop (i + 1) := by
  have := congrArg (List.drop 1) h
  simpa [List.drop_drop, Nat.add_comm] using this

/-! ### The rules hold in the intended model -/

theorem ok1 {t : ℤ} {x : ℕ} (h : t - 1 = 0 ∧ ∃ j < NN ps, x = 3 * (j + 1)) : MZero ps t [x] := by
  obtain ⟨ht, j, hj, rfl⟩ := h
  have : t = 1 := by omega
  subst this
  refine ⟨le_rfl, j + 1, by omega, by omega, rfl, ?_⟩
  simp [ww, wd_one]

theorem ok2 {t : ℤ} {x : ℕ} (h : MZero ps (t - 1) [x] ∧ MBE ps (t - 1) [x]) : MOne ps t [x] := by
  obtain ⟨⟨ht, k, hk1, hk2, hx, hb⟩, -, k', hk', hx', hbe⟩ := h
  rw [hx] at hx'; simp only [List.cons.injEq, and_true] at hx'
  have hkk : k' = k := by omega
  subst hkk
  refine ⟨by omega, k', hk1, hk2, hx, ?_⟩
  rw [ww_getD_step ht (by omega), hb]
  simp only [Bool.false_xor, decide_eq_true_eq]
  intro j hj; exact hbe j hj

theorem ok3 {t : ℤ} {x : ℕ} (h : MOne ps (t - 1) [x] ∧ MBE ps (t - 1) [x]) : MZero ps t [x] := by
  obtain ⟨⟨ht, k, hk1, hk2, hx, hb⟩, -, k', hk', hx', hbe⟩ := h
  rw [hx] at hx'; simp only [List.cons.injEq, and_true] at hx'
  have hkk : k' = k := by omega
  subst hkk
  refine ⟨by omega, k', hk1, hk2, hx, ?_⟩
  rw [ww_getD_step ht (by omega), hb]
  simp only [Bool.true_xor, Bool.not_eq_false', decide_eq_true_eq]
  intro j hj; exact hbe j hj

theorem ok4 {t : ℤ} {x : ℕ} (h : MOne ps (t - 1) [x] ∧ MNBE ps (t - 1) [x]) : MOne ps t [x] := by
  obtain ⟨⟨ht, k, hk1, hk2, hx, hb⟩, -, k', hk', hx', hbe⟩ := h
  rw [hx] at hx'; simp only [List.cons.injEq, and_true] at hx'
  have hkk : k' = k := by omega
  subst hkk
  refine ⟨by omega, k', hk1, hk2, hx, ?_⟩
  rw [ww_getD_step ht (by omega), hb]
  simp only [Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not]
  exact fun h' => hbe fun j hj => h' j hj

theorem ok5 {t : ℤ} {x : ℕ} (h : MZero ps (t - 1) [x] ∧ MNBE ps (t - 1) [x]) : MZero ps t [x] := by
  obtain ⟨⟨ht, k, hk1, hk2, hx, hb⟩, -, k', hk', hx', hbe⟩ := h
  rw [hx] at hx'; simp only [List.cons.injEq, and_true] at hx'
  have hkk : k' = k := by omega
  subst hkk
  refine ⟨by omega, k', hk1, hk2, hx, ?_⟩
  rw [ww_getD_step ht (by omega), hb]
  simp only [Bool.false_xor, decide_eq_false_iff_not]
  exact fun h' => hbe fun j hj => h' j hj

theorem ok6 {t : ℤ} {x : ℕ} (h : 0 < t ∧ x = 3 * NN ps) : MBE ps t [x] := by
  obtain ⟨ht, rfl⟩ := h
  exact ⟨by omega, NN ps, le_rfl, rfl, fun i hi => by omega⟩

theorem ok7 {t : ℤ} {x y : ℕ} (h : (0 < t ∧ ∃ j < NN ps, x = 3 * j ∧ y = 3 * (j + 1)) ∧
    MOne ps t [y] ∧ MBE ps t [y]) : MBE ps t [x] := by
  obtain ⟨⟨ht, j, hj, rfl, rfl⟩, ⟨-, k, -, -, hk, hb⟩, -, k', -, hk', hbe⟩ := h
  simp only [List.cons.injEq, and_true] at hk hk'
  refine ⟨by omega, j, by omega, rfl, fun i hi => ?_⟩
  by_cases hi' : i < NN ps - (j + 1)
  · exact hbe i (by omega)
  · rw [show i = NN ps - k by omega]; exact hb

theorem ok8 {t : ℤ} {x y : ℕ} (h : (0 < t ∧ ∃ j < NN ps, x = 3 * j ∧ y = 3 * (j + 1)) ∧
    MZero ps t [y]) : MNBE ps t [x] := by
  obtain ⟨⟨ht, j, hj, rfl, rfl⟩, ⟨-, k, -, -, hk, hb⟩⟩ := h
  simp only [List.cons.injEq, and_true] at hk
  refine ⟨by omega, j, by omega, rfl, fun hbe => ?_⟩
  have := hbe (NN ps - k) (by omega)
  rw [hb] at this; cases this

theorem ok9 {t : ℤ} {x y : ℕ} (h : (0 < t ∧ ∃ j < NN ps, x = 3 * j ∧ y = 3 * (j + 1)) ∧
    MNBE ps t [y]) : MNBE ps t [x] := by
  obtain ⟨⟨ht, j, hj, rfl, rfl⟩, ⟨-, k, -, hk, hb⟩⟩ := h
  simp only [List.cons.injEq, and_true] at hk
  refine ⟨by omega, j, by omega, rfl, fun hbe => hb fun i hi => hbe i (by omega)⟩

theorem ok10 {t : ℤ} {c v k : ℕ} (b : Bool)
    (h : (0 < t ∧ ∃ i < ψ.length, ∃ v0, (v0, b) ∈ ψ.getD i [] ∧ c = 3 * (i + 1) + 1 ∧ v = 3 * v0 + 2) ∧
      (0 < t ∧ ∃ j < NN ps, lastOcc ps j = true ∧ k = 3 * (j + 1) ∧ v = 3 * (vs ps).getD j 0 + 2))
    (hk : ∃ k', 1 ≤ k' ∧ k' ≤ NN ps ∧ k = 3 * k' ∧ (ww ps t).getD (NN ps - k') false = b) :
    MSat ps ψ t [c] := by
  obtain ⟨⟨ht, i, hi, v0, hv0, rfl, rfl⟩, -, j, hj, hl, rfl, hv⟩ := h
  obtain ⟨k', -, -, hk', hb⟩ := hk
  have hv' : v0 = (vs ps).getD j 0 := by omega
  have hkk : k' = j + 1 := by omega
  subst hv' hkk
  refine ⟨by omega, i, hi, rfl, ?_⟩
  unfold Clause.eval
  rw [List.any_eq_true]
  refine ⟨_, hv0, ?_⟩
  simp only [Literal.eval, beq_iff_eq]
  rw [asgt_eq t hj hl, hb]

theorem ok12 {t : ℤ} {x : ℕ} (h : 0 < t ∧ x = 1) : MSatUpTo ps ψ t [x] := by
  obtain ⟨ht, rfl⟩ := h
  exact ⟨by omega, 0, by omega, rfl, fun i hi => by omega⟩

theorem ok13 {t : ℤ} {x y : ℕ} (h : MSatUpTo ps ψ t [x] ∧
    (0 < t ∧ ∃ i < ψ.length, x = 3 * i + 1 ∧ y = 3 * (i + 1) + 1) ∧ MSat ps ψ t [y]) :
    MSatUpTo ps ψ t [y] := by
  obtain ⟨⟨ht, i1, hi1, hx, hall⟩, ⟨-, i, hi, rfl, rfl⟩, -, i2, hi2, hy, hc⟩ := h
  simp only [List.cons.injEq, and_true] at hx hy
  have h1 : i1 = i := by omega
  have h2 : i2 = i := by omega
  rw [h1] at hall
  rw [h2] at hc
  refine ⟨ht, i + 1, by omega, rfl, fun i' hi' => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | h
  · exact hall i' h
  · rw [h]; exact hc

theorem leaf_eq (t : ℤ) : leaf ps ψ (ww ps t) = CNF.eval (asgt ps t) ψ := rfl

theorem cnf_eval_iff (σ : ℕ → Bool) :
    CNF.eval σ ψ = true ↔ ∀ i < ψ.length, Clause.eval σ (ψ.getD i []) = true := by
  unfold CNF.eval
  rw [List.all_eq_true]
  constructor
  · intro h i hi; rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem _)
  · intro h c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
    have := h i hi; rwa [List.getD_eq_getElem _ _ hi] at this

theorem ok14 {t : ℤ} {x y : ℕ} (h : MSatUpTo ps ψ t [x] ∧ (0 < t ∧ x = 3 * ψ.length + 1) ∧
    0 < t ∧ y = 3 * NN ps) : MFin ps ψ t [y] := by
  obtain ⟨⟨ht, i1, hi1, hx, hall⟩, ⟨-, rfl⟩, -, rfl⟩ := h
  simp only [List.cons.injEq, and_true] at hx
  have : i1 = ψ.length := by omega
  subst this
  refine ⟨ht, NN ps, le_rfl, rfl, fun i hi => by omega, ?_⟩
  simp only [Nat.sub_self, List.drop_zero]
  unfold Vf
  rw [V, leaf_eq, cnf_eval_iff]
  exact hall

theorem ok15 {t : ℤ} {x y : ℕ} (h : MFin ps ψ (t - 1) [y] ∧ MZero ps (t - 1) [y] ∧
    0 < t ∧ ∃ j < NN ps, x = 3 * j ∧ y = 3 * (j + 1)) : MAcc ps ψ t [x] := by
  obtain ⟨⟨ht, k1, hk1, hy1, hbe, hV⟩, ⟨-, k2, -, -, hy2, hz⟩, -, j, hj, rfl, rfl⟩ := h
  simp only [List.cons.injEq, and_true] at hy1 hy2
  have e1 : k1 = j + 1 := by omega
  have e2 : k2 = j + 1 := by omega
  rw [e1] at hbe hV
  rw [e2] at hz
  obtain ⟨a, ha⟩ : ∃ a, NN ps - j = a + 1 := ⟨NN ps - j - 1, by omega⟩
  have ha' : NN ps - (j + 1) = a := by omega
  rw [ha'] at hV hz
  refine ⟨by omega, j, hj, rfl, ?_, ?_⟩
  · rw [show NN ps - j - 1 = a by omega, ww_getD_step ht (by omega), hz]
    simp only [Bool.false_xor, decide_eq_true_eq]
    exact fun i hi => hbe i (by omega)
  · have hd : (ww ps t).drop (a + 1) = (ww ps (t - 1)).drop (a + 1) :=
      ww_drop_step ht ⟨a, by omega, hz⟩
    rw [ha, hd, show a + 1 - 1 = a by omega]
    rw [drop_eq_cons _ (by rw [length_ww]; omega), hz] at hV
    exact hV

theorem ok16 {t : ℤ} {x : ℕ} (h : MAcc ps ψ (t - 1) [x] ∧ MNBE ps (t - 1) [x]) :
    MAcc ps ψ t [x] := by
  obtain ⟨⟨ht, k, hk, hx, hb, hV⟩, -, k', -, hx', hnbe⟩ := h
  rw [hx] at hx'; simp only [List.cons.injEq, and_true] at hx'
  have e : k' = k := by omega
  rw [e] at hnbe
  obtain ⟨a, ha⟩ : ∃ a, NN ps - k = a + 1 := ⟨NN ps - k - 1, by omega⟩
  rw [ha, show a + 1 - 1 = a by omega] at hb hV
  have hlow : ∃ j < a, (ww ps (t - 1)).getD j false = false := by
    by_contra hc
    push Not at hc
    apply hnbe
    intro i hi
    by_cases hi' : i < a
    · have := hc i hi'; revert this; cases (ww ps (t - 1)).getD i false <;> simp
    · rw [show i = a by omega]; exact hb
  have hd := ww_drop_step ht hlow
  refine ⟨by omega, k, hk, hx, ?_, ?_⟩
  · rw [ha, show a + 1 - 1 = a by omega, getD_of_drop_eq hd]; exact hb
  · rw [ha, show a + 1 - 1 = a by omega, drop_succ_of_drop_eq hd]; exact hV

theorem ok17 {t : ℤ} {x : ℕ} (h : (0 < t ∧ ∃ j < NN ps, j % 2 = 0 ∧ x = 3 * j) ∧
    MBE ps t [x] ∧ MAcc ps ψ t [x]) : MFin ps ψ t [x] := by
  obtain ⟨⟨ht, j, hj, hev, rfl⟩, ⟨-, k, -, hk, hbe⟩, -, k', -, hk', hb, hV⟩ := h
  simp only [List.cons.injEq, and_true] at hk hk'
  have e1 : k = j := by omega
  have e2 : k' = j := by omega
  rw [e1] at hbe
  rw [e2] at hb hV
  obtain ⟨a, ha⟩ : ∃ a, NN ps - j = a + 1 := ⟨NN ps - j - 1, by omega⟩
  rw [ha, show a + 1 - 1 = a by omega] at hV
  refine ⟨ht, j, by omega, rfl, hbe, ?_⟩
  rw [ha, Vf_succ (by omega), if_pos ⟨by omega, by rwa [show NN ps - a - 1 = j by omega]⟩]
  simp only [Bool.or_eq_true]
  exact Or.inl hV

theorem ok18 {t : ℤ} {x y : ℕ}
    (h : (0 < t ∧ ∃ j < NN ps, x = 3 * j ∧ y = 3 * (j + 1)) ∧ MBE ps t [x] ∧ MFin ps ψ t [y])
    (hacc : ∀ j, x = 3 * j → j % 2 ≠ 0 → MAcc ps ψ t [x]) :
    MFin ps ψ t [x] := by
  obtain ⟨⟨ht, j, hj, rfl, rfl⟩, ⟨-, k, -, hk, hbe⟩, -, k', -, hk', hbe', hV⟩ := h
  simp only [List.cons.injEq, and_true] at hk hk'
  have e1 : k = j := by omega
  have e2 : k' = j + 1 := by omega
  rw [e1] at hbe
  rw [e2] at hV
  obtain ⟨a, ha⟩ : ∃ a, NN ps - j = a + 1 := ⟨NN ps - j - 1, by omega⟩
  have ha' : NN ps - (j + 1) = a := by omega
  rw [ha'] at hV
  have hd : (ww ps t).drop a = true :: (ww ps t).drop (a + 1) := by
    rw [drop_eq_cons _ (by rw [length_ww]; omega), hbe _ (by omega)]
  rw [hd] at hV
  refine ⟨ht, j, by omega, rfl, hbe, ?_⟩
  rw [ha, Vf_succ (by omega)]
  have hpos : NN ps - a - 1 = j := by omega
  rw [hpos]
  split_ifs with hc
  · simp only [Bool.or_eq_true]; exact Or.inr hV
  · have hk2 : j % 2 ≠ 0 := fun h' => hc ⟨by omega, h'⟩
    obtain ⟨-, k'', -, hk'', hb, hVa⟩ := hacc j rfl hk2
    simp only [List.cons.injEq, and_true] at hk''
    have : k'' = j := by omega
    rw [this, ha, show a + 1 - 1 = a by omega] at hVa
    simp only [Bool.and_eq_true]
    exact ⟨hVa, hV⟩

macro "rule_simp" : tactic => `(tactic| simp only [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11,
  r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, lit, List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.map_cons, List.map_nil, evalOps_nil, evalOps_Y, evalOps_P,
  evalOps_F, holds_idb idb_one, holds_idb idb_zero, holds_idb idb_be, holds_idb idb_nbe,
  holds_idb idb_sat, holds_idb idb_satUpTo, holds_idb idb_fin, holds_idb idb_acc,
  holds_idb idb_done, holds_idb idb_g, holds_edb edb_bit, holds_edb edb_succ, holds_edb edb_last,
  holds_edb edb_root, holds_edb edb_qex, holds_edb edb_qall, holds_edb edb_cstart,
  holds_edb edb_cnext, holds_edb edb_clast, holds_edb edb_pos, holds_edb edb_neg,
  holds_edb edb_var, fact_inst, mstar_one, mstar_zero, mstar_be, mstar_nbe, mstar_sat,
  mstar_satUpTo, mstar_fin, mstar_acc, mstar_done, mstar_g, mem_facts_bit, mem_facts_succ,
  mem_facts_last, mem_facts_root, mem_facts_qex, mem_facts_qall, mem_facts_cstart,
  mem_facts_cnext, mem_facts_clast, mem_facts_pos, mem_facts_neg, mem_facts_var,
  exists_eq_right, and_true, true_and, List.cons.injEq, ex_past] at *)

theorem rules_ok (r : Rule) (hr : r ∈ prog.rules) (t : ℤ) (ν : ℕ → ℕ)
    (hbody : ∀ lit ∈ r.body,
      evalOps (fun t' => Holds prog (inst ps ψ) (Mstar ps ψ) t' lit.atom.rel (lit.atom.args.map ν))
        lit.ops t) :
    Holds prog (inst ps ψ) (Mstar ps ψ) t r.head.rel (r.head.args.map ν) := by
  simp only [prog, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rule_simp
  · exact ok1 hbody
  · exact ok2 hbody
  · exact ok3 hbody
  · exact ok4 hbody
  · exact ok5 hbody
  · exact ok6 hbody
  · exact ok7 hbody
  · exact ok8 hbody
  · exact ok9 hbody
  · obtain ⟨h1, h2, ht, k', hk1, hk2, hk3, hk4⟩ := hbody
    exact ok10 true ⟨h1, h2⟩ ⟨k', hk1, hk2, by simpa using hk3, hk4⟩
  · obtain ⟨h1, h2, ht, k', hk1, hk2, hk3, hk4⟩ := hbody
    exact ok10 false ⟨h1, h2⟩ ⟨k', hk1, hk2, by simpa using hk3, hk4⟩
  · exact ok12 hbody
  · exact ok13 hbody
  · exact ok14 hbody
  · exact ok15 hbody
  · exact ok16 hbody
  · exact ok17 hbody
  · obtain ⟨⟨ht, j0, hj0, hev, hx⟩, h2, h3, h4⟩ := hbody
    exact ok18 ⟨h2, h3, h4⟩ fun j hj hodd => absurd hev (by omega)
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hbody
    exact ok18 ⟨h2, h3, h5⟩ fun _ _ _ => h4
  · obtain ⟨h1, ht, h2⟩ := hbody
    exact ⟨rfl, by rwa [h2] at h1⟩
  · obtain ⟨t', h1, -, h2⟩ := hbody
    exact ⟨rfl, t', h1, h2⟩

/-! ### Typing -/

theorem indom_level {k : ℕ} (hk : k ≤ NN ps) : (inst ps ψ).InDomain (3 * k) := by
  rcases Nat.lt_or_ge k (NN ps) with h | h
  · refine ⟨facts ps ψ, by simp [inst], ⟨rSucc, [3 * k, 3 * (k + 1)]⟩, ?_, by simp⟩
    rw [mem_facts_succ]; exact ⟨k, h, rfl⟩
  · refine ⟨facts ps ψ, by simp [inst], ⟨rLast, [3 * NN ps]⟩, by rw [mem_facts_last], ?_⟩
    simp; omega

theorem indom_clause {i : ℕ} (hi : i ≤ ψ.length) : (inst ps ψ).InDomain (3 * i + 1) := by
  rcases i with _ | i
  · exact ⟨facts ps ψ, by simp [inst], ⟨rCStart, [1]⟩, by rw [mem_facts_cstart], by simp⟩
  · refine ⟨facts ps ψ, by simp [inst], ⟨rCNext, [3 * i + 1, 3 * (i + 1) + 1]⟩, ?_, by simp⟩
    rw [mem_facts_cnext]; exact ⟨i, by omega, rfl⟩

theorem ar (R n : ℕ) (h : (prog.atoms.any fun a => a.rel == R && a.args.length == n) = true) :
    prog.HasArity R n := by
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  exact h

theorem mstar_typed (t : ℤ) (R : ℕ) (args : List ℕ) (h : Mstar ps ψ t R args) :
    R ∈ prog.idb ∧ prog.HasArity R args.length ∧ ∀ d ∈ args, (inst ps ψ).InDomain d := by
  unfold Mstar at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  · subst h1; obtain ⟨-, k, -, hk, rfl, -⟩ := h
    exact ⟨idb_one, ar rOne 1 (by decide), by simp [indom_level hk]⟩
  · subst h2; obtain ⟨-, k, -, hk, rfl, -⟩ := h
    exact ⟨idb_zero, ar rZero 1 (by decide), by simp [indom_level hk]⟩
  · subst h3; obtain ⟨-, k, hk, rfl, -⟩ := h
    exact ⟨idb_be, ar rBE 1 (by decide), by simp [indom_level hk]⟩
  · subst h4; obtain ⟨-, k, hk, rfl, -⟩ := h
    exact ⟨idb_nbe, ar rNBE 1 (by decide), by simp [indom_level hk]⟩
  · subst h5; obtain ⟨-, i, hi, rfl, -⟩ := h
    exact ⟨idb_sat, ar rSat 1 (by decide), by simp [indom_clause (show i + 1 ≤ ψ.length by omega)]⟩
  · subst h6; obtain ⟨-, i, hi, rfl, -⟩ := h
    exact ⟨idb_satUpTo, ar rSatUpTo 1 (by decide), by simp [indom_clause hi]⟩
  · subst h7; obtain ⟨-, k, hk, rfl, -⟩ := h
    exact ⟨idb_fin, ar rFin 1 (by decide), by simp [indom_level hk]⟩
  · subst h8; obtain ⟨-, k, hk, rfl, -⟩ := h
    exact ⟨idb_acc, ar rAcc 1 (by decide), by simp [indom_level hk.le]⟩
  · subst h9; obtain ⟨rfl, -⟩ := h
    exact ⟨idb_done, ar rDone 0 (by decide), by simp⟩
  · subst h10; obtain ⟨rfl, -⟩ := h
    exact ⟨idb_g, ar rG 0 (by decide), by simp⟩

theorem isModel_Mstar : IsModel prog (inst ps ψ) (Mstar ps ψ) :=
  ⟨mstar_typed, fun r hr t ν _ hbody => rules_ok r hr t ν hbody⟩

end Proof.Hard
