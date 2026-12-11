import Proof.Facts

/-!
# Soundness of the rule

Every match of the left-hand side into the facts of the run (`cSet`) derives a fact of the run,
unless the machine has halted with output `[true]` (`sound`).
-/

namespace Proof

open Problem Turing

variable {k : ℕ} {State : Type} [Fintype State]

/-- The conditions on the number of bits: the input columns and the work heads stay far from
the middle column `half m`. -/
structure Fit (tm : MultiTapeTM k Bool State) (x : List Bool) (m : ℕ) : Prop where
  one_le : 1 ≤ m
  bnd_lt : bnd x < half m
  pos_le : ∀ τ j, |(run tm x τ).workTapePos j| + 2 ≤ half m

theorem two_pow_eq {m : ℕ} (hm : 1 ≤ m) : 2 ^ m = 2 * half m := by
  unfold half
  rw [← pow_succ']
  congr 1
  omega

theorem half_le {m : ℕ} (hm : 1 ≤ m) : half m ≤ 2 ^ m := by
  rw [two_pow_eq hm]; omega

theorem run_succ (tm : MultiTapeTM k Bool State) (x : List Bool) (τ : ℕ) :
    run tm x (τ + 1) = tm.step (run tm x τ) := by
  simp only [run, MultiTapeTM.runFrom, Function.iterate_succ_apply']

theorem run_zero (tm : MultiTapeTM k Bool State) (x : List Bool) :
    run tm x 0 = tm.initCfg x := rfl

section Facts

variable {tm : MultiTapeTM k Bool State} {x : List Bool} {m : ℕ}

theorem trueFact_pred (τ z : ℕ) : (trueFact tm x m τ z).pred = pCOL := rfl

theorem mem_initCols {g : GAtom} : g ∈ initCols tm x m ↔ ∃ z ≤ bnd x, g = trueFact tm x m 0 z := by
  simp only [initCols, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, by omega, rfl⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, by omega, rfl⟩

theorem mem_DB_col (hF : Fit tm x m) {g : GAtom} (hg : g ∈ DB tm x m) (hp : g.pred = pCOL) :
    ∃ z ≤ bnd x, g = trueFact tm x m 0 z := by
  simp only [DB, List.mem_append] at hg
  rcases hg with hg | hg
  · exact absurd hp (pred_of_mem_constTab hg)
  · exact mem_initCols.mp hg

theorem mem_DB_noncol {g : GAtom} (hg : g ∈ DB tm x m) (hp : g.pred ≠ pCOL) :
    g ∈ constTab tm := by
  simp only [DB, List.mem_append] at hg
  rcases hg with hg | hg
  · exact hg
  · obtain ⟨z, -, rfl⟩ := mem_initCols.mp hg
    exact absurd rfl hp

theorem mem_trueSet {g : GAtom} :
    g ∈ trueSet tm x m ↔ ∃ τ < 2 ^ m, ∃ z < 2 ^ m, g = trueFact tm x m τ z := by
  simp only [trueSet, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨τ, z, ⟨hτ, hz⟩, rfl⟩; exact ⟨τ, hτ, z, hz, rfl⟩
  · rintro ⟨τ, hτ, z, hz, rfl⟩; exact ⟨τ, z, ⟨hτ, hz⟩, rfl⟩

theorem mem_cSet_col (hF : Fit tm x m) {g : GAtom} (hg : g ∈ cSet tm x m) (hp : g.pred = pCOL) :
    ∃ τ < 2 ^ m, ∃ z < 2 ^ m, g = trueFact tm x m τ z := by
  simp only [cSet, Finset.mem_union, List.mem_toFinset] at hg
  rcases hg with hg | hg
  · obtain ⟨z, hz, rfl⟩ := mem_DB_col hF hg hp
    have := hF.bnd_lt
    have := half_le hF.one_le
    exact ⟨0, by positivity, z, by omega, rfl⟩
  · exact mem_trueSet.mp hg

theorem mem_cSet_noncol {g : GAtom} (hg : g ∈ cSet tm x m) (hp : g.pred ≠ pCOL) :
    g ∈ constTab tm := by
  simp only [cSet, Finset.mem_union, List.mem_toFinset] at hg
  rcases hg with hg | hg
  · exact mem_DB_noncol hg hp
  · obtain ⟨τ, -, z, -, rfl⟩ := mem_trueSet.mp hg
    exact absurd rfl hp

theorem mem_cSet_base {p : ℕ} {l : List ℕ} (hg : (⟨p, l⟩ : GAtom) ∈ cSet tm x m)
    (h0 : p ≠ pCOL) (h1 : p ≠ pFIN) (h2 : p ≠ pUPD) : (⟨p, l⟩ : GAtom) ∈ baseTab :=
  mem_constTab_base (mem_cSet_noncol hg h0) h1 h2

theorem DB_subset_cSet : (DB tm x m).toFinset ⊆ cSet tm x m := Finset.subset_union_left

theorem trueSet_subset_cSet : trueSet tm x m ⊆ cSet tm x m := Finset.subset_union_right

end Facts

/-! ### Columns of the initial configuration -/

section Init

variable {tm : MultiTapeTM k Bool State} {x : List Bool} {m : ℕ}

theorem colOf_init_big (hF : Fit tm x m) {z : ℕ} (hz : bnd x < z) (hz' : z < 2 ^ m) :
    colOf (half m) (run tm x 0) z = blankCol tm.q₀ := by
  have h2 := two_pow_eq hF.one_le
  unfold bnd at hz
  ext
  · simp [colOf, inputAt, List.getElem?_eq_none (show x.length ≤ z - 1 by omega),
      blankCol, show z ≠ 0 by omega]
  · simp [colOf, blankCol]; omega
  · simp [colOf, blankCol]; omega
  · simp [colOf, blankCol, run_zero, MultiTapeNTM.initCfg, Cfg.init]; omega
  · simp [colOf, blankCol, run_zero, MultiTapeNTM.initCfg, Cfg.init]
  · rename_i j
    simp only [colOf, blankCol, run_zero, MultiTapeNTM.initCfg, Cfg.init]
    unfold posOf
    split_ifs <;> simp <;> omega
  · simp [colOf, blankCol, run_zero, MultiTapeNTM.initCfg, Cfg.init]
  · simp [colOf, blankCol, run_zero, MultiTapeNTM.initCfg, Cfg.init, OutV.ofList]

end Init

/-! ### Decoding a match -/

section Decode

variable {tm : MultiTapeTM k Bool State} {x : List Bool} {m : ℕ}

theorem col_of_mem (hF : Fit tm x m) {σ : Subst} {ts zs v : ℕ}
    (h : (colA k m ts zs v).subst σ ∈ cSet tm x m) :
    ∃ τ < 2 ^ m, ∃ z < 2 ^ m, (∀ i < m, σ (vv k ts i) = bit τ i) ∧
      (∀ i < m, σ (vv k zs i) = bit z i) ∧ σ v = code (colOf (half m) (run tm x τ) z) := by
  obtain ⟨τ, hτ, z, hz, he⟩ := mem_cSet_col hF h rfl
  exact ⟨τ, hτ, z, hz, (colA_subst_eq_colFact_iff σ).mp he⟩

theorem mem_lhs_perBit {B m i : ℕ} (hi : i < m) {a : Atom} (ha : a ∈ perBit k B i) :
    a ∈ lhsAtoms k m B := by
  unfold lhsAtoms
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ha⟩)

theorem bits_succ_eq {m A B : ℕ} (hA : A < 2 ^ m) (hB : B < 2 ^ m)
    (h : ∀ i < m, bit (A + 1) i = bit B i) : B = if A + 1 = 2 ^ m then 0 else A + 1 := by
  have hmod : (A + 1) % 2 ^ m = B :=
    eq_of_bit_eq (Nat.mod_lt _ (by positivity)) hB fun i hi => by rw [bit_mod hi, h i hi]
  split_ifs with h1
  · rw [← hmod, h1, Nat.mod_self]
  · rw [← hmod, Nat.mod_eq_of_lt (by omega)]

theorem cT_subst_succ (σ : Subst) (s c0 i : ℕ) :
    Term.subst σ (cT k s c0 (i + 1)) = σ (vv k s (i + 1)) := by
  rw [cT_subst]; simp

/-- **Soundness of one application of the rule.** -/
theorem sound (hF : Fit tm x m) (σ : Subst)
    (hσ : ∀ l ∈ lhsAtoms k m (bnd x), l.subst σ ∈ cSet tm x m) :
    ∃ τ < 2 ^ m, ∃ z < 2 ^ m, (colA k m 0 1 4).subst σ = trueFact tm x m τ z ∧
      ((τ + 1 < 2 ^ m ∧ (headAtom k m).subst σ = trueFact tm x m (τ + 1) z) ∨
       (∃ zf < 2 ^ m, bnd x < zf ∧ (headAtom k m).subst σ = trueFact tm x m 0 zf) ∨
       ((run tm x τ).state = none ∧ (run tm x τ).output = [true])) := by
  have h2m := two_pow_eq hF.one_le
  have hBm : bnd x < 2 ^ m := by have := hF.bnd_lt; omega
  have hmem : ∀ a ∈ lhsAtoms k m (bnd x), a.subst σ ∈ cSet tm x m := hσ
  -- the column facts
  obtain ⟨τL, hτL, ZL, hZL, hLt, hLz, hLv⟩ :=
    col_of_mem hF (hmem (colA k m 0 2 3) (by simp [lhsAtoms]))
  obtain ⟨τ, hτ, Z, hZ, hCt, hCz, hCv⟩ :=
    col_of_mem hF (hmem (colA k m 0 1 4) (by simp [lhsAtoms]))
  obtain ⟨τR, hτR, ZR, hZR, hRt, hRz, hRv⟩ :=
    col_of_mem hF (hmem (colA k m 0 3 5) (by simp [lhsAtoms]))
  obtain ⟨τI, hτI, ZI, hZI, hIt, hIz, hIv⟩ :=
    col_of_mem hF (hmem (colA k m 0 4 6) (by simp [lhsAtoms]))
  have hJ : ∀ j : Fin k, ∃ τj < 2 ^ m, ∃ zj < 2 ^ m, (∀ i < m, σ (vv k 0 i) = bit τj i) ∧
      (∀ i < m, σ (vv k (13 + j.val) i) = bit zj i) ∧
      σ (7 + j.val) = code (colOf (half m) (run tm x τj) zj) := fun j =>
    col_of_mem hF (hmem (colA k m 0 (13 + j.val) (7 + j.val)) (by simp [lhsAtoms]))
  choose τJ hτJ ZJ hZJ hJt hJz hJv using hJ
  have hτL' : τL = τ := eq_of_bit_eq hτL hτ fun i hi => by rw [← hLt i hi, hCt i hi]
  have hτR' : τR = τ := eq_of_bit_eq hτR hτ fun i hi => by rw [← hRt i hi, hCt i hi]
  have hτI' : τI = τ := eq_of_bit_eq hτI hτ fun i hi => by rw [← hIt i hi, hCt i hi]
  have hτJ' : ∀ j, τJ j = τ := fun j =>
    eq_of_bit_eq (hτJ j) hτ fun i hi => by rw [← hJt j i hi, hCt i hi]
  rw [hτL'] at hLv
  rw [hτR'] at hRv
  rw [hτI'] at hIv
  -- the rows of each bit
  have hrow : ∀ i < m, ∀ a ∈ perBit k (bnd x) i, a.subst σ ∈ cSet tm x m :=
    fun i hi a ha => hmem a (mem_lhs_perBit hi ha)
  -- the time chain
  have htime := inc_chain (m := m) (A := τ) (fa := fun i => σ (vv k 0 i))
    (fc := fun i => Term.subst σ (cT k 9 1 i)) (fo := fun i => σ (vv k 6 i))
    (by simp [cT_subst]) (fun i hi => hCt i hi) (fun i hi => by
      have := mem_cSet_base (hrow i hi ⟨pINC, [vT k 0 i, cT k 9 1 i, vT k 6 i, cT k 9 1 (i + 1)]⟩ (by simp [perBit])) (by simp) (by simp) (by simp)
      obtain ⟨a, ha, c, hc, he⟩ := mem_baseTab_inc this
      exact ⟨a, ha, c, hc, by simpa [Atom.subst] using he⟩)
  -- the left chain
  have hleft := inc_chain (m := m) (A := ZL) (fa := fun i => σ (vv k 2 i))
    (fc := fun i => Term.subst σ (cT k 10 1 i)) (fo := fun i => σ (vv k 1 i))
    (by simp [cT_subst]) (fun i hi => hLz i hi) (fun i hi => by
      have := mem_cSet_base (hrow i hi ⟨pINC, [vT k 2 i, cT k 10 1 i, vT k 1 i, cT k 10 1 (i + 1)]⟩ (by simp [perBit])) (by simp) (by simp) (by simp)
      obtain ⟨a, ha, c, hc, he⟩ := mem_baseTab_inc this
      exact ⟨a, ha, c, hc, by simpa [Atom.subst] using he⟩)
  -- the right chain
  have hright := inc_chain (m := m) (A := Z) (fa := fun i => σ (vv k 1 i))
    (fc := fun i => Term.subst σ (cT k 11 1 i)) (fo := fun i => σ (vv k 3 i))
    (by simp [cT_subst]) (fun i hi => hCz i hi) (fun i hi => by
      have := mem_cSet_base (hrow i hi ⟨pINC, [vT k 1 i, cT k 11 1 i, vT k 3 i, cT k 11 1 (i + 1)]⟩ (by simp [perBit])) (by simp) (by simp) (by simp)
      obtain ⟨a, ha, c, hc, he⟩ := mem_baseTab_inc this
      exact ⟨a, ha, c, hc, by simpa [Atom.subst] using he⟩)
  have hZeq : Z = if ZL + 1 = 2 ^ m then 0 else ZL + 1 :=
    bits_succ_eq hZL hZ fun i hi => by rw [← hleft.2 i hi, hCz i hi]
  have hZReq : ZR = if Z + 1 = 2 ^ m then 0 else Z + 1 :=
    bits_succ_eq hZ hZR fun i hi => by rw [← hright.2 i hi, hRz i hi]
  have hdec : decC (2 * half m) Z = ZL := by
    rw [← h2m]; unfold decC; split_ifs at hZeq ⊢ <;> omega
  have hinc : incC (2 * half m) Z = ZR := by
    rw [← h2m]; unfold incC; split_ifs at hZReq ⊢ <;> omega
  -- the free column
  have hbit : ∀ i < m, σ (vv k 5 i) ≤ 1 := fun i hi => by
    have := mem_cSet_base (hrow i hi ⟨pBIT, [vT k 5 i]⟩ (by simp [perBit])) (by simp) (by simp) (by simp)
    obtain ⟨b, hb, he⟩ := mem_baseTab_bit this
    simp [Atom.subst] at he
    omega
  set f : ℕ → ℕ := fun i => if i < m then σ (vv k 5 i) else 0 with hf
  have hf1 : ∀ i, f i ≤ 1 := fun i => by
    simp only [hf]; split_ifs with h
    · exact hbit i h
    · omega
  set Zf := ofBits f m with hZf
  have hZf_lt : Zf < 2 ^ m := ofBits_lt hf1 m
  have hZf_bit : ∀ i < m, σ (vv k 5 i) = bit Zf i := fun i hi => by
    rw [hZf, bit_ofBits hf1 m i hi]; simp [hf, hi]
  have hgt := gt_chain (m := m) (Z := Zf) (K := bnd x) (fz := fun i => σ (vv k 5 i))
    (fg := fun i => Term.subst σ (cT k 12 0 i)) (by simp [cT_subst]) hZf_bit (fun i hi => by
      have := mem_cSet_base (hrow i hi ⟨pGT, [vT k 5 i, .const (bit (bnd x) i), cT k 12 0 i, cT k 12 0 (i + 1)]⟩ (by simp [perBit])) (by simp) (by simp) (by simp)
      obtain ⟨z, -, kk, -, g, -, he⟩ := mem_baseTab_gt this
      simp only [Atom.subst, List.map_cons, List.map_nil, vT_subst, Term.subst_const,
        List.cons.injEq, and_true] at he
      obtain ⟨h1, h2, h3, h4⟩ := he
      rw [h4, h1, h2, h3])
  have hgtm : Term.subst σ (cT k 12 0 m) = if bnd x < Zf then 1 else 0 := by
    rw [hgt m le_rfl, gtb_top hZf_lt hBm]
  -- the mode rows
  have hTB : ∀ i < m, σ (vv k 7 i) = if σ 0 = 0 then σ (vv k 6 i) else 0 := fun i hi => by
    have := mem_cSet_base (hrow i hi ⟨pTB, [.var 0, vT k 6 i, vT k 7 i]⟩ (by simp [perBit])) (by simp) (by simp) (by simp)
    obtain ⟨M, -, a, -, he⟩ := mem_baseTab_tb this
    simp only [Atom.subst, List.map_cons, List.map_nil, vT_subst, Term.subst_var,
      List.cons.injEq, and_true] at he
    obtain ⟨h1, h2, h3⟩ := he
    rw [h3, h1, h2]
  have hZB : ∀ i < m, σ (vv k 8 i) =
      if σ 0 = 0 then σ (vv k 1 i) else if σ 0 = 1 then σ (vv k 5 i) else 0 := fun i hi => by
    have := mem_cSet_base (hrow i hi ⟨pZB, [.var 0, vT k 1 i, vT k 5 i, vT k 8 i]⟩ (by simp [perBit])) (by simp) (by simp) (by simp)
    obtain ⟨M, -, s, -, f', -, he⟩ := mem_baseTab_zb this
    simp only [Atom.subst, List.map_cons, List.map_nil, vT_subst, Term.subst_var,
      List.cons.injEq, and_true] at he
    obtain ⟨h1, h2, h3, h4⟩ := he
    rw [h4, h1, h2, h3]
  have hCO := mem_baseTab_co (mem_cSet_base (hmem ⟨pCO, [.var 0, cT k 9 1 m]⟩
    (by simp [lhsAtoms])) (by simp) (by simp) (by simp))
  simp only [List.map_cons, List.map_nil, Term.subst_var] at hCO
  have hFIN := hmem ⟨pFIN, [.var 0, .var 1, .var 4, cT k 12 0 m, .var 2]⟩ (by simp [lhsAtoms])
  have hFIN' := mem_finTab_iff (mem_constTab_fin (mem_cSet_noncol hFIN (by simp)) rfl)
  obtain ⟨u, c, g, e, o, he, hcase⟩ := hFIN'
  simp only [Atom.subst, List.map_cons, List.map_nil, Term.subst_var, List.cons.injEq,
    and_true] at he
  obtain ⟨hg, hu, hc, he', ho⟩ := he
  have hCfact : (colA k m 0 1 4).subst σ = trueFact tm x m τ Z :=
    (colA_subst_eq_colFact_iff σ).mpr ⟨hCt, hCz, hCv⟩
  refine ⟨τ, hτ, Z, hZ, hCfact, ?_⟩
  rcases hcase with ⟨rfl, -, ho'⟩ | ⟨rfl, rfl, ho'⟩ | ⟨rfl, hacc, -⟩
  · -- mode 0: a step
    left
    have hco : Term.subst σ (cT k 9 1 m) = 0 := by
      simp only [List.cons.injEq, and_true] at hCO
      rcases hCO with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    rw [htime.1 m le_rfl, carry_top hτ] at hco
    have hτ1 : τ + 1 < 2 ^ m := by split_ifs at hco <;> omega
    refine ⟨hτ1, ?_⟩
    -- the update row
    have hU := hmem (updA k) (by simp [lhsAtoms])
    obtain ⟨vin, vs, vL, vC, vR, hvin, hvs, hUe⟩ :=
      mem_updTab.mp (mem_constTab_upd (mem_cSet_noncol hU (by simp [updA, Atom.subst])) rfl)
    simp only [updA, updFact, Atom.subst, List.map_cons, List.map_append, List.map_map,
      List.map_nil, Term.subst_var, GAtom.mk.injEq, true_and, List.cons.injEq] at hUe
    obtain ⟨h6, hUe⟩ := hUe
    have hlen : ((List.finRange k).map ((Term.subst σ) ∘ fun j => Term.var (7 + j.val))).length =
        ((List.finRange k).map fun j => code (vs j)).length := by simp
    obtain ⟨hUj, hUe⟩ := List.append_inj hUe hlen
    simp only [List.cons.injEq, and_true] at hUe
    obtain ⟨h3, h4, h5, h1⟩ := hUe
    have hvs' : ∀ j, vs j = colOf (half m) (run tm x τ) (ZJ j) := fun j => by
      have := List.map_inj_left.mp hUj j (List.mem_finRange j)
      simp only [Function.comp_apply, Term.subst_var] at this
      apply code_injective
      rw [← this, hJv j, hτJ' j]
    have hvL : vL = colOf (half m) (run tm x τ) ZL := code_injective (by rw [← h3, hLv])
    have hvC : vC = colOf (half m) (run tm x τ) Z := code_injective (by rw [← h4, hCv])
    have hvR : vR = colOf (half m) (run tm x τ) ZR := code_injective (by rw [← h5, hRv])
    have hvI : vin = colOf (half m) (run tm x τ) ZI := code_injective (by rw [← h6, hIv])
    have hstep := colOf_step tm (half m) (run tm x τ) (by have := hF.bnd_lt; unfold bnd at this; omega)
      (hF.pos_le τ) (by omega : Z < 2 * half m) ZI ZJ (hvI ▸ hvin)
      (fun j => (hvs' j) ▸ hvs j)
    rw [hdec, hinc, ← run_succ, ← hvI, ← hvL, ← hvC, ← hvR] at hstep
    have hvs'' : vs = fun j => colOf (half m) (run tm x τ) (ZJ j) := funext hvs'
    rw [← hvs''] at hstep
    rw [headAtom, trueFact, colA_subst_eq_colFact_iff]
    refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
    · rw [hTB i hi, hg, if_pos rfl, htime.2 i hi]
    · rw [hZB i hi, hg, if_pos rfl, hCz i hi]
    · rw [ho, ho', ← hu, h1, hstep]
  · -- mode 1: an initial blank column
    right; left
    have hlt : bnd x < Zf := by
      rw [hgtm] at he'
      split_ifs at he' with h
      exact h
    refine ⟨Zf, hZf_lt, hlt, ?_⟩
    rw [headAtom, trueFact, colOf_init_big hF hlt hZf_lt, colA_subst_eq_colFact_iff]
    refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
    · rw [hTB i hi, hg, bit_zero_left]; simp
    · rw [hZB i hi, hg, hZf_bit i hi]; simp
    · rw [ho, ho']
  · -- mode 2: acceptance
    right; right
    have hcC : c = colOf (half m) (run tm x τ) Z := code_injective (by rw [← hc, hCv])
    rw [hcC] at hacc
    obtain ⟨hs, ho1⟩ := hacc
    exact ⟨hs, OutV.ofList_eq_one.mp ho1⟩

end Decode

end Proof
