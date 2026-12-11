import Proof.Pat

/-!
# Errors of successor counters
-/

namespace Red

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

/-- A cell followed by the beginning of the next one. -/
def sw (cw cc w' : List Ltr) : List Ltr := hs :: (cw ++ (cc ++ hs :: w'))

/-- Pattern of a cell followed by the beginning of the next one. -/
def sp (C A B : List (List ℕ)) : List (List ℕ) := [4] :: (C ++ (A ++ [4] :: B))

theorem mt_sw {cw cc w' : List Ltr} {C A B : List (List ℕ)} (h1 : cw.length = C.length)
    (h2 : cc.length = A.length) : Mt (sw cw cc w') (sp C A B) ↔ Mt cw C ∧ Mt cc A ∧ Mt w' B := by
  rw [sw, sp, mt_cons]
  constructor
  · rintro ⟨a, v, he, -, hv⟩
    simp only [List.cons.injEq] at he
    obtain ⟨-, rfl⟩ := he
    rw [mt_append_left h1, mt_append_left h2, mt_cons] at hv
    obtain ⟨hc, ha, b, v', he', -, hv'⟩ := hv
    simp only [List.cons.injEq] at he'
    obtain ⟨-, rfl⟩ := he'
    exact ⟨hc, ha, hv'⟩
  · rintro ⟨hc, ha, hb⟩
    refine ⟨hs, _, rfl, by simp [hs], ?_⟩
    rw [mt_append_left h1, mt_append_left h2]
    exact ⟨hc, ha, mt_cons.2 ⟨hs, w', rfl, by simp [hs], hb⟩⟩

/-- Counter part of the carry pattern. -/
def cntCarry (N j : ℕ) (x : Bool) : List (List ℕ) :=
  List.replicate j [1] ++ [(bitL x).val] :: List.replicate (N - 1 - j) bitS

/-- Counter part of the no-carry pattern. -/
def cntNo (N j i : ℕ) (x : Bool) : List (List ℕ) :=
  List.replicate i bitS ++ [0] :: List.replicate (j - 1 - i) bitS ++
    [(bitL x).val] :: List.replicate (N - 1 - j) bitS

/-- Next-counter part of the patterns. -/
def nextP (j : ℕ) (x : Bool) : List (List ℕ) := List.replicate j bitS ++ [[(bitL x).val]]

theorem overflowP_eq (N : ℕ) : overflowP N Γ = sp (oneP N) (anyCodeP Γ) [] := by
  simp [overflowP, sp]

theorem carryP_eq (N j : ℕ) (x : Bool) :
    carryP N Γ j x = sp (cntCarry N j x) (anyCodeP Γ) (nextP j x) := by
  simp [carryP, sp, cntCarry, nextP]

theorem nocarryP_eq (N j i : ℕ) (x : Bool) :
    nocarryP N Γ j i x = sp (cntNo N j i x) (anyCodeP Γ) (nextP j (!x)) := by
  simp [nocarryP, sp, cntNo, nextP]

theorem length_cntCarry {N j : ℕ} (hj : j < N) (x : Bool) : (cntCarry N j x).length = N := by
  simp [cntCarry]; omega

theorem length_cntNo {N j i : ℕ} (hij : i < j) (hj : j < N) (x : Bool) :
    (cntNo N j i x).length = N := by
  simp [cntNo]; omega

theorem mt_cntCarry {N j : ℕ} (hj : j < N) {x : Bool} {cw : List Ltr} (hcw : IsBits N cw) :
    Mt cw (cntCarry N j x) ↔ (∀ i (h : i < j), cw[i]'(by rw [hcw.length]; omega) = b1) ∧
      cw[j]'(by rw [hcw.length]; omega) = bitL x := by
  have hl := hcw.length
  rw [mt_iff_getD]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨fun i hi => ?_, ?_⟩
    · have := h i (by omega)
      rw [cntCarry, getD_rep_append, if_pos hi] at this
      exact Fin.ext (List.mem_singleton.1 this)
    · have := h j (by omega)
      rw [cntCarry, getD_rep_append, if_neg (by omega), Nat.sub_self, getD_cons',
        if_pos rfl] at this
      exact Fin.ext (List.mem_singleton.1 this)
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [length_cntCarry hj]; exact hl, fun i hi => ?_⟩
    rw [cntCarry, getD_rep_append]
    split_ifs with hij
    · rw [h1 i hij]; simp [b1]
    · rw [getD_cons']
      split_ifs with hij'
      · have : i = j := by omega
        subst this; rw [h2]; simp
      · rw [getD_rep, if_pos (by omega)]
        exact mem_bitS_of_bits hcw hi

theorem mt_cntNo {N j i : ℕ} (hij : i < j) (hj : j < N) {x : Bool} {cw : List Ltr}
    (hcw : IsBits N cw) :
    Mt cw (cntNo N j i x) ↔ cw[i]'(by rw [hcw.length]; omega) = b0 ∧
      cw[j]'(by rw [hcw.length]; omega) = bitL x := by
  have hl := hcw.length
  rw [mt_iff_getD]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨?_, ?_⟩
    · have := h i (by omega)
      rw [cntNo, List.append_assoc, getD_rep_append, if_neg (by omega), Nat.sub_self,
        List.cons_append, getD_cons', if_pos rfl] at this
      exact Fin.ext (List.mem_singleton.1 this)
    · have := h j (by omega)
      rw [cntNo, List.append_assoc, getD_rep_append, if_neg (by omega), List.cons_append,
        getD_cons', if_neg (by omega), getD_rep_append, if_neg (by omega),
        show j - i - 1 - (j - 1 - i) = 0 by omega, getD_cons', if_pos rfl] at this
      exact Fin.ext (List.mem_singleton.1 this)
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [length_cntNo hij hj]; exact hl, fun k hk => ?_⟩
    rw [cntNo, List.append_assoc, getD_rep_append]
    split_ifs with hk1
    · exact mem_bitS_of_bits hcw hk
    · rw [List.cons_append, getD_cons']
      split_ifs with hk2
      · have : k = i := by omega
        subst this; rw [h1]; simp [b0]
      · rw [getD_rep_append]
        split_ifs with hk3
        · exact mem_bitS_of_bits hcw hk
        · rw [getD_cons']
          split_ifs with hk4
          · have : k = j := by omega
            subst this; rw [h2]; simp
          · rw [getD_rep, if_pos (by omega)]
            exact mem_bitS_of_bits hcw hk

theorem mt_nextP {j : ℕ} {x : Bool} {w : List Ltr} :
    Mt w (nextP j x) ↔ w.length = j + 1 ∧ (∀ i (h : i < w.length), i < j → (w[i]).val ∈ bitS) ∧
      ∃ h : j < w.length, w[j] = bitL x := by
  rw [nextP, mt_append]
  constructor
  · rintro ⟨w1, w2, rfl, h1, h2⟩
    obtain ⟨hl1, hb⟩ := mt_replicate.1 h1
    obtain ⟨a, v, rfl, ha, hv⟩ := mt_cons.1 h2
    rw [mt_nil] at hv
    subst hv
    refine ⟨by simp [hl1], fun i _ hi => ?_, by simp [hl1], ?_⟩
    · rw [List.getElem_append_left (by omega)]
      exact hb _ (List.getElem_mem _)
    · simp only [List.getElem_append_right (by omega : w1.length ≤ j), hl1, Nat.sub_self,
        List.getElem_cons_zero]
      exact Fin.ext (List.mem_singleton.1 ha)
  · rintro ⟨hl, hb, hj, hx⟩
    refine ⟨w.take j, [w[j]], ?_, mt_replicate.2 ⟨by simp; omega, fun a ha => ?_⟩,
      mt_cons.2 ⟨w[j], [], rfl, by rw [hx]; simp, mt_nil.2 rfl⟩⟩
    · conv_lhs => rw [← List.take_append_drop j w]
      rw [List.drop_eq_getElem_cons hj]
      congr 1
      have : w.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [this]
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      simp only [List.length_take] at hi
      rw [List.getElem_take]
      exact hb i (by omega) (by omega)

theorem length_nextP (j : ℕ) (x : Bool) : (nextP j x).length = j + 1 := by simp [nextP]

/-! ### Soundness: no error means the next counter is the successor -/

theorem succ_sound {N c : ℕ} (hN : 1 ≤ N) (hc : c < 2 ^ N) {cc cw' : List Ltr}
    (hcc : Mt cc (anyCodeP Γ)) (hcw' : IsBits N cw')
    (hno : ∀ P ∈ succPats N Γ, ∀ k, ¬ Mt (sw (ctr N c) cc (cw'.take k)) P) :
    c + 1 < 2 ^ N ∧ cw' = ctr N (c + 1) := by
  have hccl := hcc.length_eq
  have hl' := hcw'.length
  have hc1 : c + 1 < 2 ^ N := by
    by_contra hcon
    have hce : c = 2 ^ N - 1 := by omega
    apply hno (overflowP N Γ) (by simp [succPats]) 0
    rw [overflowP_eq, mt_sw (by rw [length_ctr]; simp [oneP]) hccl]
    refine ⟨?_, hcc, by simp [mt_nil]⟩
    rw [hce, ctr_max, mt_oneP]
  refine ⟨hc1, ?_⟩
  apply List.ext_getElem (by rw [hl', length_ctr])
  intro j hj hj'
  rw [getElem_ctr, testBit_succ]
  have hjN : j < N := by omega
  have hcj : (ctr N c)[j]'(by rw [length_ctr]; omega) = bitL (c.testBit j) := getElem_ctr _
  by_cases hall : ∀ i < j, c.testBit i = true
  · rw [decide_eq_true hall]
    by_contra hne
    have hb := bits_getElem hcw' hj
    have hx : cw'[j] = bitL (c.testBit j) := by
      have := eq_bitL_not hb (by simpa using hne)
      simpa using this
    apply hno (carryP N Γ j (c.testBit j))
      (by simp only [succPats, List.mem_cons, List.mem_flatMap, List.mem_range]
          exact Or.inr ⟨j, hjN, c.testBit j, by cases c.testBit j <;> simp⟩) (j + 1)
    rw [carryP_eq, mt_sw (by rw [length_ctr, length_cntCarry hjN]) hccl]
    refine ⟨(mt_cntCarry hjN (isBits_ctr N c)).2 ⟨fun i hi => ?_, hcj⟩, hcc, ?_⟩
    · rw [getElem_ctr, hall i hi]; rfl
    · refine mt_nextP.2 ⟨by simp; omega, fun i hi _ => ?_, by simp; omega, ?_⟩
      · rw [List.getElem_take]; exact mem_bitS_of_bits hcw' (by simp at hi; omega)
      · rw [List.getElem_take]; exact hx
  · rw [decide_eq_false hall, Bool.xor_false]
    push Not at hall
    obtain ⟨i, hi, hci⟩ := hall
    by_contra hne
    have hb := bits_getElem hcw' hj
    have hx : cw'[j] = bitL (!c.testBit j) := eq_bitL_not hb hne
    apply hno (nocarryP N Γ j i (c.testBit j))
      (by simp only [succPats, List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map]
          exact Or.inr ⟨j, hjN, c.testBit j, by cases c.testBit j <;> simp,
            Or.inr ⟨i, hi, rfl⟩⟩) (j + 1)
    rw [nocarryP_eq, mt_sw (by rw [length_ctr, length_cntNo hi hjN]) hccl]
    refine ⟨(mt_cntNo hi hjN (isBits_ctr N c)).2 ⟨?_, hcj⟩, hcc, ?_⟩
    · rw [getElem_ctr]; simp [hci, bitL]
    · refine mt_nextP.2 ⟨by simp; omega, fun k hk _ => ?_, by simp; omega, ?_⟩
      · rw [List.getElem_take]; exact mem_bitS_of_bits hcw' (by simp at hk; omega)
      · rw [List.getElem_take]; exact hx

/-! ### Completeness: successor counters have no error -/

theorem succ_complete {N c : ℕ} (hc : c + 1 < 2 ^ N) {cc w' : List Ltr}
    (hcc : cc.length = Fintype.card Γ) (hw' : w' <+: ctr N (c + 1)) :
    ∀ P ∈ succPats N Γ, ¬ Mt (sw (ctr N c) cc w') P := by
  intro P hP hm
  simp only [succPats, List.mem_cons, List.mem_flatMap, List.mem_range] at hP
  rcases hP with rfl | ⟨j, hjN, x, hx, hP⟩
  · rw [overflowP_eq, mt_sw (by rw [length_ctr]; simp [oneP]) (by rw [hcc, length_anyCodeP]),
      mt_oneP, ← ctr_max] at hm
    have := ctr_inj (by omega) (by have := Nat.one_le_two_pow (n := N); omega) hm.1
    omega
  · simp only [List.mem_cons, List.mem_map, List.mem_range] at hP
    have hxx : x = false ∨ x = true := by cases x <;> simp
    obtain ⟨hp1, hp2⟩ := hw'
    rcases hP with rfl | ⟨i, hi, rfl⟩
    · rw [carryP_eq, mt_sw (by rw [length_ctr, length_cntCarry hjN])
        (by rw [hcc, length_anyCodeP])] at hm
      obtain ⟨h1, -, h3⟩ := hm
      obtain ⟨hall, hj⟩ := (mt_cntCarry hjN (isBits_ctr N c)).1 h1
      obtain ⟨hl, -, hj', hx'⟩ := mt_nextP.1 h3
      have e1 : c.testBit j = x := by
        rw [getElem_ctr] at hj; exact bitL_inj.1 hj
      have e2 : ∀ i < j, c.testBit i = true := by
        intro i hi
        have := hall i hi
        rw [getElem_ctr] at this
        exact bitL_inj.1 this
      have e3 : (ctr N (c + 1))[j]? = some (bitL x) := by
        rw [← hp2, List.getElem?_append_left hj', List.getElem?_eq_getElem hj', hx']
      simp only [ctr, List.getElem?_map, List.getElem?_range hjN, Option.map_some,
        Option.some.injEq] at e3
      rw [testBit_succ, e1, decide_eq_true e2] at e3
      cases x <;> simp [bitL_inj] at e3
    · rw [nocarryP_eq, mt_sw (by rw [length_ctr, length_cntNo hi hjN])
        (by rw [hcc, length_anyCodeP])] at hm
      obtain ⟨h1, -, h3⟩ := hm
      obtain ⟨hi0, hj⟩ := (mt_cntNo hi hjN (isBits_ctr N c)).1 h1
      obtain ⟨hl, -, hj', hx'⟩ := mt_nextP.1 h3
      have e1 : c.testBit j = x := by
        rw [getElem_ctr] at hj; exact bitL_inj.1 hj
      have e2 : ¬ ∀ k < j, c.testBit k = true := by
        intro hall
        have := hall i hi
        rw [getElem_ctr] at hi0
        rw [this] at hi0
        exact absurd hi0 (by decide)
      have e3 : (ctr N (c + 1))[j]? = some (bitL (!x)) := by
        rw [← hp2, List.getElem?_append_left hj', List.getElem?_eq_getElem hj', hx']
      simp only [ctr, List.getElem?_map, List.getElem?_range hjN, Option.map_some,
        Option.some.injEq] at e3
      rw [testBit_succ, e1, decide_eq_false e2] at e3
      cases x <;> simp [bitL_inj] at e3

end Red
