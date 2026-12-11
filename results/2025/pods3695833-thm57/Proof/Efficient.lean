import Proof.Sem

/-!
# `δ` is efficiently computable
-/

namespace Proof.TM

open Turing Proof Problem

/-! ### Output decoding -/

theorem splitOn_none (l r : List (Option Bool)) (h : none ∉ l) :
    (l ++ none :: r).splitOn none = l :: r.splitOn none := by
  induction l with
  | nil =>
    simp only [List.nil_append, List.splitOn]
    rw [List.splitOnP_cons]; simp
  | cons b l ih =>
    have hb : b ≠ none := fun e => h (e ▸ List.mem_cons_self)
    have hl : none ∉ l := fun e => h (List.mem_cons_of_mem _ e)
    simp only [List.cons_append, List.splitOn] at ih ⊢
    rw [List.splitOnP_cons, ih hl]
    cases b with
    | none => exact absurd rfl hb
    | some b => simp

theorem outputItems_main (b : Bool) (L : List (Option Bool)) (hL : none ∉ L) :
    outputItems (some b :: L ++ [none, some true, none]) = [b :: L.reduceOption, [true]] := by
  unfold outputItems
  rw [List.cons_append, ← List.cons_append, splitOn_none _ _ (by simp [hL]),
    show [some true, none] = [some true] ++ none :: ([] : List (Option Bool)) by rfl,
    splitOn_none _ _ (by simp)]
  simp [List.splitOn_nil, List.reduceOption]

theorem outputItems_rep (m : ℕ) :
    outputItems (List.replicate m MK ++ [none, some true, none]) = [List.replicate m true, [true]] := by
  unfold outputItems
  rw [splitOn_none _ _ (by simp [MK]),
    show [some true, none] = [some true] ++ none :: ([] : List (Option Bool)) by rfl,
    splitOn_none _ _ (by simp)]
  simp [List.splitOn_nil, MK, List.reduceOption]

theorem natOfBits_reduce (L : List (Option Bool)) (hL : none ∉ L) :
    natOfBits L.reduceOption = valO L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases a with
    | none => exact absurd List.mem_cons_self hL
    | some b =>
      have : natOfBits (L.reduceOption) = valO L := ih (fun e => hL (List.mem_cons_of_mem _ e))
      simp only [List.reduceOption, List.filterMap_cons, id] at this ⊢
      unfold natOfBits at this ⊢
      rw [List.foldr_cons, this, valO_cons]
      cases b <;> simp

theorem natOfBits_rep (m : ℕ) : natOfBits (List.replicate m true) = 2 ^ m - 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold natOfBits at ih ⊢
    rw [List.replicate_succ, List.foldr_cons, ih]
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    simp [pow_succ]; omega

/-! ### Gaps and the potential -/

theorem covCount_zero_aux (i : ℕ) (ds : List ℕ) (h : ∀ d ∈ ds, d ≠ i) :
    ∀ (b : Bool), (ds.foldl (covStep i) (false, b, 0)).1 = false ∧ (ds.foldl (covStep i) (false, b, 0)).2.2 = 0 := by
  induction ds with
  | nil => intro b; simp
  | cons d ds ih =>
    intro b
    rw [List.foldl_cons]
    have hd : d ≠ i := h d List.mem_cons_self
    have ih' := ih (fun d' hd' => h d' (List.mem_cons_of_mem _ hd'))
    by_cases hlt : i < d
    · rw [covStep_lt _ hlt]; simpa using ih' false
    · rw [covStep_ge _ hlt]; simpa [hd] using ih' (b || decide (d = 0))

theorem covCount_zero (i : ℕ) (ds : List ℕ) (h : ∀ d ∈ ds, d ≠ i) : covCount i ds = 0 := by
  unfold covCount covFin
  obtain ⟨h1, h2⟩ := covCount_zero_aux i ds h false
  rw [h2, h1]; simp

theorem pairwise_sort_lt (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have h1 := S.pairwise_sort (· ≤ ·)
  have h2 := S.sort_nodup (· ≤ ·)
  exact (List.Pairwise.and h1 (List.nodup_iff_pairwise_ne.mp h2)).imp (fun h => lt_of_le_of_ne h.1 h.2)

theorem toFinset_rev (xs : List ℕ) : xs.reverse.toFinset = xs.toFinset := by simp

theorem pw_eq (xs : List ℕ) (hxs : xs.Pairwise (· < ·)) (hne : xs ≠ []) :
    Pw xs.toFinset = ∑ i ∈ Finset.Ico 1 (maxD (gapsR xs.reverse) + 1), (gapsR xs.reverse).count i * 2 ^ i := by
  have hs : xs.reverse.Pairwise (· > ·) := List.pairwise_reverse.mpr hxs
  have hne' : xs.reverse ≠ [] := by simpa using hne
  have hS : xs.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs hne; exact ⟨x, by simp [hx]⟩
  set M := max (bnd xs.toFinset) (maxD (gapsR xs.reverse) + 1)
  rw [Pw_nodes' hS (le_max_left _ _)]
  rw [← Finset.sum_Ico_consecutive _ (show 1 ≤ maxD (gapsR xs.reverse) + 1 by omega) (le_max_right _ _ : maxD (gapsR xs.reverse) + 1 ≤ M)]
  rw [Finset.sum_eq_zero (s := Finset.Ico (maxD (gapsR xs.reverse) + 1) M), add_zero]
  · apply Finset.sum_congr rfl; intro i _
    rw [← toFinset_rev, nodes_gaps _ hs hne']
  · intro i hi
    rw [Finset.mem_Ico] at hi
    rw [← toFinset_rev, nodes_gaps _ hs hne', List.count_eq_zero.mpr]
    · simp
    · intro hm; have := le_maxD hm; omega

theorem bfold_range (S : Finset ℕ) (N : ℕ) :
    bfold S N = (List.range' 0 N).foldl (fun s j => bstep (decide (0 < nodes S j)) (cov S j) j s) binit := by
  unfold bfold; rw [List.range_eq_range']

theorem β_eq (xs : List ℕ) (hxs : xs.Pairwise (· < ·)) (hne : xs ≠ []) :
    β xs.toFinset = bfin ((List.range' 0 (maxD (gapsR xs.reverse) + 1)).foldl
      (fun s i => bstep (decide (0 < (gapsR xs.reverse).count i)) (covCount i (gapsR xs.reverse)) i s) binit) := by
  have hs : xs.reverse.Pairwise (· > ·) := List.pairwise_reverse.mpr hxs
  have hne' : xs.reverse ≠ [] := by simpa using hne
  have hS : xs.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs hne; exact ⟨x, by simp [hx]⟩
  set M := max (bnd xs.toFinset) (maxD (gapsR xs.reverse) + 1)
  unfold β
  rw [← bfold_stable hS (le_max_left _ _ : bnd xs.toFinset ≤ M), bfold_range]
  have hsplit : List.range' 0 M = List.range' 0 (maxD (gapsR xs.reverse) + 1) ++ List.range' (maxD (gapsR xs.reverse) + 1) (M - (maxD (gapsR xs.reverse) + 1)) := by
    have := List.range'_append_1 (s := 0) (m := maxD (gapsR xs.reverse) + 1) (n := M - (maxD (gapsR xs.reverse) + 1))
    have hM : maxD (gapsR xs.reverse) + 1 ≤ M := le_max_right _ _
    simpa [show maxD (gapsR xs.reverse) + 1 + (M - (maxD (gapsR xs.reverse) + 1)) = M by omega] using this.symm
  rw [hsplit, List.foldl_append]
  have hid : ∀ (l : List ℕ), (∀ i ∈ l, maxD (gapsR xs.reverse) < i) → ∀ s : BSt,
      l.foldl (fun s j => bstep (decide (0 < nodes xs.toFinset j)) (cov xs.toFinset j) j s) s = s := by
    intro l hl
    induction l with
    | nil => intro s; rfl
    | cons i l ih =>
      intro s
      rw [List.foldl_cons]
      have hi := hl i List.mem_cons_self
      have hn : nodes xs.toFinset i = 0 := by
        rw [← toFinset_rev, nodes_gaps _ hs hne', List.count_eq_zero.mpr]
        intro hm; have := le_maxD hm; omega
      have hc : cov xs.toFinset i = 0 := by
        rw [← toFinset_rev, cov_gaps _ hs hne', covCount_zero]
        intro d hd e; have := le_maxD hd; omega
      rw [hn, hc]
      simp only [lt_self_iff_false, decide_false]
      rw [bstep_id]
      exact ih (fun i' hi' => hl i' (List.mem_cons_of_mem _ hi')) s
  rw [hid _ (by intro i hi; rw [List.mem_range'_1] at hi; omega)]
  congr 1
  apply List.foldl_ext
  intro s i hi
  rw [← toFinset_rev, nodes_gaps _ hs hne', cov_gaps _ hs hne']

end Proof.TM

namespace Proof.TM

open Turing Proof Problem

/-! ### From runs to `TM2OutputsInTime` -/

theorem initList_eq (w : List (Option Bool)) : initList tm w = cfg (some .A0) init (stk0 w) := by
  unfold initList cfg
  congr 1
  funext k; cases k <;> rfl

theorem haltList_eq (o : List (Option Bool)) : haltList tm o = cfg none init (stkO o) := by
  unfold haltList cfg
  congr 1
  funext k; cases k <;> rfl

theorem reach_outputs (w out : List (Option Bool)) (n m : ℕ)
    (h : Reach (cfg (some .A0) init (stk0 w)) (cfg none init (stkO out)) n) (hnm : n ≤ m) :
    Nonempty (TM2OutputsInTime tm w (some out) m) := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨⟨⟨k, ?_⟩, le_trans hk hnm⟩⟩
  show (flip bind tm.step)^[k] (some (initList tm w)) = some (haltList tm out)
  rw [initList_eq, haltList_eq]
  exact e

/-! ### Size bounds -/

theorem len_flat_enc (xs : List ℕ) : ((xs.map enc).flatten).length = inLen xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, ih, inLen, List.sum_cons]
    simp [enc, sb]

theorem mem_gapsR {zs : List ℕ} {d : ℕ} (h : d ∈ gapsR zs) : ∃ a ∈ zs, ∃ b ∈ zs, d = msbx a b := by
  induction zs with
  | nil => simp [gapsR] at h
  | cons a r ih =>
    cases r with
    | nil => simp [gapsR] at h
    | cons b r' =>
      simp only [gapsR, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨a, List.mem_cons_self, b, by simp, rfl⟩
      · obtain ⟨x, hx, y, hy, e⟩ := ih h
        exact ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, e⟩

theorem gapsR_length (zs : List ℕ) : (gapsR zs).length = zs.length - 1 := by
  induction zs with
  | nil => rfl
  | cons a r ih =>
    cases r with
    | nil => rfl
    | cons b r' => simp only [gapsR, List.length_cons] at ih ⊢; omega

theorem msbx_le (a b : ℕ) : msbx a b ≤ max (Nat.size a) (Nat.size b) := by
  unfold msbx
  have : Nat.size (a ^^^ b) ≤ max (Nat.size a) (Nat.size b) := by
    rw [Nat.size_le]
    exact Nat.xor_lt_two_pow (Nat.size_le.mp (le_max_left _ _)) (Nat.size_le.mp (le_max_right _ _))
  omega

theorem size_le_inLen {xs : List ℕ} {a : ℕ} (h : a ∈ xs) : Nat.size a + 1 ≤ inLen xs := by
  rw [← Nat.size_eq_bits_len]
  unfold inLen
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨a, h, rfl⟩)

theorem gap_le (xs : List ℕ) {d : ℕ} (h : d ∈ gapsR xs.reverse) : d ≤ inLen xs := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_gapsR h
  have := msbx_le a b
  have h1 := size_le_inLen (List.mem_reverse.mp ha)
  have h2 := size_le_inLen (List.mem_reverse.mp hb)
  omega

theorem len_le_inLen (xs : List ℕ) : xs.length ≤ inLen xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [inLen, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

theorem maxD_le (ds : List ℕ) (B : ℕ) (h : ∀ d ∈ ds, d ≤ B) : maxD ds ≤ B := by
  induction ds with
  | nil => simp [maxD]
  | cons a ds ih =>
    simp only [maxD, List.foldr_cons] at ih ⊢
    exact max_le (h a List.mem_cons_self) (ih fun d hd => h d (List.mem_cons_of_mem _ hd))

theorem accIter_len (ds : List ℕ) (j : ℕ) : (accIter ds 0 j ([], [])).1.length ≤ ds.countP (· < j) := by
  induction j with
  | zero => simp [accIter]
  | succ j ih =>
    rw [accIter_succ', zero_add]
    unfold accStep
    simp only
    have e1 := shiftH_len j (incL^[if j = 0 then 0 else ds.count j] (accIter ds 0 j ([], [])).1)
    have e2 := incL_iter_length (if j = 0 then 0 else ds.count j) (accIter ds 0 j ([], [])).1
    have e3 := countP_lt_succ ds j
    have : (if j = 0 then 0 else ds.count j) ≤ ds.count j := by split_ifs <;> omega
    omega

/-! ### The theorem -/

theorem sum_le_len_mul (l : List ℕ) (f : ℕ → ℕ) (B : ℕ) (h : ∀ d ∈ l, f d ≤ B) :
    (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h a List.mem_cons_self
    have := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    nlinarith

/-- The bundled machine. -/
noncomputable def M : TM2ComputableAux (Option Bool) (Option Bool) := ⟨tm, Equiv.refl _, Equiv.refl _⟩

theorem map_refl (w : List (Option Bool)) : w.map M.inputAlphabet.symm = w := List.map_id w
theorem map_refl' (w : List (M.tm.Γ M.tm.k₁)) : (w.map M.outputAlphabet : List (Option Bool)) = w := List.map_id w

theorem δ_efficient : IsEfficientlyComputable δ := by
  refine ⟨M, Polynomial.C 100 * (Polynomial.X + 1) ^ 3, ?_⟩
  intro S hS
  set xs := S.sort (· ≤ ·) with hxsdef
  have hxs : xs.Pairwise (· < ·) := pairwise_sort_lt S
  have hw : setWord S = (xs.map enc).flatten := by
    unfold setWord enc sb; rfl
  have hSx : S = xs.toFinset := (Finset.sort_toFinset _ _).symm
  have hlen : xs.length = S.card := Finset.length_sort _
  have hn : (setWord S).length = inLen xs := by rw [hw, len_flat_enc]
  have heval : (Polynomial.C 100 * (Polynomial.X + 1) ^ 3 : Polynomial ℕ).eval (setWord S).length =
      100 * (inLen xs + 1) ^ 3 := by simp [hn]
  rw [heval]
  have hc := Finset.card_pos.mpr hS
  rcases Nat.lt_or_ge S.card 3 with h3 | h3
  · rcases (show S.card = 1 ∨ S.card = 2 by omega) with h1 | h2
    · obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (hlen.trans h1)
      have r := run_one x
      rw [← hx] at r
      refine ⟨[none, MK, none], reach_outputs _ _ _ _ (by rw [map_refl, hw]; exact r) ?_, [], [true], ?_, ?_, ?_⟩
      · have := Nat.le_self_pow (show 3 ≠ 0 by norm_num) (inLen xs + 1); omega
      · rw [map_refl']; have := outputItems_rep 0; exact this
      · decide
      · rw [δ_small (by omega)]; simp [natOfBits]
    · obtain ⟨x, y, hxy⟩ := List.length_eq_two.mp (hlen.trans h2)
      have hlt : x < y := by rw [hxy] at hxs; simpa using hxs
      have r := run_two x y hlt
      rw [← hxy] at r
      have hd : msbx y x ≤ inLen xs := gap_le xs (by rw [hxy]; simp [gapsR])
      refine ⟨List.replicate (msbx y x + 1) MK ++ [none, MK, none],
        reach_outputs _ _ _ _ (by rw [map_refl, hw]; exact r) ?_, List.replicate (msbx y x + 1) true, [true],
        by erw [map_refl']; exact outputItems_rep _, by decide, ?_⟩
      · have := Nat.le_self_pow (show 3 ≠ 0 by norm_num) (inLen xs + 1); omega
      · have hS2 : S = {x, y} := by rw [hSx, hxy]; simp
        rw [hS2, δ_pair (Nat.ne_of_lt hlt), natOfBits_rep]
        simp only [natOfBits, List.foldr_cons, List.foldr_nil, if_true]
        unfold ud
        rw [msbx_comm]
        unfold msbx
        have := size_xor_pos (Nat.ne_of_lt hlt)
        rw [show Nat.size (x ^^^ y) - 1 + 1 = Nat.size (x ^^^ y) by omega]
        simp
  · have hx3 : 3 ≤ xs.length := by omega
    have hne : xs ≠ [] := by intro h; rw [h] at hx3; simp at hx3
    obtain ⟨vF, hcore, r⟩ := run_main xs hxs hx3
    set ds := gapsR xs.reverse with hds
    set p := accIter ds 0 (maxD ds + 1) ([], [])
    obtain ⟨a1, a2, a3, a4⟩ := acc_inv ds (maxD ds + 1) (by omega)
    have hnone : none ∉ p.2.reverse ++ p.1 := by
      simp only [List.mem_append, List.mem_reverse, not_or]; exact ⟨a4, a3⟩
    refine ⟨some (bfinS vF) :: (p.2.reverse ++ p.1) ++ [none, MK, none],
      reach_outputs _ _ _ _ (by rw [map_refl, hw]; exact r) ?_, bfinS vF :: (p.2.reverse ++ p.1).reduceOption, [true],
      by erw [map_refl']; exact outputItems_main _ _ hnone, by decide, ?_⟩
    · -- time bound
      set n := inLen xs
      have hdl : ds.length ≤ n := by
        rw [hds, gapsR_length, List.length_reverse]; have := len_le_inLen xs; omega
      have hdle : ∀ d ∈ ds, d ≤ n := fun d hd => gap_le xs hd
      have hJ : maxD ds ≤ n := maxD_le ds n hdle
      have hLC : levelCost ds ≤ n * (6 * n + 8) + 6 := by
        unfold levelCost
        have := sum_le_len_mul ds (fun d => 2 * d + 8 + 4 * ds.length) (6 * n + 8)
          (fun d hd => by have := hdle d hd; omega)
        nlinarith
      have hH : ((ds.reverse).map (outH (maxD ds))).flatten.length ≤ n * (n + 1) := by
        rw [List.length_flatten, List.map_map, List.map_reverse, List.sum_reverse]
        have := sum_le_len_mul ds ((List.length ∘ outH (maxD ds))) (n + 1)
          (fun d hd => by simp [outH]; have := hdle d hd; omega)
        nlinarith
      have hAH : p.1.length ≤ n := le_trans (accIter_len ds _) (le_trans List.countP_le_length hdl)
      have hAL : p.2.length ≤ n := by rw [a2]; omega
      have h1 : (maxD ds + 1) * levelCost ds ≤ (n + 1) * (n * (6 * n + 8) + 6) :=
        Nat.mul_le_mul (by omega) hLC
      nlinarith
    · rw [hSx, δ_big (by rw [← hSx]; omega), ← hSx]
      have hpw : Pw S = 2 * valO (p.2.reverse ++ p.1) := by
        rw [hSx, pw_eq xs hxs hne, ← a1, valO_append, List.length_reverse, a2]
        simp only [Nat.add_sub_cancel]
        rw [pow_succ]; ring
      have hβ : β S = bfinS vF := by
        rw [hSx, β_eq xs hxs hne, bfinS_eq, hcore, levelsC_spec ds _ 0 c0 clean_c0, bOf_c0]
      simp only [natOfBits, List.foldr_cons, List.foldr_nil]
      rw [← natOfBits, natOfBits_reduce _ hnone, hpw, hβ]
      push_cast
      simp only [if_true, div_one]

end Proof.TM
