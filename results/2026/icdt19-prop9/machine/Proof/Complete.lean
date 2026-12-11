import Proof.Cut

/-! # Completeness of the verifier -/

open Finset Cslib.Algorithms.Lean.MaxFlow

namespace MNMF
open Problem

variable {I : Instance}

/-- Total finite capacity of the instance. -/
def capSum (I : Instance) : ℕ := (I.edges.map (fun e => e.2.2.getD 0)).sum

theorem isFlow_zero : IsFlow I (fun _ => 0) := by
  refine ⟨fun _ => le_rfl, fun _ _ _ => by positivity, fun v _ _ _ => ?_⟩
  simp [inflow, outflow]

theorem getD_le_capSum (i : Fin I.edges.length) : (I.edges.get i).2.2.getD 0 ≤ capSum I :=
  List.le_sum_of_mem (List.mem_map.2 ⟨_, edge_mem i, rfl⟩)

theorem sum_le_capSum (p : Fin I.edges.length → Prop) [DecidablePred p] :
    (∑ i, if p i then (I.edges.get i).2.2.getD 0 else 0) ≤ capSum I := by
  calc (∑ i, if p i then (I.edges.get i).2.2.getD 0 else 0)
      ≤ ∑ i : Fin I.edges.length, (I.edges.get i).2.2.getD 0 :=
        sum_le_sum fun i _ => by split_ifs <;> simp
    _ = capSum I := by
        rw [capSum, ← Fin.sum_univ_fun_getElem]; rfl

/-- Positive inflow at a node comes from an edge with positive flow. -/
theorem exists_pos_of_inflow_pos {h : Flow I} {v : ℕ} (hv : 0 < inflow I h v) :
    ∃ i, (I.edges.get i).2.1 = v ∧ 0 < h i := by
  by_contra hc
  push Not at hc
  have : inflow I h v ≤ 0 := Finset.sum_nonpos fun i _ => by
    split_ifs with h1
    · exact hc i h1
    · exact le_rfl
  linarith

theorem exists_pos_of_outflow_pos {h : Flow I} {v : ℕ} (hv : 0 < outflow I h v) :
    ∃ i, (I.edges.get i).1 = v ∧ 0 < h i := by
  by_contra hc
  push Not at hc
  have : outflow I h v ≤ 0 := Finset.sum_nonpos fun i _ => by
    split_ifs with h1
    · exact hc i h1
    · exact le_rfl
  linarith

theorem inflow_pos {h : Flow I} (hh : IsFlow I h) {v : ℕ} {i : Fin I.edges.length}
    (hi : (I.edges.get i).2.1 = v) (hpos : 0 < h i) : 0 < inflow I h v := by
  refine lt_of_lt_of_le hpos ?_
  have := Finset.single_le_sum (f := fun j => if (I.edges.get j).2.1 = v then h j else 0)
    (fun j _ => by beta_reduce; split_ifs <;> simp [hh.1 j]) (mem_univ i)
  beta_reduce at this
  rw [if_pos hi] at this
  exact this

theorem outflow_pos {h : Flow I} (hh : IsFlow I h) {v : ℕ} {i : Fin I.edges.length}
    (hi : (I.edges.get i).1 = v) (hpos : 0 < h i) : 0 < outflow I h v := by
  refine lt_of_lt_of_le hpos ?_
  have := Finset.single_le_sum (f := fun j => if (I.edges.get j).1 = v then h j else 0)
    (fun j _ => by beta_reduce; split_ifs <;> simp [hh.1 j]) (mem_univ i)
  beta_reduce at this
  rw [if_pos hi] at this
  exact this

/-- **Completeness of the verifier.** Every yes-instance has an accepted certificate, with
flow values at most `capSum I + 1` and a duplicate-free list of nodes as cut. -/
theorem complete (hY : IsYes I) : ∃ fl S : List ℕ, check (I, (fl, S)) = true ∧
    fl.length = I.edges.length ∧ (∀ x ∈ fl, x ≤ capSum I + 1) ∧ S.Nodup ∧
    (∀ v ∈ S, v < I.numNodes) := by
  classical
  obtain ⟨hW, f, ⟨hf, hfmax⟩, A, hA, hAct⟩ := hY
  set F := value I f with hFdef
  have hF0 : 0 ≤ F := by
    have := hfmax _ isFlow_zero
    simpa [value, inflow, outflow] using this
  set K := ⌊F⌋₊ + 1 with hKdef
  have hK : F < K := by rw [hKdef]; push_cast; exact Nat.lt_floor_add_one F
  -- the cut
  set N1 := net I hW K (fun _ => True)
  have hst1 : N1.s ≠ N1.t := by simp [N1, net, hW.2.2.1]
  obtain ⟨g1, S1, -, hmin1, hval1⟩ := N1.exists_maxFlow_eq_minCut hst1
  have hg1 : (g1.value : ℝ) ≤ F := by
    rw [← value_toList]; exact hfmax _ (isFlow_toList g1)
  have hsmall : N1.cutCapacity S1 < K := by
    have : ((N1.cutCapacity S1 : ℤ) : ℝ) ≤ F := hval1 ▸ hg1
    have : (N1.cutCapacity S1 : ℝ) < K := by exact_mod_cast (lt_of_le_of_lt this hK)
    exact_mod_cast this
  obtain ⟨ha, hb⟩ := cut_of_small hsmall
  set S := SS S1 with hSdef
  have hs : I.source ∈ S := source_mem_SS hmin1.1
  have ht : I.sink ∉ S := sink_not_mem_SS hmin1.1
  set capS := ∑ i, if (I.edges.get i).1 ∈ S ∧ (I.edges.get i).2.1 ∉ S then
      (I.edges.get i).2.2.getD 0 else 0 with hcapS
  have hFcap : F = capS := by
    apply le_antisymm
    · refine (weak_duality hW hf hs ht).trans ?_
      rw [hcapS, Nat.cast_sum]
      refine sum_le_sum fun i _ => ?_
      split_ifs with hc
      · obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.1 (ha i hc.1 hc.2)
        rw [hc']; exact hf.2.1 i c hc'
      · exact le_rfl
    · have h1 : (capS : ℝ) ≤ N1.cutCapacity S1 := by exact_mod_cast hb
      have h2 : ((N1.cutCapacity S1 : ℤ) : ℝ) ≤ F := hval1 ▸ hg1
      push_cast at h2
      linarith
  -- the flow
  set N2 := net I hW K (fun i => 0 < f i)
  have hst2 : N2.s ≠ N2.t := by simp [N2, net, hW.2.2.1]
  obtain ⟨g2, S2, -, hmin2, hval2⟩ := N2.exists_maxFlow_eq_minCut hst2
  set fl := toList g2 with hfl
  set g := ofList I fl with hg
  have hgflow : IsFlow I g := isFlow_toList g2
  have hgval : value I g = F := by
    apply le_antisymm (hfmax _ hgflow)
    have := value_le_cutCapacity_of_support hf (fun i h => h) hK hmin2.1
    rw [hg, value_toList, hval2]
    push_cast
    exact this
  have hgsupp : ∀ i, 0 < g i → 0 < f i := by
    intro i hi
    rw [hg, ofList_toList] at hi
    exact P_of_toNat_pos g2 (by exact_mod_cast hi)
  -- the certificate
  refine ⟨fl, S.toList, ?_, by simp [fl, toList], ?_, Finset.nodup_toList _, ?_⟩
  · simp only [check, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      ne_eq, Finset.mem_toList]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hW.1, hW.2.1⟩, hW.2.2.1⟩, fun e he => (hW.2.2.2 e he).1⟩,
      fun e he => (hW.2.2.2 e he).2⟩, by simp [fl, toList]⟩, ?_⟩, ?_⟩, ⟨hs, ht⟩⟩, ?_⟩, ?_⟩, ?_⟩
    · -- capacities
      intro i hi
      have hi' := List.mem_range.1 hi
      rw [show i = (⟨i, hi'⟩ : Fin I.edges.length).val from rfl, getD_eq_get, toList_getD]
      unfold capOk
      have := toNat_le g2 ⟨i, hi'⟩
      unfold capK at this
      rcases hc : (I.edges.get ⟨i, hi'⟩).2.2 with _ | c
      · simp
      · rw [hc] at this; simp only [Option.getD_some, decide_eq_true_eq] at this ⊢
        split_ifs at this <;> omega
    · -- conservation
      intro v hv
      have hv' : v < I.numNodes := by simpa [rangeB] using hv
      by_cases hvs : v = I.source
      · exact Or.inl (Or.inl hvs)
      by_cases hvt : v = I.sink
      · exact Or.inl (Or.inr hvt)
      right
      have := hgflow.2.2 v hv' hvs hvt
      rw [hg, inflow_ofList, outflow_ofList] at this
      exact_mod_cast this
    · -- no infinite edge leaves the cut
      intro e he
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 he
      by_cases hc : (I.edges.get i).1 ∈ S ∧ (I.edges.get i).2.1 ∉ S
      · right; exact ha i hc.1 hc.2
      · left
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false',
          decide_eq_true_eq, Finset.mem_toList]
        tauto
    · -- value equals the cut capacity
      have hcut := cutCap_eq (I := I) S.toList
      simp only [Finset.mem_toList] at hcut
      have hcc : (cutCap I S.toList : ℝ) = capS := by rw [hcut, hcapS]; push_cast; rfl
      have hv := hgval
      rw [value, hg, inflow_ofList, outflow_ofList, hFcap] at hv
      have : (outF I fl I.source : ℝ) = inF I fl I.source + cutCap I S.toList := by
        rw [hcc]; linarith
      exact_mod_cast this
    · -- number of active nodes
      have hsub : ((rangeB I.numNodes).filter (fun v => decide (0 < inF I fl v) &&
          decide (0 < outF I fl v))).toFinset ⊆ A := by
        intro v hv
        simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
          rangeB, List.mem_range] at hv
        obtain ⟨hvn, hin, hout⟩ := hv
        have hin' : 0 < inflow I g v := by rw [hg, inflow_ofList]; exact_mod_cast hin
        have hout' : 0 < outflow I g v := by rw [hg, outflow_ofList]; exact_mod_cast hout
        obtain ⟨i, hi, hpi⟩ := exists_pos_of_inflow_pos hin'
        obtain ⟨j, hj, hpj⟩ := exists_pos_of_outflow_pos hout'
        exact hAct v hvn ⟨inflow_pos hf hi (hgsupp i hpi), outflow_pos hf hj (hgsupp j hpj)⟩
      have hnd : ((rangeB I.numNodes).filter (fun v => decide (0 < inF I fl v) &&
          decide (0 < outF I fl v))).Nodup := (List.nodup_range).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      exact (Finset.card_le_card hsub).trans hA
  · -- flow values are bounded
    intro x hx
    simp only [fl, toList, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    have h1 := toNat_le g2 i
    have hKle : K ≤ capSum I + 1 := by
      have : ⌊F⌋₊ = capS := by rw [hFcap]; exact Nat.floor_natCast _
      rw [hKdef, this]
      have := sum_le_capSum (I := I) (fun i => (I.edges.get i).1 ∈ S ∧ (I.edges.get i).2.1 ∉ S)
      omega
    have h2 := getD_le_capSum i
    unfold capK at h1
    rcases hc : (I.edges.get i).2.2 with _ | c
    · rw [hc] at h1; split_ifs at h1 <;> simp at h1 <;> omega
    · rw [hc] at h1 h2; split_ifs at h1 <;> simp at h1 h2 <;> omega
  · intro v hv
    rw [Finset.mem_toList] at hv
    exact (mem_SS.1 hv).1

end MNMF
