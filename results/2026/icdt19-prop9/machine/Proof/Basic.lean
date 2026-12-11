import Proof.Verifier

/-!
# Basic facts on flows of `Problem.Instance`: integral flows given by lists, weak duality, and
soundness of the verifier.
-/

open Finset

namespace MNMF
open Problem

variable {I : Instance}

theorem sum_filter_map {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum = (l.map (fun i => if p i then f i else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem list_range_sum (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ range m, f i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- The real flow given by a list of natural numbers (one per edge). -/
noncomputable def ofList (I : Instance) (fl : List ℕ) : Flow I := fun i => (fl.getD i 0 : ℝ)

theorem getD_eq_get (i : Fin I.edges.length) : I.edges.getD i dflt = I.edges.get i := by
  simp

theorem inflow_ofList (fl : List ℕ) (v : ℕ) : inflow I (ofList I fl) v = (inF I fl v : ℝ) := by
  unfold inflow inF ofList
  rw [sum_filter_map, list_range_sum, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [getD_eq_get]; split_ifs <;> simp_all

theorem outflow_ofList (fl : List ℕ) (v : ℕ) : outflow I (ofList I fl) v = (outF I fl v : ℝ) := by
  unfold outflow outF ofList
  rw [sum_filter_map, list_range_sum, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [getD_eq_get]; split_ifs <;> simp_all

theorem cutCap_eq (S : List ℕ) :
    (cutCap I S : ℝ) = ∑ i : Fin I.edges.length,
      if (I.edges.get i).1 ∈ S ∧ (I.edges.get i).2.1 ∉ S then
        (((I.edges.get i).2.2.getD 0 : ℕ) : ℝ) else 0 := by
  unfold cutCap
  rw [sum_filter_map, Nat.cast_list_sum, List.map_map, ← Fin.sum_univ_fun_getElem]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [List.get_eq_getElem, Function.comp_apply]
  split_ifs <;> simp_all

theorem sum_out_sub_in (h : Flow I) (S : Finset ℕ) :
    ∑ v ∈ S, (outflow I h v - inflow I h v) =
      ∑ i, ((if (I.edges.get i).1 ∈ S then h i else 0) -
        (if (I.edges.get i).2.1 ∈ S then h i else 0)) := by
  simp only [outflow, inflow, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := S)]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> simp

theorem edge_mem (i : Fin I.edges.length) : I.edges.get i ∈ I.edges := List.get_mem _ _

theorem inflow_eq_zero_of_ge (hW : WellFormed I) (h : Flow I) {v : ℕ} (hv : ¬ v < I.numNodes) :
    inflow I h v = 0 :=
  Finset.sum_eq_zero fun i _ => by
    have := (hW.2.2.2 _ (edge_mem i)).2
    split_ifs with he
    · exact absurd (he ▸ this) hv
    · rfl

theorem outflow_eq_zero_of_ge (hW : WellFormed I) (h : Flow I) {v : ℕ} (hv : ¬ v < I.numNodes) :
    outflow I h v = 0 :=
  Finset.sum_eq_zero fun i _ => by
    have := (hW.2.2.2 _ (edge_mem i)).1
    split_ifs with he
    · exact absurd (he ▸ this) hv
    · rfl

/-- Weak duality: the value of a flow is at most the flow on the edges leaving an `s`–`t` cut. -/
theorem weak_duality (hW : WellFormed I) {h : Flow I} (hh : IsFlow I h) {S : Finset ℕ}
    (hs : I.source ∈ S) (ht : I.sink ∉ S) :
    value I h ≤ ∑ i, if (I.edges.get i).1 ∈ S ∧ (I.edges.get i).2.1 ∉ S then h i else 0 := by
  have hval : value I h = ∑ v ∈ S, (outflow I h v - inflow I h v) := by
    rw [Finset.sum_eq_single I.source]
    · rfl
    · intro v hv hvs
      by_cases hvn : v < I.numNodes
      · rw [hh.2.2 v hvn hvs (fun h => ht (h ▸ hv))]; ring
      · rw [inflow_eq_zero_of_ge hW h hvn, outflow_eq_zero_of_ge hW h hvn]; ring
    · intro h; exact absurd hs h
  rw [hval, sum_out_sub_in]
  refine Finset.sum_le_sum fun i _ => ?_
  have := hh.1 i
  simp only [List.get_eq_getElem]
  by_cases h1 : I.edges[i.1].1 ∈ S <;> by_cases h2 : I.edges[i.1].2.1 ∈ S <;>
    simp [h1, h2, this]


theorem ofList_nonneg (fl : List ℕ) (i : Fin I.edges.length) : 0 ≤ ofList I fl i := by
  unfold ofList; positivity

/-- **Soundness of the verifier.** -/
theorem check_sound {I : Instance} {fl S : List ℕ} (h : check (I, (fl, S)) = true) :
    IsYes I := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    ne_eq] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hW : WellFormed I := ⟨h1.1.1, h1.1.2, h1.2, fun e he => ⟨h2 e he, h3 e he⟩⟩
  set g := ofList I fl with hgdef
  have hcap : ∀ i : Fin I.edges.length, ∀ c : ℕ, (I.edges.get i).2.2 = some c → g i ≤ c := by
    intro i c hc
    have := h5 i (List.mem_range.2 i.2)
    simp only [capOk, getD_eq_get, hc, Option.getD_some, decide_eq_true_eq] at this
    simp only [hgdef, ofList]
    exact_mod_cast this
  have hg : IsFlow I g := by
    refine ⟨ofList_nonneg fl, hcap, fun v hv hvs hvt => ?_⟩
    rw [inflow_ofList, outflow_ofList]
    have := h6 v (by simp [rangeB, hv])
    rcases this with (h | h) | h
    · exact absurd h hvs
    · exact absurd h hvt
    · exact_mod_cast h
  have hval : value I g = cutCap I S := by
    unfold value; rw [inflow_ofList, outflow_ofList, h9]; push_cast; ring
  refine ⟨hW, g, ⟨hg, fun k hk => ?_⟩, ?_⟩
  · rw [hval, cutCap_eq]
    refine (weak_duality hW hk (S := S.toFinset) (by simpa using h7.1) (by simpa using h7.2)).trans
      (Finset.sum_le_sum fun i _ => ?_)
    simp only [List.mem_toFinset]
    split_ifs with hc
    · have := h8 _ (edge_mem i)
      rcases this with h | h
      · simp only [List.get_eq_getElem] at hc
        simp at h; exact absurd (h hc.1) hc.2
      · obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.1 h
        rw [hc', Option.getD_some]
        exact hk.2.1 i c hc'
    · exact le_rfl
  · refine ⟨((rangeB I.numNodes).filter (fun v => decide (0 < inF I fl v) &&
      decide (0 < outF I fl v))).toFinset, (List.toFinset_card_le _).trans h10, fun v hv hact => ?_⟩
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨by simp [rangeB, hv], ?_⟩
    have h1 := hact.1; have h2 := hact.2
    rw [inflow_ofList] at h1; rw [outflow_ofList] at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end MNMF
