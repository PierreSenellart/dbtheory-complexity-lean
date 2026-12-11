import Proof.NPMembership
import Proof.ReductionMap

namespace Red
open Spec RawCheck Problem Cslib.Complexity

def toSet (n : ℕ) (b : List Bool) : Finset (Fin n) := Finset.univ.filter fun j => b.getD j false = true

theorem mem_toSet {n : ℕ} {b : List Bool} {j : Fin n} : j ∈ toSet n b ↔ b.getD j false = true := by
  simp [toSet]

def mkEntry (n : ℕ) (e : RawEntry) : Entry n :=
  ⟨⟨toSet n e.1, toSet n e.2.1, e.2.2.1⟩, e.2.2.2.1, e.2.2.2.2⟩

def fromRaw (r : RawInstance) : Instance := ⟨r.1, r.2.map (mkEntry r.1)⟩

theorem charVec_toSet {n : ℕ} (b : List Bool) (h : b.length = n) : charVec (toSet n b) = b := by
  apply List.ext_getElem
  · simp [length_charVec, h]
  · intro j h1 h2
    rw [getElem_charVec]
    simp [mem_toSet, h2]

/-- Raw instances whose bit vectors all have length `n`. -/
def RawOK (r : RawInstance) : Prop := ∀ e ∈ r.2, e.1.length = r.1 ∧ e.2.1.length = r.1

theorem rawInstance_fromRaw (r : RawInstance) (h : RawOK r) : rawInstance (fromRaw r) = r := by
  obtain ⟨n, es⟩ := r
  simp only [rawInstance, fromRaw, List.map_map, Prod.mk.injEq, true_and]
  conv_rhs => rw [← List.map_id es]
  apply List.map_congr_left
  intro e he
  obtain ⟨h1, h2⟩ := h e he
  simp only [Function.comp_apply, rawEntry, mkEntry, id_eq]
  rw [charVec_toSet _ h1, charVec_toSet _ h2]

theorem wellFormed_fromRaw (r : RawInstance) (h : RawOK r) :
    WellFormed (fromRaw r) ↔ wf r = true := by
  rw [← wf_iff, rawInstance_fromRaw r h]

/-- The contribution of a raw entry to `L(V)`. -/
noncomputable def tm {n : ℕ} (V : Finset (Fin n)) (e : RawEntry) : ℝ :=
  if toSet n e.1 ⊆ V ∧ ¬ toSet n e.2.1 ⊆ V then (e.2.2.2.1 : ℝ) / (e.2.2.2.2 : ℝ) else 0

theorem tm_nonneg {n : ℕ} (V : Finset (Fin n)) (e : RawEntry) : 0 ≤ tm V e := by
  unfold tm; split_ifs <;> positivity

theorem Lsum_fromRaw (r : RawInstance) (V : Finset (Fin r.1)) :
    Lsum (fromRaw r) V = (r.2.map (tm V)).sum := by
  simp only [Lsum, fromRaw, List.map_map]
  rfl


theorem getD_map_append (D : List ℕ) (p : ℕ → Bool) (c : Bool) (j : ℕ) :
    (D.map p ++ [c]).getD j false =
      if h : j < D.length then p D[j] else (decide (j = D.length) && c) := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simpa using h)]
    simp
  · by_cases hj : j = D.length
    · subst hj
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
      simp
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      simp [hj]

theorem toSet_replicate_false (n m : ℕ) : toSet n (List.replicate m false) = ∅ := by
  ext j; simp [mem_toSet, List.getD_replicate]

theorem toSet_replicate_true (n : ℕ) : toSet n (List.replicate n true) = Finset.univ := by
  ext j; simp [mem_toSet, List.getD_eq_getElem _ _ (by simp : (j : ℕ) < (List.replicate n true).length)]

theorem toSet_map_subset (D : List ℕ) (p : ℕ → Bool) (V : Finset (Fin (D.length + 1))) :
    toSet (D.length + 1) (D.map p ++ [false]) ⊆ V ↔
      ∀ (j : ℕ) (h : j < D.length), p D[j] = true → (⟨j, by omega⟩ : Fin (D.length + 1)) ∈ V := by
  constructor
  · intro hV j h hp
    apply hV
    rw [mem_toSet, getD_map_append]
    simpa [h] using hp
  · intro hV j hj
    rw [mem_toSet, getD_map_append] at hj
    split_ifs at hj with h
    · exact hV j h hj
    · simp at hj

theorem toSet_last_subset (m : ℕ) (V : Finset (Fin (m + 1))) :
    toSet (m + 1) (List.replicate m false ++ [true]) ⊆ V ↔ Fin.last m ∈ V := by
  have : toSet (m + 1) (List.replicate m false ++ [true]) = {Fin.last m} := by
    ext j
    rw [mem_toSet, Finset.mem_singleton]
    by_cases h : (j : ℕ) < m
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simpa using h)]
      simp only [List.getElem_replicate, Bool.false_eq_true, false_iff]
      intro hj; rw [hj] at h; simp at h
    · have hj : (j : ℕ) = m := by omega
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate, List.getElem_singleton, true_iff]
      exact Fin.ext hj
  rw [this, Finset.singleton_subset_iff]


section Main
variable (x : VCI)

/-- "Vertex `v` has a position in `D` outside `V`." -/
def Out (V : Finset (Fin (n0 x + 1))) (v : ℕ) : Prop :=
  ∃ (j : ℕ) (h : j < n0 x), (D x)[j] = v ∧ (⟨j, by omega⟩ : Fin (n0 x + 1)) ∉ V

open Classical in
theorem tm_entry1 (V : Finset (Fin (n0 x + 1))) (v : ℕ) :
    tm V (entry1 x v) = if Out x V v then (1 : ℝ) / ((x.k : ℝ) + 1) else 0 := by
  unfold tm entry1
  simp only [toSet_replicate_false, Finset.empty_subset, true_and]
  have := toSet_map_subset (D x) (fun d => decide (d = v)) V
  simp only [decide_eq_true_eq] at this
  by_cases h : Out x V v
  · rw [if_pos h, if_pos]
    · push_cast; ring
    · intro hsub
      obtain ⟨j, hj, hv, hnot⟩ := h
      exact hnot ((this.1 hsub) j hj hv)
  · rw [if_neg h, if_neg]
    rw [not_not]
    exact this.2 (fun j hj hv => by by_contra hc; exact h ⟨j, hj, hv, hc⟩)

theorem tm_entry2 (V : Finset (Fin (n0 x + 1))) (hV : V ≠ Finset.univ) (s : List Bool) :
    tm V (entry2 x s) = if toSet (n0 x + 1) s ⊆ V then 1 else 0 := by
  unfold tm entry2
  simp only [toSet_replicate_true, Finset.univ_subset_iff, hV, not_false_eq_true, and_true]
  norm_num

theorem tm_entry3 (V : Finset (Fin (n0 x + 1))) (hV : V ≠ Finset.univ) :
    tm V (entry3 x) = if Fin.last (n0 x) ∈ V then 1 else 0 := by
  unfold tm entry3
  simp only [toSet_replicate_true, Finset.univ_subset_iff, hV, not_false_eq_true, and_true,
    toSet_last_subset]
  norm_num

theorem Lsum_main (V : Finset (Fin (n0 x + 1))) :
    Lsum (fromRaw (mainRaw x)) V =
      ((D x).map fun v => tm V (entry1 x v)).sum +
        (((SL x).map fun s => tm V (entry2 x s)).sum + tm V (entry3 x)) := by
  refine (Lsum_fromRaw (mainRaw x) V).trans ?_
  simp [mainRaw, List.sum_append, Function.comp_def]

end Main


section Facts
variable (x : VCI)

theorem mem_SL {s : List Bool} : s ∈ SL x ↔ ∃ e ∈ PE x, setVec x e = s := by
  unfold SL; rw [List.mem_eraseDupsBy_eq, List.mem_map]

theorem nodup_SL : (SL x).Nodup := List.nodup_eraseDupsBy_eq _

theorem mem_PE {e : ℕ × ℕ} : e ∈ PE x ↔
    e ∈ x.graph.edges ∧ e.1 ∈ x.graph.vertices ∧ e.2 ∈ x.graph.vertices ∧ e.1 ≠ e.2 := by
  unfold PE; rw [VertexCover.mem_uncoveredEdges_iff]; simp

theorem mem_D {v : ℕ} : v ∈ D x ↔ v ∈ x.graph.vertices := Graph.mem_distinctVertices

theorem nodup_D : (D x).Nodup := Graph.nodup_distinctVertices _

theorem n0_eq : n0 x = x.graph.vertices.toFinset.card := Graph.length_distinctVertices _

theorem length_setVec (e : ℕ × ℕ) : (setVec x e).length = n0 x + 1 := by
  simp [setVec, n0]

theorem setVec_subset (V : Finset (Fin (n0 x + 1))) (e : ℕ × ℕ) :
    toSet (n0 x + 1) (setVec x e) ⊆ V ↔
      ∀ (j : ℕ) (h : j < n0 x), ((D x)[j] = e.1 ∨ (D x)[j] = e.2) →
        (⟨j, by omega⟩ : Fin (n0 x + 1)) ∈ V := by
  have := toSet_map_subset (D x) (fun d => decide (d = e.1) || decide (d = e.2)) V
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  exact this

theorem getLast_setVec (e : ℕ × ℕ) : (setVec x e).getD (n0 x) false = false := by
  unfold setVec; rw [getD_map_append]; simp [n0]

theorem rawOK_main : RawOK (mainRaw x) := by
  intro e he
  simp only [mainRaw, List.mem_append, List.mem_map, List.mem_singleton] at he
  rcases he with ⟨v, -, rfl⟩ | ⟨s, hs, rfl⟩ | rfl
  · simp [entry1, n0, mainRaw]
  · obtain ⟨e, -, rfl⟩ := (mem_SL x).1 hs
    simp [entry2, length_setVec, mainRaw]
  · simp [entry3, mainRaw]

end Facts


section WF
variable (x : VCI)

theorem subBits_replicate_false (m : ℕ) (y : List Bool) :
    subBits (List.replicate m false) y = true := by
  rw [subBits_iff]; intro i h1 h2 h; simp at h

theorem subBits_replicate_true (m : ℕ) (y : List Bool) :
    subBits y (List.replicate m true) = true := by
  rw [subBits_iff]; intro i h1 h2 _; simp

theorem getD_replicate_true (m j : ℕ) (h : j < m) : (List.replicate m true).getD j false = true := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp

theorem entry1_Y_last (v : ℕ) : (entry1 x v).2.1.getD (n0 x) false = false := by
  unfold entry1; rw [getD_map_append]; simp [n0]

theorem entry3_X_last : (entry3 x).1.getD (n0 x) false = true := by
  unfold entry3
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
  simp

theorem wf_main : wf (mainRaw x) = true := by
  unfold wf
  rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro e he
    simp only [mainRaw, List.mem_append, List.mem_map, List.mem_singleton] at he
    rcases he with ⟨v, -, rfl⟩ | ⟨s, hs, rfl⟩ | rfl
    · simp [entryOK, entry1, subBits_replicate_false]
    · simp [entryOK, entry2, subBits_replicate_true]
    · simp [entryOK, entry3, subBits_replicate_true]
  · simp only [mainRaw, List.map_append, List.map_map, List.map_cons, List.map_nil]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨?_, ⟨?_, List.nodup_singleton _, ?_⟩, ?_⟩
    · -- distinct vertices give distinct keys
      refine (List.nodup_map_iff_inj_on (nodup_D x)).2 fun v hv w _ hvw => ?_
      have h2 : (entry1 x v).2.1 = (entry1 x w).2.1 := congrArg (fun k => k.2.1) hvw
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hv
      have h3 := congrArg (fun l => l.getD j false) h2
      simp only [entry1] at h3
      rw [getD_map_append, getD_map_append] at h3
      simpa [hj] using h3
    · refine (List.nodup_map_iff_inj_on (nodup_SL x)).2 fun s _ t _ hst => ?_
      exact congrArg (fun k => k.1) hst
    · intro a ha b hb
      simp only [List.mem_singleton] at hb
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
      subst hb
      obtain ⟨e, -, rfl⟩ := (mem_SL x).1 hs
      intro h
      have := congrArg (fun k : List Bool × List Bool × ℕ => k.1.getD (n0 x) false) h
      simp only [Function.comp_apply, key, entry2] at this
      rw [getLast_setVec] at this
      have h3 := entry3_X_last x
      simp only [entry3] at h3 this
      rw [h3] at this
      exact absurd this (by decide)
    · intro a ha b hb
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
      intro h
      have := congrArg (fun k : List Bool × List Bool × ℕ => k.2.1.getD (n0 x) false) h
      have h1 := entry1_Y_last x v
      simp only [Function.comp_apply, key] at this
      rw [h1] at this
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hb
      rcases hb with ⟨s, -, rfl⟩ | rfl
      · simp [key, entry2, getD_replicate_true] at this
      · simp [key, entry3, getD_replicate_true] at this

end WF


section Correct
variable (x : VCI)

theorem sum_ite_const {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P] (c : ℝ) :
    (l.map fun a => if P a then c else 0).sum = (l.filter fun a => decide (P a)).length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : P a
    · simp [List.filter_cons, h, ih]; ring
    · simp [List.filter_cons, h, ih]

theorem le_sum_of_mem {α : Type*} (l : List α) (f : α → ℝ) (hf : ∀ a ∈ l, 0 ≤ f a) {a : α}
    (ha : a ∈ l) : f a ≤ (l.map f).sum :=
  List.single_le_sum (by simpa using hf) _ (List.mem_map_of_mem ha)

theorem sum_nonneg' {α : Type*} (l : List α) (f : α → ℝ) (hf : ∀ a ∈ l, 0 ≤ f a) :
    0 ≤ (l.map f).sum :=
  List.sum_nonneg (by simpa using hf)

/-- The three parts of `L(V)` are nonnegative, and each bounds `L(V)` from below. -/
theorem parts_le (V : Finset (Fin (n0 x + 1))) :
    let A := ((D x).map fun v => tm V (entry1 x v)).sum
    let B := ((SL x).map fun s => tm V (entry2 x s)).sum
    let C := tm V (entry3 x)
    0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ Lsum (fromRaw (mainRaw x)) V = A + (B + C) :=
  ⟨sum_nonneg' _ _ (fun _ _ => tm_nonneg _ _), sum_nonneg' _ _ (fun _ _ => tm_nonneg _ _),
    tm_nonneg _ _, Lsum_main x V⟩

open Classical in
theorem partA_eq (V : Finset (Fin (n0 x + 1))) :
    ((D x).map fun v => tm V (entry1 x v)).sum =
      ((D x).filter fun v => decide (Out x V v)).length * ((1 : ℝ) / ((x.k : ℝ) + 1)) := by
  simp only [tm_entry1]
  exact sum_ite_const _ _ _

theorem card_filter_le {l : List ℕ} (hl : l.Nodup) (P : ℕ → Bool) (S : Finset ℕ)
    (h : ∀ v ∈ l, P v = true → v ∈ S) : (l.filter P).length ≤ S.card := by
  rw [← List.toFinset_card_of_nodup (hl.filter _)]
  apply Finset.card_le_card
  intro v hv
  simp only [List.mem_toFinset, List.mem_filter] at hv
  exact h v hv.1 hv.2

end Correct


section Correct2
variable (x : VCI)

theorem adj_PE {u v : ℕ} (hu : u ∈ x.graph.vertices) (hv : v ∈ x.graph.vertices)
    (h : x.graph.toSimpleGraph.Adj u v) : (u, v) ∈ PE x ∨ (v, u) ∈ PE x := by
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at h
  obtain ⟨hne, he | he⟩ := h
  · exact Or.inl ((mem_PE x).2 ⟨he, hu, hv, hne⟩)
  · exact Or.inr ((mem_PE x).2 ⟨he, hv, hu, Ne.symm hne⟩)

theorem PE_adj {e : ℕ × ℕ} (he : e ∈ PE x) : e.1 ∈ x.graph.vertices ∧ e.2 ∈ x.graph.vertices ∧
    x.graph.toSimpleGraph.Adj e.1 e.2 := by
  obtain ⟨h1, h2, h3, h4⟩ := (mem_PE x).1 he
  exact ⟨h2, h3, Cslib.Complexity.Graph.toSimpleGraph_adj.2 ⟨h4, Or.inl h1⟩⟩

open Classical in
theorem isYes_main_iff (hk : x.k ≤ n0 x) : IsYes (fromRaw (mainRaw x)) ↔ x ∈ VertexCover := by
  have hwf : WellFormed (fromRaw (mainRaw x)) :=
    (wellFormed_fromRaw _ (rawOK_main x)).2 (wf_main x)
  have hk1 : (0 : ℝ) < (x.k : ℝ) + 1 := by positivity
  unfold IsYes
  rw [not_mem_Delta_iff, mem_VertexCover_iff_exists_card_le]
  constructor
  · rintro ⟨-, V', hV', hL⟩
    let V : Finset (Fin (n0 x + 1)) := V'
    have hV : V ≠ Finset.univ := hV'
    obtain ⟨hA, hB, hC, hsum⟩ := parts_le x V
    have hL' : Lsum (fromRaw (mainRaw x)) V < 1 := hL
    rw [hsum] at hL'
    -- the extra variable is not in `V`
    have hlast : Fin.last (n0 x) ∉ V := by
      intro h
      rw [tm_entry3 x V hV, if_pos h] at hL'
      linarith
    -- no edge set is contained in `V`
    have hedge : ∀ e ∈ PE x, ¬ toSet (n0 x + 1) (setVec x e) ⊆ V := by
      intro e he hsub
      have hmem : setVec x e ∈ SL x := (mem_SL x).2 ⟨e, he, rfl⟩
      have := le_sum_of_mem (SL x) (fun s => tm V (entry2 x s)) (fun _ _ => tm_nonneg _ _) hmem
      rw [tm_entry2 x V hV, if_pos hsub] at this
      linarith
    -- few vertices are outside `V`
    have hcount : ((D x).filter fun v => decide (Out x V v)).length ≤ x.k := by
      have hA' := partA_eq x V
      have : (((D x).filter fun v => decide (Out x V v)).length : ℝ) * (1 / ((x.k : ℝ) + 1)) < 1 := by
        rw [← hA']; linarith
      rw [mul_one_div, div_lt_one hk1] at this
      exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
    refine ⟨(n0_eq x) ▸ hk, ((D x).filter fun v => decide (Out x V v)).toFinset, ?_, ?_, ?_⟩
    · intro v hv
      simp only [List.mem_toFinset, List.mem_filter] at hv
      exact (mem_D x).1 hv.1
    · intro u hu v hv huv
      have key : ∀ e ∈ PE x, e.1 ∈ ((D x).filter fun v => decide (Out x V v)).toFinset ∨
          e.2 ∈ ((D x).filter fun v => decide (Out x V v)).toFinset := by
        intro e he
        have := hedge e he
        rw [setVec_subset] at this
        push Not at this
        obtain ⟨j, hj, hjv, hjV⟩ := this
        have hout : Out x V (D x)[j] := ⟨j, hj, rfl, hjV⟩
        have hmem : (D x)[j] ∈ ((D x).filter fun v => decide (Out x V v)).toFinset := by
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          exact ⟨List.getElem_mem _, hout⟩
        rcases hjv with h | h
        · exact Or.inl (h ▸ hmem)
        · exact Or.inr (h ▸ hmem)
      rcases adj_PE x hu hv huv with h | h
      · exact key _ h
      · exact (key _ h).symm
    · exact (List.toFinset_card_le _).trans hcount
  · rintro ⟨-, S, hSV, hS, hcard⟩
    refine ⟨hwf, ?_⟩
    let V : Finset (Fin (n0 x + 1)) :=
      Finset.univ.filter fun j => ∃ h : (j : ℕ) < n0 x, (D x)[(j : ℕ)] ∉ S
    have hmemV : ∀ (j : ℕ) (h : j < n0 x), (⟨j, by omega⟩ : Fin (n0 x + 1)) ∈ V ↔ (D x)[j] ∉ S := by
      intro j h
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h'⟩ => h', fun h' => ⟨h, h'⟩⟩
    have hlast : Fin.last (n0 x) ∉ V := by simp [V]
    have hV : V ≠ Finset.univ := fun h => hlast (h ▸ Finset.mem_univ _)
    refine ⟨V, hV, ?_⟩
    obtain ⟨hA, hB, hC, hsum⟩ := parts_le x V
    show Lsum (fromRaw (mainRaw x)) V < 1
    rw [hsum, tm_entry3 x V hV, if_neg hlast]
    have hB0 : ((SL x).map fun s => tm V (entry2 x s)).sum = 0 := by
      apply List.sum_eq_zero
      intro t ht
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
      obtain ⟨e, he, rfl⟩ := (mem_SL x).1 hs
      rw [tm_entry2 x V hV, if_neg]
      rw [setVec_subset]
      obtain ⟨h1, h2, hadj⟩ := PE_adj x he
      intro hsub
      rcases hS _ h1 _ h2 hadj with h | h
      · obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.1 ((mem_D x).2 h1)
        exact (hmemV j hj).1 (hsub j hj (Or.inl hjv)) (hjv ▸ h)
      · obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.1 ((mem_D x).2 h2)
        exact (hmemV j hj).1 (hsub j hj (Or.inr hjv)) (hjv ▸ h)
    rw [hB0, partA_eq]
    have hcnt : ((D x).filter fun v => decide (Out x V v)).length ≤ S.card := by
      apply card_filter_le (nodup_D x)
      intro v _ hv
      obtain ⟨j, hj, rfl, hjV⟩ := of_decide_eq_true hv
      by_contra hc
      exact hjV ((hmemV j hj).2 hc)
    have : (((D x).filter fun v => decide (Out x V v)).length : ℝ) ≤ x.k := by
      exact_mod_cast hcnt.trans hcard
    rw [add_zero, add_zero, mul_one_div, div_lt_one hk1]
    linarith

end Correct2


section Promise
variable (x : VCI)

theorem promise_main (hPE : PE x ≠ []) : Promise (fromRaw (mainRaw x)) := by
  refine ⟨(x.k : ℝ) + 2, by linarith [(Nat.cast_nonneg x.k : (0 : ℝ) ≤ x.k)], ?_⟩
  rw [smul_mem_Delta_iff _ (by positivity)]
  intro V' hV'
  let V : Finset (Fin (n0 x + 1)) := V'
  have hV : V ≠ Finset.univ := hV'
  obtain ⟨hA, hB, hC, hsum⟩ := parts_le x V
  show 1 ≤ ((x.k : ℝ) + 2) * Lsum (fromRaw (mainRaw x)) V
  rw [hsum]
  have hk0 : (0 : ℝ) ≤ x.k := Nat.cast_nonneg _
  by_cases hlast : Fin.last (n0 x) ∈ V
  · rw [tm_entry3 x V hV, if_pos hlast] at hC ⊢
    nlinarith
  by_cases hout : ∃ (j : ℕ) (h : j < n0 x), (⟨j, by omega⟩ : Fin (n0 x + 1)) ∉ V
  · obtain ⟨j, hj, hjV⟩ := hout
    have hmem : (D x)[j] ∈ D x := List.getElem_mem _
    have := le_sum_of_mem (D x) (fun v => tm V (entry1 x v)) (fun _ _ => tm_nonneg _ _) hmem
    classical
    rw [tm_entry1, if_pos ⟨j, hj, rfl, hjV⟩] at this
    have h1 : (1 : ℝ) / ((x.k : ℝ) + 1) ≤ ((D x).map fun v => tm V (entry1 x v)).sum := this
    have h2 : ((x.k : ℝ) + 2) * (1 / ((x.k : ℝ) + 1)) ≥ 1 := by
      rw [mul_one_div, ge_iff_le, le_div_iff₀ (by positivity)]; linarith
    nlinarith
  · push Not at hout
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hPE
    have hmem : setVec x e ∈ SL x := (mem_SL x).2 ⟨e, he, rfl⟩
    have := le_sum_of_mem (SL x) (fun s => tm V (entry2 x s)) (fun _ _ => tm_nonneg _ _) hmem
    rw [tm_entry2 x V hV, if_pos ((setVec_subset x V e).2 fun j hj _ => hout j hj)] at this
    nlinarith

end Promise


section Fixed

theorem rawOK_yes : RawOK yesRaw := by
  intro e he; simp only [yesRaw, List.mem_singleton] at he; subst he; simp [yesRaw]

theorem rawOK_no : RawOK noRaw := by intro e he; simp [noRaw] at he

theorem Lsum_yes (V : Finset (Fin 1)) (hV : V ≠ Finset.univ) :
    Lsum (fromRaw yesRaw) V = 1 / 2 := by
  have hV0 : V = ∅ := by
    rcases Finset.eq_empty_or_nonempty V with h | ⟨j, hj⟩
    · exact h
    · refine absurd ?_ hV
      ext i
      simp only [Finset.mem_univ, iff_true]
      rwa [Subsingleton.elim i j]
  refine (Lsum_fromRaw yesRaw V).trans ?_
  subst hV0
  simp only [yesRaw, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, tm]
  have h1 : toSet 1 [false] = ∅ := toSet_replicate_false 1 1
  have h2 : toSet 1 [true] = Finset.univ := toSet_replicate_true 1
  rw [h1, h2]
  simp

theorem isYes_yes : IsYes (fromRaw yesRaw) := by
  refine ⟨(wellFormed_fromRaw _ rawOK_yes).2 (by decide), (not_mem_Delta_iff _).2 ?_⟩
  have h0 : (∅ : Finset (Fin 1)) ≠ Finset.univ := by
    intro h; have := Finset.mem_univ (0 : Fin 1); rw [← h] at this; simp at this
  refine ⟨(∅ : Finset (Fin 1)), h0, ?_⟩
  rw [Lsum_yes _ h0]; norm_num

theorem promise_yes : Promise (fromRaw yesRaw) := by
  refine ⟨2, by norm_num, (smul_mem_Delta_iff _ (by norm_num)).2 fun V hV => ?_⟩
  rw [Lsum_yes V hV]; norm_num

theorem not_isYes_no : ¬ IsYes (fromRaw noRaw) := by
  rintro ⟨-, h⟩
  obtain ⟨V, hV, -⟩ := (not_mem_Delta_iff _).1 h
  exact hV (Subsingleton.elim (α := Finset (Fin 0)) _ _)

theorem promise_no : Promise (fromRaw noRaw) := by
  refine ⟨2, by norm_num, (smul_mem_Delta_iff _ (by norm_num)).2 fun V hV => ?_⟩
  exact absurd (Subsingleton.elim (α := Finset (Fin 0)) _ _) hV

end Fixed

/-- The reduction. -/
def f (x : VCI) : Instance := fromRaw (g x)

theorem rawOK_g (x : VCI) : RawOK (g x) := by
  unfold g
  split_ifs
  · exact rawOK_main x
  · exact rawOK_yes
  · exact rawOK_no

theorem f_poly : Turing.MultiTapeTM.ComputableInPolyTime f encX Spec.enc :=
  g_poly.of_enc_eq fun x => by
    show encRawInstance (rawInstance (fromRaw (g x))) = _
    rw [rawInstance_fromRaw _ (rawOK_g x)]
    rfl

theorem f_spec (x : VCI) : Promise (f x) ∧ (x ∈ VertexCover ↔ IsYes (f x)) := by
  unfold f g
  by_cases hk : x.k ≤ n0 x
  · by_cases hPE : PE x = []
    · have h1 : ¬ ((decide (x.k ≤ n0 x) && !(PE x).isEmpty) = true) := by simp [hPE]
      have h2 : decide (x.k ≤ n0 x) = true := decide_eq_true hk
      rw [if_neg h1, if_pos h2]
      refine ⟨promise_yes, iff_of_true ?_ isYes_yes⟩
      rw [mem_VertexCover_iff_exists_card_le]
      refine ⟨(n0_eq x) ▸ hk, ∅, by simp, fun u hu v hv huv => ?_, by simp⟩
      rcases adj_PE x hu hv huv with h | h <;> simp [hPE] at h
    · have h1 : (decide (x.k ≤ n0 x) && !(PE x).isEmpty) = true := by
        simp [hk, List.isEmpty_iff, hPE]
      rw [if_pos h1]
      exact ⟨promise_main x hPE, (isYes_main_iff x hk).symm⟩
  · have h1 : ¬ ((decide (x.k ≤ n0 x) && !(PE x).isEmpty) = true) := by simp [hk]
    have h2 : ¬ decide (x.k ≤ n0 x) = true := by simp [hk]
    rw [if_neg h1, if_neg h2]
    refine ⟨promise_no, iff_of_false ?_ not_isYes_no⟩
    rw [mem_VertexCover_iff_exists_card_le]
    rintro ⟨h, -⟩
    exact hk ((n0_eq x) ▸ h)

end Red
