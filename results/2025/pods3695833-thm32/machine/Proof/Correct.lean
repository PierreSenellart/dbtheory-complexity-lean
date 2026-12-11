import Proof.Construction
import Proof.Weitzman

/-!
# Correctness of the reduction
-/

namespace Proof

open Cslib.Complexity Cslib.Logic.PL

/-! ### Distances between the tuples -/

theorem slot_eq_iff {p r i j x r' i' j' x' : ℕ} {s s' : Bool} (hj : j < 4) (hj' : j' < 4)
    (hij : ¬(i = i' ∧ j = j')) :
    slot p r i j x s = slot p r' i' j' x' s' ↔
      r ≠ p ∧ r' ≠ p ∧ x = x' ∧
        xor s (decide (r = (p + 1) % 3)) = xor s' (decide (r' = (p + 1) % 3)) := by
  unfold slot
  split_ifs with h1 h2 h2
  · simp only [h1, h2, ne_eq, not_true_eq_false, false_and, iff_false]; omega
  · simp only [h1, ne_eq, not_true_eq_false, false_and, iff_false]; omega
  · simp only [h2, ne_eq, not_true_eq_false, false_and, and_false, iff_false]; omega
  · have e : ∀ a b : ℕ, 4 * a + 2 = 4 * b + 2 ↔ a = b := fun a b => by omega
    have e' : ∀ a b : Bool, a.toNat = b.toNat ↔ a = b := by decide
    rw [e, Nat.pair_eq_pair, Nat.pair_eq_pair, e']
    simp only [ne_eq, h1, h2, not_false_eq_true, true_and]

theorem dist_tupN {i j x r i' j' x' r' : ℕ} {s s' : Bool} (hj : j < 4) (hj' : j' < 4)
    (hr : r < 3) (hr' : r' < 3) (hij : ¬(i = i' ∧ j = j')) (hrr : x = x' → r ≠ r') :
    Problem.dist (tupN i j x s r) (tupN i' j' x' s' r') +
      (if i = i' then 1 else 0) + (if x = x' ∧ s ≠ s' then 1 else 0) = 5 := by
  unfold Problem.dist hammingDist
  rw [Finset.card_filter, Fin.sum_univ_five]
  simp only [tupN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, ne_eq]
  simp only [Matrix.tail_cons, Matrix.head_cons, slot_eq_iff hj hj' hij]
  have h0 : ¬ 4 * (4 * i + j + 1) = 4 * (4 * i' + j' + 1) := by omega
  have h1 : (4 * i + 1 = 4 * i' + 1) ↔ i = i' := by omega
  simp only [h0, h1, not_false_eq_true, ite_true]
  by_cases hx : x = x'
  · subst hx
    have := hrr rfl
    interval_cases r <;> interval_cases r' <;> cases s <;> cases s' <;> simp_all <;>
      split_ifs <;> simp_all
  · simp [hx]
    split_ifs <;> simp

theorem dist_dummy_tupN (i j x r : ℕ) (s : Bool) : Problem.dist dummy (tupN i j x s r) = 5 := by
  unfold Problem.dist hammingDist
  rw [Finset.card_filter, Fin.sum_univ_five]
  simp only [dummy, tupN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, ne_eq, Matrix.tail_cons, Matrix.head_cons]
  have hs : ∀ p, slot p r i j x s ≠ 0 := fun p => by unfold slot; split_ifs <;> omega
  simp only [Ne.symm (hs 0), Ne.symm (hs 1), Ne.symm (hs 2), not_false_eq_true, ite_true]
  have h0 : ¬ (0 = 4 * (4 * i + j + 1)) := by omega
  have h1 : ¬ (0 = 4 * i + 1) := by omega
  simp only [h0, h1, not_false_eq_true, ite_true]

theorem tupN_zero (i j x r : ℕ) (s : Bool) : tupN i j x s r 0 = 4 * (4 * i + j + 1) := rfl

/-! ### Structure of the occurrences -/

theorem pairwise_zipIdx {α : Type*} (l : List α) (n : ℕ) :
    l.zipIdx n |>.Pairwise fun a b => a.2 < b.2 := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    rw [List.zipIdx_cons, List.pairwise_cons]
    refine ⟨fun b hb => ?_, ih (n + 1)⟩
    obtain ⟨h, -⟩ := List.mem_zipIdx (x := b.1) (i := b.2) hb
    simp only
    omega

theorem mem_zipIdx_fst {α : Type*} {l : List α} {c : α × ℕ} (h : c ∈ l.zipIdx) :
    c.1 ∈ l ∧ c.2 < l.length := by
  obtain ⟨h0, h1, h2⟩ := List.mem_zipIdx (x := c.1) (i := c.2) h
  refine ⟨?_, by omega⟩
  rw [h2]
  exact List.getElem_mem _

/-- The key `4 i + j` of the occurrences increases along the list. -/
theorem pairwise_key {ψ : CNF ℕ} (hw : ∀ c ∈ ψ, c.length ≤ 4) :
    (occurrences ψ).Pairwise fun o o' => 4 * o.clause + o.pos < 4 * o'.clause + o'.pos := by
  unfold occurrences
  rw [List.pairwise_flatMap]
  refine ⟨fun c _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact (pairwise_zipIdx c.1 0).imp fun h => by simp only; omega
  · refine (pairwise_zipIdx ψ 0).imp_of_mem fun {c c'} hc _ h x hx y hy => ?_
    simp only [List.mem_map] at hx hy
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨l', hl', rfl⟩ := hy
    have := (mem_zipIdx_fst hl).2
    have := hw _ (mem_zipIdx_fst hc).1
    simp only
    omega

theorem nodup_occurrences {ψ : CNF ℕ} (hw : ∀ c ∈ ψ, c.length ≤ 4) : (occurrences ψ).Nodup :=
  (pairwise_key hw).imp fun h he => by subst he; omega

theorem pos_lt_of_mem {ψ : CNF ℕ} (hw : ∀ c ∈ ψ, c.length ≤ 3) {o : Occurrence ℕ}
    (ho : o ∈ occurrences ψ) : o.pos < 3 := by
  obtain ⟨h1, h2, -⟩ := mem_occurrences.1 ho
  have := hw _ (List.getElem_mem h1)
  omega

theorem occ_ext {ψ : CNF ℕ} {o o' : Occurrence ℕ} (ho : o ∈ occurrences ψ)
    (ho' : o' ∈ occurrences ψ) (hc : o.clause = o'.clause) (hp : o.pos = o'.pos) : o = o' := by
  obtain ⟨i, j, l⟩ := o
  obtain ⟨i', j', l'⟩ := o'
  simp only at hc hp
  subst hc hp
  obtain ⟨h1, h2, hl⟩ := mem_occurrences.1 ho
  obtain ⟨h1', h2', hl'⟩ := mem_occurrences.1 ho'
  simp only at hl hl'
  rw [hl, hl']

/-! ### Ranks -/

section rank

variable {ψ : CNF ℕ}

/-- The occurrences counted by the rank of `o`. -/
def rankSet (ψ : CNF ℕ) (o : Occurrence ℕ) : Finset (Occurrence ℕ) :=
  (occurrences ψ).toFinset.filter fun o' => (decide (o'.lit.1 = o.lit.1) && before o' o) = true

theorem rank_eq_card (hnd : (occurrences ψ).Nodup) (o : Occurrence ℕ) :
    rank ψ o = (rankSet ψ o).card := by
  rw [rank, rankSet, ← List.toFinset_filter, List.toFinset_card_of_nodup (hnd.filter _)]

theorem count_vars_eq_card (hnd : (occurrences ψ).Nodup) (x : ℕ) :
    ψ.vars.count x = ((occurrences ψ).toFinset.filter fun o' => o'.lit.1 = x).card := by
  rw [← map_occurrences, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  have : ((occurrences ψ).toFinset.filter fun o' => o'.lit.1 = x) =
      ((occurrences ψ).filter ((fun y => y == x) ∘ fun o : Occurrence ℕ => o.lit.1)).toFinset := by
    rw [List.toFinset_filter]
    ext o
    simp
  rw [this, List.toFinset_card_of_nodup (hnd.filter _)]

theorem before_irrefl (o : Occurrence ℕ) : before o o = false := by
  simp [before]

theorem before_trans {a b c : Occurrence ℕ} (h1 : before a b = true) (h2 : before b c = true) :
    before a c = true := by
  simp only [before, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at *
  omega

theorem rank_lt_three (hnd : (occurrences ψ).Nodup) (hv : ∀ v, ψ.vars.count v ≤ 3)
    {o : Occurrence ℕ} (ho : o ∈ occurrences ψ) : rank ψ o < 3 := by
  rw [rank_eq_card hnd]
  have hsub : insert o (rankSet ψ o) ⊆
      ((occurrences ψ).toFinset.filter fun o' => o'.lit.1 = o.lit.1) := by
    intro o' h
    rcases Finset.mem_insert.1 h with rfl | h
    · simpa using ho
    · simp only [rankSet, Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa using ⟨List.mem_toFinset.1 h.1, h.2.1⟩
  have hno : o ∉ rankSet ψ o := by simp [rankSet, before_irrefl]
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hno, ← count_vars_eq_card hnd] at this
  have := hv o.lit.1
  omega

theorem rank_lt_rank (hnd : (occurrences ψ).Nodup) {o o' : Occurrence ℕ}
    (ho' : o' ∈ occurrences ψ) (hx : o'.lit.1 = o.lit.1) (hb : before o' o = true) :
    rank ψ o' < rank ψ o := by
  rw [rank_eq_card hnd, rank_eq_card hnd]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨o', ?_, ?_⟩
    · simp [rankSet, ho', hx, hb]
    · simp [rankSet, before_irrefl]
  · intro a ha
    simp only [rankSet, Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at ha ⊢
    exact ⟨ha.1, ha.2.1.trans hx, before_trans ha.2.2 hb⟩

theorem rank_ne (hnd : (occurrences ψ).Nodup) {o o' : Occurrence ℕ} (ho : o ∈ occurrences ψ)
    (ho' : o' ∈ occurrences ψ) (hne : o ≠ o') (hx : o.lit.1 = o'.lit.1) :
    rank ψ o ≠ rank ψ o' := by
  by_cases h : before o' o = true
  · exact (rank_lt_rank hnd ho' hx.symm h).ne'
  · have h' : before o o' = true := by
      simp only [before, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, not_or,
        not_and] at h ⊢
      by_contra hc
      push Not at hc
      exact hne (occ_ext ho ho' (by omega) (by omega))
    exact (rank_lt_rank hnd ho hx h').ne

end rank

/-! ### Formulas satisfying the hypotheses -/

/-- The properties of `removeTaut φ` for a 3SAT-3 formula `φ`. -/
structure Nice (ψ : CNF ℕ) : Prop where
  width : ∀ c ∈ ψ, c.length ≤ 3
  count : ∀ v, ψ.vars.count v ≤ 3
  taut : ∀ c ∈ ψ, isTaut c = false

theorem dummy_ne_tup (o : Occurrence ℕ) (r : ℕ) : dummy ≠ tup o r := by
  intro h
  have h0 := congrFun h 0
  simp only [tup, tupN_zero, dummy] at h0
  simp at h0

theorem mem_tupSet {ψ : CNF ℕ} {t : Problem.Tuple} :
    t ∈ tupSet ψ ↔ t = dummy ∨ ∃ o ∈ occurrences ψ, tup o (rank ψ o) = t := by
  simp [tupSet]

section nice

variable {ψ : CNF ℕ} (hψ : Nice ψ)
include hψ

theorem Nice.width4 : ∀ c ∈ ψ, c.length ≤ 4 := fun c hc => (hψ.width c hc).trans (by norm_num)

theorem Nice.nodup : (occurrences ψ).Nodup := nodup_occurrences hψ.width4

/-- The tuple of an occurrence in `ψ`. -/
abbrev tupR (ψ : CNF ℕ) (o : Occurrence ℕ) : Problem.Tuple := tup o (rank ψ o)

theorem Nice.dist_tup {o o' : Occurrence ℕ} (ho : o ∈ occurrences ψ) (ho' : o' ∈ occurrences ψ)
    (hne : o ≠ o') :
    Problem.dist (tupR ψ o) (tupR ψ o') = if o.Conflict o' then 4 else 5 := by
  have h := dist_tupN (s := o.lit.2) (s' := o'.lit.2) (x := o.lit.1) (x' := o'.lit.1)
    (r := rank ψ o) (r' := rank ψ o')
    (by have := pos_lt_of_mem hψ.width ho; omega) (by have := pos_lt_of_mem hψ.width ho'; omega)
    (rank_lt_three hψ.nodup hψ.count ho) (rank_lt_three hψ.nodup hψ.count ho')
    (fun hc => hne (occ_ext ho ho' hc.1 hc.2)) (rank_ne hψ.nodup ho ho' hne)
  -- no clause contains complementary literals
  have hnt : ¬(o.clause = o'.clause ∧ o.lit.1 = o'.lit.1 ∧ o.lit.2 ≠ o'.lit.2) := by
    rintro ⟨hc, hx, hs⟩
    obtain ⟨h1, h2, hl⟩ := mem_occurrences.1 ho
    obtain ⟨h1', h2', hl'⟩ := mem_occurrences.1 ho'
    have hcm := hψ.taut _ (List.getElem_mem h1)
    have hm : o.lit ∈ ψ[o.clause] := by rw [hl]; exact List.getElem_mem _
    have hm' : o'.lit ∈ ψ[o.clause] := by
      simp only [hc] at hm ⊢; rw [hl']; exact List.getElem_mem _
    simp only [isTaut, List.any_eq_false] at hcm
    simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and] at hcm
    exact hcm _ hm _ hm' hx hs
  have hpos : o.clause = o'.clause → o.pos ≠ o'.pos := fun hc hp => hne (occ_ext ho ho' hc hp)
  unfold tupR tup
  unfold Occurrence.Conflict
  by_cases hc : o.clause = o'.clause <;> by_cases hx : o.lit.1 = o'.lit.1 ∧ o.lit.2 ≠ o'.lit.2
  · exact absurd ⟨hc, hx⟩ hnt
  · rw [ite_eq_left hc, ite_eq_right hx] at h
    rw [ite_eq_left (Or.inl ⟨hc, hpos hc⟩)]; omega
  · rw [ite_eq_right hc, ite_eq_left hx] at h
    rw [ite_eq_left (Or.inr hx)]; omega
  · rw [ite_eq_right hc, ite_eq_right hx] at h
    rw [ite_eq_right (by tauto)]; omega

theorem Nice.tup_inj {o o' : Occurrence ℕ} (ho : o ∈ occurrences ψ) (ho' : o' ∈ occurrences ψ)
    (h : tupR ψ o = tupR ψ o') : o = o' := by
  have h0 := congrFun h 0
  simp only [tupR, tup, tupN_zero] at h0
  have := pos_lt_of_mem hψ.width ho
  have := pos_lt_of_mem hψ.width ho'
  exact occ_ext ho ho' (by omega) (by omega)

theorem Nice.card_tupSet : (tupSet ψ).card = (occurrences ψ).length + 1 := by
  rw [tupSet, List.toFinset_card_of_nodup]
  · simp
  · rw [List.nodup_cons]
    refine ⟨?_, hψ.nodup.map_on fun o ho o' ho' h => hψ.tup_inj ho ho' h⟩
    simp only [List.mem_map, not_exists, not_and]
    exact fun o _ h => dummy_ne_tup o _ h.symm

theorem Nice.good : Proof.Good (tupSet ψ) := by
  intro a ha b hb hab
  rw [mem_tupSet] at ha hb
  rcases ha with rfl | ⟨o, ho, rfl⟩ <;> rcases hb with rfl | ⟨o', ho', rfl⟩
  · exact absurd rfl hab
  · rw [tup, dist_dummy_tupN]; omega
  · rw [dist_comm, tup, dist_dummy_tupN]; omega
  · have hne : o ≠ o' := fun h => hab (by rw [h])
    rw [hψ.dist_tup ho ho' hne]
    split_ifs <;> omega

/-! ### Far sets and independent sets of Karp's graph -/

theorem Nice.exists_far_iff_exists_occ (m : ℕ) :
    (∃ T ⊆ tupSet ψ, T.card = m + 1 ∧ Far T) ↔
      ∃ O : Finset (Occurrence ℕ), (∀ o ∈ O, o ∈ occurrences ψ) ∧ O.card = m ∧
        ∀ o ∈ O, ∀ o' ∈ O, o ≠ o' → ¬ o.Conflict o' := by
  classical
  constructor
  · rintro ⟨T, hT, hTc, hF⟩
    let O := (occurrences ψ).toFinset.filter fun o => tupR ψ o ∈ T
    have hsub : T ⊆ insert dummy (O.image (tupR ψ)) := by
      intro t ht
      rcases (mem_tupSet).1 (hT ht) with rfl | ⟨o, ho, rfl⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨o, by simp [O, ho, ht], rfl⟩)
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_insert_le dummy (O.image (tupR ψ))
    have hc3 : (O.image (tupR ψ)).card ≤ O.card := Finset.card_image_le
    obtain ⟨O', hO', hO'c⟩ := Finset.exists_subset_card_eq (s := O) (n := m) (by omega)
    refine ⟨O', fun o ho => by
      have := hO' ho; simp only [O, Finset.mem_filter, List.mem_toFinset] at this; exact this.1, hO'c, fun o ho o' ho' hne hcf => ?_⟩
    have hoO := hO' ho
    have ho'O := hO' ho'
    simp only [O, Finset.mem_filter, List.mem_toFinset] at hoO ho'O
    have hd := hF _ hoO.2 _ ho'O.2 (fun h => hne (hψ.tup_inj hoO.1 ho'O.1 h))
    rw [hψ.dist_tup hoO.1 ho'O.1 hne, ite_eq_left hcf] at hd
    omega
  · rintro ⟨O, hO, hOc, hOc'⟩
    refine ⟨insert dummy (O.image (tupR ψ)), ?_, ?_, ?_⟩
    · intro t ht
      rw [mem_tupSet]
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact Or.inl rfl
      · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 ht
        exact Or.inr ⟨o, hO o ho, rfl⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn, hOc]
      · exact fun o ho o' ho' h => hψ.tup_inj (hO o ho) (hO o' ho') h
      · simp only [Finset.mem_image, not_exists, not_and]
        exact fun o _ h => dummy_ne_tup o _ h.symm
    · intro a ha b hb hab
      rcases Finset.mem_insert.1 ha with rfl | ha <;> rcases Finset.mem_insert.1 hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 hb
        rw [tupR, tup, dist_dummy_tupN]
      · obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 ha
        rw [dist_comm, tupR, tup, dist_dummy_tupN]
      · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨o', ho', rfl⟩ := Finset.mem_image.1 hb
        have hne : o ≠ o' := fun h => hab (by rw [h])
        rw [hψ.dist_tup (hO o ho) (hO o' ho') hne, ite_eq_right (hOc' o ho o' ho' hne)]

end nice

theorem vertex_injOn {ψ : CNF ℕ} {o o' : Occurrence ℕ} (ho : o ∈ occurrences ψ)
    (ho' : o' ∈ occurrences ψ) (h : o.vertex = o'.vertex) : o = o' := by
  simp only [Occurrence.vertex, Nat.pair_eq_pair] at h
  exact occ_ext ho ho' h.1 h.2

theorem exists_occ_iff_mem_IndependentSet (ψ : CNF ℕ) :
    (∃ O : Finset (Occurrence ℕ), (∀ o ∈ O, o ∈ occurrences ψ) ∧ O.card = ψ.length ∧
        ∀ o ∈ O, ∀ o' ∈ O, o ≠ o' → ¬ o.Conflict o') ↔
      SAT.toIndependentSet ψ ∈ IndependentSet := by
  classical
  rw [mem_IndependentSet_iff]
  constructor
  · rintro ⟨O, hO, hOc, hOc'⟩
    refine ⟨O.image Occurrence.vertex, ?_, ⟨?_, ?_⟩⟩
    · intro v hv
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hv
      simp only [SAT.toIndependentSet, List.mem_map]
      exact ⟨o, hO o ho, rfl⟩
    · intro u hu v hv huv hadj
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
      obtain ⟨o', ho', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
      have hne : o ≠ o' := fun h => huv (by rw [h])
      exact hOc' o ho o' ho' hne ((SAT.adj_toIndependentSet_iff (hO o ho) (hO o' ho')).1 hadj)
    · rw [Finset.card_image_of_injOn (fun o ho o' ho' h => vertex_injOn (hO o ho) (hO o' ho') h),
        hOc]
      rfl
  · rintro ⟨V, hV, hVi⟩
    let O := (occurrences ψ).toFinset.filter fun o => o.vertex ∈ V
    have hOV : O.image Occurrence.vertex = V := by
      ext v
      simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, O]
      constructor
      · rintro ⟨o, ⟨-, h⟩, rfl⟩; exact h
      · intro hv
        have := hV v hv
        simp only [SAT.toIndependentSet, List.mem_map] at this
        obtain ⟨o, ho, rfl⟩ := this
        exact ⟨o, ⟨ho, hv⟩, rfl⟩
    have hOm : ∀ o ∈ O, o ∈ occurrences ψ := fun o ho => by simpa [O] using (Finset.mem_filter.1 ho).1
    refine ⟨O, hOm, ?_, ?_⟩
    · rw [← Finset.card_image_of_injOn (f := Occurrence.vertex)
        (fun o ho o' ho' h => vertex_injOn (hOm o ho) (hOm o' ho') h), hOV]
      exact hVi.card_eq
    · intro o ho o' ho' hne hc
      have hadj := (SAT.adj_toIndependentSet_iff (hOm o ho) (hOm o' ho')).2 hc
      have hvo : o.vertex ∈ V := (Finset.mem_filter.1 ho).2
      have hvo' : o'.vertex ∈ V := (Finset.mem_filter.1 ho').2
      exact hVi.isIndepSet (Finset.mem_coe.2 hvo) (Finset.mem_coe.2 hvo')
        (fun h => hne (vertex_injOn (hOm o ho) (hOm o' ho') h)) hadj

/-! ### Removing tautological clauses -/

theorem eval_of_isTaut {c : Clause ℕ} (h : isTaut c = true) (σ : ℕ → Bool) :
    c.eval σ = true := by
  simp only [isTaut, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨l, hl, l', hl', hx, hs⟩ := h
  rw [Clause.eval_eq_true_iff]
  by_cases hσ : σ l.1 = l.2
  · exact ⟨l, hl, hσ⟩
  · refine ⟨l', hl', ?_⟩
    rw [← hx]
    cases h1 : σ l.1 <;> cases h2 : l.2 <;> cases h3 : l'.2 <;> simp_all

theorem eval_removeTaut (φ : CNF ℕ) (σ : ℕ → Bool) :
    (removeTaut φ).eval σ = φ.eval σ := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  constructor
  · intro h c hc
    by_cases ht : isTaut c = true
    · exact eval_of_isTaut ht σ
    · exact h c (List.mem_filter.2 ⟨hc, by simpa using ht⟩)
  · intro h c hc
    exact h c (List.mem_filter.1 hc).1

theorem mem_SAT_removeTaut (φ : CNF ℕ) : removeTaut φ ∈ SAT ↔ φ ∈ SAT := by
  change (removeTaut φ).Satisfiable ↔ φ.Satisfiable
  simp only [CNF.Satisfiable, eval_removeTaut]

theorem nice_removeTaut {φ : CNF ℕ} (hw : ∀ c ∈ φ, c.length ≤ 3) (hv : ∀ v, φ.vars.count v ≤ 3) :
    Nice (removeTaut φ) where
  width c hc := hw c (List.mem_filter.1 hc).1
  count v := by
    refine le_trans ?_ (hv v)
    apply List.Sublist.count_le
    exact ((List.filter_sublist).flatten).map _
  taut c hc := by simpa using (List.mem_filter.1 hc).2

/-! ### Main equivalence -/

theorem Nice.isYes_iff {ψ : CNF ℕ} (hψ : Nice ψ) :
    Problem.IsYes ⟨tupSet ψ, thresh ψ⟩ ↔ ψ ∈ SAT := by
  have hne : (tupSet ψ).Nonempty := ⟨dummy, by simp [tupSet]⟩
  rw [← SAT.toIndependentSet_mem_iff, ← exists_occ_iff_mem_IndependentSet,
    ← hψ.exists_far_iff_exists_occ, exists_far_iff hne hψ.good (by omega), hψ.card_tupSet]
  simp only [Problem.IsYes, hne, true_and, thresh]
  omega

theorem mem_iff_reduce (φ : CNF ℕ) : φ ∈ ThreeSATThree ↔ Problem.IsYes (reduce φ) := by
  unfold reduce
  by_cases hs : ThreeSATThree.syntaxCheck φ = true
  · rw [ite_eq_left hs]
    obtain ⟨hw, hv⟩ := (ThreeSATThree.syntaxCheck_iff φ).1 hs
    rw [(nice_removeTaut hw hv).isYes_iff, mem_SAT_removeTaut]
    exact ⟨fun h => h.2.2, fun h => ⟨hw, hv, h⟩⟩
  · rw [ite_eq_right hs]
    simp only [Problem.IsYes, Finset.not_nonempty_empty, false_and, iff_false]
    rintro ⟨hw, hv, -⟩
    exact hs ((ThreeSATThree.syntaxCheck_iff φ).2 ⟨hw, hv⟩)

/-! ### The encoding of the output -/

theorem pairwise_tupList {ψ : CNF ℕ} (hψ : Nice ψ) : (tupList ψ).Pairwise (· < ·) := by
  unfold tupList
  rw [List.pairwise_cons, List.pairwise_map]
  refine ⟨?_, (pairwise_key hψ.width4).imp fun h => ?_⟩
  · intro l hl
    obtain ⟨o, -, rfl⟩ := List.mem_map.1 hl
    rw [row, List.cons_lt_cons_iff]
    left; omega
  · rw [row, row, List.cons_lt_cons_iff]
    left; omega

theorem sortedTuples_tupSet {ψ : CNF ℕ} (hψ : Nice ψ) :
    Spec.sortedTuples (tupSet ψ) = tupList ψ := by
  classical
  have hpw := pairwise_tupList hψ
  have hmap : (tupSet ψ).map Spec.tupleToListEmb = (tupList ψ).toFinset := by
    ext l
    simp only [Finset.mem_map, tupSet, List.mem_toFinset, List.mem_cons, List.mem_map, tupList,
      Spec.tupleToListEmb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases ht with rfl | ⟨o, ho, rfl⟩
      · left; rfl
      · right; exact ⟨o, ho, rfl⟩
    · rintro (rfl | ⟨o, ho, rfl⟩)
      · exact ⟨dummy, Or.inl rfl, rfl⟩
      · exact ⟨tup o (rank ψ o), Or.inr ⟨o, ho, rfl⟩, rfl⟩
  unfold Spec.sortedTuples
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
  · intro a b _ _ h1 h2; exact le_antisymm h1 h2
  · exact Finset.pairwise_sort _ _
  · exact hpw.imp le_of_lt
  · apply List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _)
      (hpw.imp ne_of_lt)
    rw [Finset.sort_toFinset, hmap]

theorem enc_reduce (φ : CNF ℕ) : Spec.enc (reduce φ) = Spec.encRaw (reduceRaw φ) := by
  rw [Spec.enc_apply]
  unfold reduce reduceRaw
  by_cases hs : ThreeSATThree.syntaxCheck φ = true
  · rw [ite_eq_left hs, ite_eq_left hs]
    obtain ⟨hw, hv⟩ := (ThreeSATThree.syntaxCheck_iff φ).1 hs
    simp only
    rw [sortedTuples_tupSet (nice_removeTaut hw hv)]
  · rw [ite_eq_right hs, ite_eq_right hs]
    simp [Spec.sortedTuples]

end Proof
