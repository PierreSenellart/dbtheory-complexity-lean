import Proof.UpCheck

/-!
# Upper bound, part 4: the numbers of an instance are bounded by its size
-/

namespace Problem.Up

/-- All numbers of an atom list: relation names and arguments. -/
def numsF (F : List RA) : List ℕ := F.flatMap fun a => a.1 :: a.2

/-- All numbers occurring in an instance. -/
def allNums (r : RawInst) : List ℕ :=
  qh r ++ numsF (qb r) ++ ch r ++ numsF (cb r) ++
    (posR r ++ negR r).flatMap fun e => e.2 ++ numsF e.1

noncomputable def sz (r : RawInst) : ℕ := Problem.size (instOf r)

variable {r : RawInst}

lemma adomR_subset_numsF {F : List RA} {v : ℕ} (h : v ∈ adomR F) : v ∈ numsF F := by
  simp only [adomR, numsF, List.mem_flatMap, List.mem_cons] at h ⊢
  obtain ⟨a, ha, hv⟩ := h
  exact ⟨a, ha, .inr hv⟩

lemma rel_mem_numsF {F : List RA} {a : RA} (h : a ∈ F) : a.1 ∈ numsF F := by
  simp only [numsF, List.mem_flatMap, List.mem_cons]
  exact ⟨a, h, .inl rfl⟩

lemma le_sum_map {α : Type} {l : List α} {f : α → ℕ} {a : α} (h : a ∈ l) :
    f a ≤ (l.map f).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem h)

lemma length_le_sum_bitLen (l : List ℕ) : l.length ≤ (l.map bitLen).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, bitLen]; omega

/-- Facts about the numbers of an atom list, bounded by the sum of the atom sizes. -/
lemma numsF_bound (F : List RA) :
    (∀ v ∈ numsF F, bitLen v ≤ ((F.map toAtom).map atomSize).sum) ∧
      (numsF F).length ≤ ((F.map toAtom).map atomSize).sum := by
  induction F with
  | nil => simp [numsF]
  | cons a F ih =>
    have hs : atomSize (toAtom a) = 1 + bitLen a.1 + (a.2.map bitLen).sum := rfl
    have hl := length_le_sum_bitLen a.2
    simp only [numsF, List.flatMap_cons, List.map_cons, List.sum_cons] at ih ⊢
    refine ⟨fun v hv => ?_, ?_⟩
    · rcases List.mem_append.1 hv with hv | hv
      · rcases List.mem_cons.1 hv with rfl | hv
        · omega
        · have := le_sum_map (f := bitLen) hv; omega
      · have := ih.1 v hv; omega
    · simp only [List.length_append, List.length_cons]
      have := ih.2
      omega

lemma exampleSize_eq (e : RawEx) :
    exampleSize (exOf e) = 1 + ((e.1.map toAtom).map atomSize).sum + (e.2.map bitLen).sum := rfl

lemma ex_bound (e : RawEx) :
    (∀ v ∈ e.2 ++ numsF e.1, bitLen v ≤ exampleSize (exOf e)) ∧
      (e.2 ++ numsF e.1).length ≤ exampleSize (exOf e) := by
  rw [exampleSize_eq]
  have h1 := numsF_bound e.1
  have h2 := length_le_sum_bitLen e.2
  refine ⟨fun v hv => ?_, by simp only [List.length_append]; omega⟩
  rcases List.mem_append.1 hv with hv | hv
  · have := le_sum_map (f := bitLen) hv; omega
  · have := h1.1 v hv; omega

lemma exs_bound (l : List RawEx) :
    (∀ v ∈ l.flatMap (fun e => e.2 ++ numsF e.1), bitLen v ≤ ((l.map exOf).map exampleSize).sum) ∧
      (l.flatMap fun e => e.2 ++ numsF e.1).length ≤ ((l.map exOf).map exampleSize).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have he := ex_bound e
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, List.length_append] at ih ⊢
    refine ⟨fun v hv => ?_, by simp only [List.length_append] at he; omega⟩
    rcases List.mem_append.1 hv with hv | hv
    · have := he.1 v hv; omega
    · have := ih.1 v hv; omega

lemma cqSize_eq (t : List ℕ) (F : List RA) :
    cqSize ⟨t, F.map toAtom⟩ = 1 + (t.map bitLen).sum + ((F.map toAtom).map atomSize).sum := rfl

lemma size_eq (r : RawInst) :
    sz r = cqSize ⟨qh r, (qb r).map toAtom⟩ + (((posR r).map exOf).map exampleSize).sum +
      (((negR r).map exOf).map exampleSize).sum + cqSize ⟨ch r, (cb r).map toAtom⟩ := rfl

theorem allNums_bound :
    (∀ v ∈ allNums r, bitLen v ≤ sz r) ∧ (allNums r).length ≤ sz r := by
  have hq := numsF_bound (qb r)
  have hc := numsF_bound (cb r)
  have hqh := length_le_sum_bitLen (qh r)
  have hch := length_le_sum_bitLen (ch r)
  have hp := exs_bound (posR r ++ negR r)
  simp only [List.map_append, List.sum_append] at hp
  rw [size_eq, cqSize_eq, cqSize_eq]
  refine ⟨fun v hv => ?_, ?_⟩
  · simp only [allNums, List.mem_append] at hv
    rcases hv with ((((hv | hv) | hv) | hv) | hv)
    · have := le_sum_map (f := bitLen) hv; omega
    · have := hq.1 v hv; omega
    · have := le_sum_map (f := bitLen) hv; omega
    · have := hc.1 v hv; omega
    · have := hp.1 v hv; omega
  · simp only [allNums, List.length_append]
    omega

lemma lt_two_pow_of_bitLen_le {v S : ℕ} (h : bitLen v ≤ S) : v < 2 ^ S :=
  lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) v)
    (Nat.pow_le_pow_right (by norm_num) h)

lemma size_le_of_bitLen_le {v S : ℕ} (h : bitLen v ≤ S) : v.size ≤ S :=
  (Spec.size_le_bitLen v).trans h

/-! ### Membership in `allNums` -/

lemma qh_sub {v : ℕ} (h : v ∈ qh r) : v ∈ allNums r := by
  simp only [allNums, List.mem_append]; tauto

lemma ch_sub {v : ℕ} (h : v ∈ ch r) : v ∈ allNums r := by
  simp only [allNums, List.mem_append]; tauto

lemma qb_sub {v : ℕ} (h : v ∈ numsF (qb r)) : v ∈ allNums r := by
  simp only [allNums, List.mem_append]; tauto

lemma cb_sub {v : ℕ} (h : v ∈ numsF (cb r)) : v ∈ allNums r := by
  simp only [allNums, List.mem_append]; tauto

lemma ex_sub {e : RawEx} (he : e ∈ posR r ++ negR r) {v : ℕ} (h : v ∈ e.2 ++ numsF e.1) :
    v ∈ allNums r := by
  simp only [allNums, List.mem_append]
  exact .inr (List.mem_flatMap.2 ⟨e, he, h⟩)

end Problem.Up
