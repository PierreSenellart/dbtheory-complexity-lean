import Mathlib

/-!
# Segments of a list, by counting their starts
-/

namespace Mem

variable {α β : Type}

/-- Prefix counts. -/
def pc (S : α → Bool) (L : List α) (p : ℕ) : ℕ := (L.take (p + 1)).countP S

theorem pc_mono (S : α → Bool) (L : List α) {p q : ℕ} (h : p ≤ q) : pc S L p ≤ pc S L q := by
  unfold pc
  apply List.Sublist.countP_le
  exact (List.take_sublist_take_left (by omega))

theorem pc_succ (S : α → Bool) (L : List α) {p : ℕ} (hp : p + 1 < L.length) :
    pc S L (p + 1) = pc S L p + if S (L[p + 1]) then 1 else 0 := by
  unfold pc
  rw [List.take_succ, List.getElem?_eq_getElem hp, List.countP_append]
  simp only [Option.toList_some, List.countP_singleton]

/-- Equal prefix counts mean no start strictly after the first position, up to the second. -/
theorem pc_eq_iff (S : α → Bool) (L : List α) {p q : ℕ} (hpq : p ≤ q) (hq : q < L.length) :
    pc S L p = pc S L q ↔ ∀ r (hr : r < L.length), p < r → r ≤ q → S L[r] = false := by
  have hsplit : L.take (q + 1) = L.take (p + 1) ++ (L.take (q + 1)).drop (p + 1) := by
    conv_lhs => rw [← List.take_append_drop (p + 1) (L.take (q + 1))]
    rw [List.take_take, min_eq_left (by omega)]
  have hq' : pc S L q = pc S L p + ((L.take (q + 1)).drop (p + 1)).countP S := by
    unfold pc; conv_lhs => rw [hsplit]
    rw [List.countP_append]
  rw [hq']
  constructor
  · intro h r hr h1 h2
    have h0 : ((L.take (q + 1)).drop (p + 1)).countP S = 0 := by omega
    rw [List.countP_eq_zero] at h0
    have hmem : L[r] ∈ (L.take (q + 1)).drop (p + 1) := by
      rw [List.mem_iff_getElem]
      refine ⟨r - (p + 1), by simp; omega, ?_⟩
      simp only [List.getElem_drop, List.getElem_take]
      congr 1; omega
    simpa using h0 _ hmem
  · intro h
    suffices ((L.take (q + 1)).drop (p + 1)).countP S = 0 by omega
    rw [List.countP_eq_zero]
    intro a ha
    rw [List.mem_iff_getElem] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    simp only [List.length_drop, List.length_take] at hi
    simp only [List.getElem_drop, List.getElem_take]
    have := h (p + 1 + i) (by omega) (by omega) (by omega)
    simpa using this

/-- A list cut into segments, each starting with a start element (`S`) and containing no other
start, with an identifier constant on each segment and distinct between segments. -/
structure Segs (segs : List (List α)) (S : α → Bool) (sid : α → β) : Prop where
  start : ∀ s ∈ segs, ∃ a rest, s = a :: rest ∧ S a = true ∧ ∀ e ∈ rest, S e = false
  const : ∀ s ∈ segs, ∀ e ∈ s, ∀ e' ∈ s, sid e = sid e'
  nodup : (segs.map fun s => s.head?.map sid).Pairwise (· ≠ ·)

/-- The identifier of a position is determined by the prefix count, and conversely. -/
theorem segs_pc {segs : List (List α)} {S : α → Bool} {sid : α → β}
    (h : Segs segs S sid) :
    ∀ (p : ℕ) (hp : p < segs.flatten.length), ∃ (k : ℕ) (hk : k < segs.length),
      pc S segs.flatten p = k + 1 ∧ (segs[k]).head?.map sid = some (sid segs.flatten[p]) := by
  induction segs with
  | nil => intro p hp; simp at hp
  | cons s segs ih =>
    intro p hp
    obtain ⟨a, rest, rfl, ha, hrest⟩ := h.start _ (List.mem_cons_self ..)
    have h' : Segs segs S sid := ⟨fun s hs => h.start s (List.mem_cons_of_mem _ hs),
      fun s hs => h.const s (List.mem_cons_of_mem _ hs),
      (List.pairwise_cons.mp (List.map_cons ▸ h.nodup)).2⟩
    simp only [List.flatten_cons] at hp ⊢
    rcases Nat.lt_or_ge p (rest.length + 1) with hlt | hge
    · refine ⟨0, by simp, ?_, ?_⟩
      · unfold pc
        rw [List.take_append_of_le_length (by simp; omega)]
        cases p with
        | zero => simp [ha]
        | succ p =>
          rw [List.take_succ_cons, List.countP_cons, if_pos ha]
          have : (rest.take (p + 1)).countP S = 0 := by
            rw [List.countP_eq_zero]
            intro e he
            simpa using hrest e (List.mem_of_mem_take he)
          simp [this]
      · simp only [List.getElem_append_left (show p < (a :: rest).length by simpa using hlt),
          List.getElem_cons_zero, List.head?_cons, Option.map_some, Option.some.injEq]
        exact h.const _ (List.mem_cons_self ..) _ (List.mem_cons_self ..) _ (List.getElem_mem _)
    · obtain ⟨k, hk, h1, h2⟩ := ih h' (p - (rest.length + 1)) (by simp at hp ⊢; omega)
      refine ⟨k + 1, by simp; omega, ?_, ?_⟩
      · unfold pc at h1 ⊢
        rw [show p + 1 = (a :: rest).length + (p - (rest.length + 1) + 1) by simp; omega,
          List.take_length_add_append]
        rw [List.countP_append, h1]
        have : (a :: rest).countP S = 1 := by
          rw [List.countP_cons, if_pos ha]
          have : rest.countP S = 0 := by
            rw [List.countP_eq_zero]; intro e he; simpa using hrest e he
          simp [this]
        omega
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_cons, List.getElem_cons_succ] at h2 ⊢
        convert h2 using 3

/-- Two positions are in the same segment iff their prefix counts agree. -/
theorem segs_sid_iff {segs : List (List α)} {S : α → Bool} {sid : α → β}
    (h : Segs segs S sid) {p q : ℕ} (hp : p < segs.flatten.length) (hq : q < segs.flatten.length) :
    sid segs.flatten[p] = sid segs.flatten[q] ↔ pc S segs.flatten p = pc S segs.flatten q := by
  obtain ⟨k, hk, h1, h2⟩ := segs_pc h p hp
  obtain ⟨k', hk', h1', h2'⟩ := segs_pc h q hq
  rw [h1, h1']
  constructor
  · intro he
    by_contra hne
    have hne' : k ≠ k' := by omega
    have hpw := h.nodup
    rw [List.pairwise_iff_getElem] at hpw
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
    · exact hpw k k' (by simpa using hk) (by simpa using hk') hlt (by simp [h2, h2', he])
    · exact hpw k' k (by simpa using hk') (by simpa using hk) hlt (by simp [h2, h2', he])
  · intro he
    have : k = k' := by omega
    subst this
    rw [h2] at h2'
    exact Option.some_injective _ h2'

end Mem
