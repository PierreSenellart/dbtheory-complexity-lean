import Problem

/-!
# Rankings of `{0, 1}` rows against an all-zero row

The key observation of Lemma 14 of the paper: zero rows are tied with each other under the three
ranking functions, and every non-zero row comes strictly after every zero row. Hence the
position of a zero row placed last is one plus the number of zero rows before it.
-/

namespace Red

open Problem

/-- A Boolean as the rational `0` or `1`. -/
def toQ (b : Bool) : ℚ := if b then 1 else 0

lemma toQ_nonneg (b : Bool) : 0 ≤ toQ b := by cases b <;> simp [toQ]

lemma maximum_map_toQ : ∀ (l : List Bool), l ≠ [] →
    (l.map toQ).maximum = ((toQ (l.any id) : ℚ) : WithBot ℚ)
  | [], h => absurd rfl h
  | [b], _ => by simp
  | b :: c :: l, _ => by
    rw [List.map_cons, List.maximum_cons, maximum_map_toQ (c :: l) (by simp)]
    cases b <;> cases h : (c :: l).any id <;>
      simp_all [toQ]

lemma sum_map_toQ_pos_iff (l : List Bool) : 0 < (l.map toQ).sum ↔ l.any id = true := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have h := List.sum_nonneg (l := l.map toQ) (by
      intro x hx; obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx; exact toQ_nonneg b)
    cases b
    · simpa [toQ] using ih
    · simp only [List.map_cons, List.sum_cons, toQ, ite_true, List.any_cons, id, Bool.true_or,
        iff_true]
      linarith

lemma sum_map_toQ_nonneg (l : List Bool) : 0 ≤ (l.map toQ).sum :=
  List.sum_nonneg (by intro x hx; obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx; exact toQ_nonneg b)

lemma sum_map_replicate_false (N : ℕ) : ((List.replicate N false).map toQ).sum = 0 := by
  simp [toQ]

lemma lex_zero_left : ∀ (l : List Bool),
    List.Lex (· < ·) ((List.replicate l.length false).map toQ) (l.map toQ) ↔ l.any id = true
  | [] => by simp
  | b :: l => by
    have ih := lex_zero_left l
    cases b
    · simp only [List.length_cons, List.replicate_succ, List.map_cons, List.any_cons, id,
        Bool.false_or]
      rw [List.lex_cons_iff, ih]
    · simp only [List.length_cons, List.replicate_succ, List.map_cons, List.any_cons, id,
        Bool.true_or, iff_true]
      exact List.Lex.rel (by simp [toQ])

lemma not_lex_zero_right : ∀ (l : List Bool),
    ¬ List.Lex (· < ·) (l.map toQ) ((List.replicate l.length false).map toQ)
  | [] => by simp
  | b :: l => by
    have ih := not_lex_zero_right l
    cases b
    · simp only [List.length_cons, List.replicate_succ, List.map_cons]
      rw [List.lex_cons_iff]; exact ih
    · simp only [List.length_cons, List.replicate_succ, List.map_cons]
      rw [List.cons_lex_cons_iff]
      simp [toQ]

/-- A zero row comes strictly before a row exactly when that row is non-zero. -/
lemma sb_zero_left (r : RankingFunction) (l : List Bool) :
    r.strictlyBefore ((List.replicate l.length false).map toQ) (l.map toQ) = l.any id := by
  cases r with
  | maxAsc =>
    simp only [RankingFunction.strictlyBefore]
    rcases eq_or_ne l [] with rfl | hl
    · simp
    · rw [maximum_map_toQ l hl, maximum_map_toQ _ (by simpa using hl)]
      cases h : l.any id <;> simp [toQ]
  | sum =>
    simp only [RankingFunction.strictlyBefore, sum_map_replicate_false]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact sum_map_toQ_pos_iff l
  | lex =>
    simp only [RankingFunction.strictlyBefore]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact lex_zero_left l

/-- No row comes strictly before a zero row. -/
lemma sb_zero_right (r : RankingFunction) (l : List Bool) :
    r.strictlyBefore (l.map toQ) ((List.replicate l.length false).map toQ) = false := by
  cases r with
  | maxAsc =>
    simp only [RankingFunction.strictlyBefore]
    rcases eq_or_ne l [] with rfl | hl
    · simp
    · rw [maximum_map_toQ l hl, maximum_map_toQ _ (by simpa using hl)]
      cases h : l.any id <;> simp [toQ]
  | sum =>
    simp only [RankingFunction.strictlyBefore, sum_map_replicate_false]
    simpa using sum_map_toQ_nonneg l
  | lex =>
    simp only [RankingFunction.strictlyBefore]
    simpa using not_lex_zero_right l

lemma countP_range_getD {α : Type*} (p : α → Bool) (l : List α) (d : α) :
    ((List.range l.length).filter (fun i => p (l.getD i d))).length = l.countP p := by
  have : (List.range l.length).map (fun i => l.getD i d) = l := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [List.getElem?_eq_getElem h2]
  rw [← List.countP_eq_length_filter]
  conv_rhs => rw [← this]
  rw [List.countP_map]
  rfl

/-- **The position of a final zero row** is one plus the number of zero rows before it. -/
lemma ranking_last (r : RankingFunction) (Ls : List (List Bool)) (N : ℕ)
    (hlen : ∀ l ∈ Ls, l.length = N) :
    ranking r ((Ls ++ [List.replicate N false]).map (fun l => l.map toQ)) Ls.length =
      Ls.countP (fun l => !l.any id) + 1 := by
  unfold ranking
  congr 1
  simp only [List.length_map, List.length_append, List.length_singleton]
  rw [List.range_succ, List.filter_append]
  have eL : ((Ls ++ [List.replicate N false]).map (fun l => l.map toQ)).getD Ls.length [] =
      (List.replicate N false).map toQ := by
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  have hzz : r.strictlyBefore ((List.replicate N false).map toQ)
      ((List.replicate N false).map toQ) = false := by
    have h := sb_zero_left r (List.replicate N false)
    rw [List.length_replicate] at h
    rw [h]; simp [List.any_replicate]
  have hlast : precedes r ((Ls ++ [List.replicate N false]).map (fun l => l.map toQ))
      Ls.length Ls.length = false := by
    simp only [precedes, eL, hzz]; simp
  rw [List.filter_singleton, hlast]
  simp only [Bool.cond_false, List.append_nil]
  rw [← countP_range_getD (fun l => !l.any id) Ls []]
  congr 1
  apply List.filter_congr
  intro i hi
  rw [List.mem_range] at hi
  have hl := hlen _ (List.getElem_mem hi)
  have e1 : ((Ls ++ [List.replicate N false]).map (fun l => l.map toQ)).getD i [] =
      Ls[i].map toQ := by
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    rw [List.getElem_map, List.getElem_append_left hi]
  have e2 : ((Ls ++ [List.replicate N false]).map (fun l => l.map toQ)).getD Ls.length [] =
      (List.replicate Ls[i].length false).map toQ := by
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp [hl]
  simp only [precedes, e1, e2, sb_zero_right, sb_zero_left, List.getD_eq_getElem _ _ hi, hi,
    decide_true]
  simp

end Red
