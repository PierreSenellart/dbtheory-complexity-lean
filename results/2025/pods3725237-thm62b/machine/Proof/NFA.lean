import Problem

/-!
# ε-free NFA combinators on `Problem.NFAData`, with their languages
-/

namespace Red

open Problem

variable {p : ℕ}

/-- Paths in the transition graph of an NFA. -/
inductive Run (p : ℕ) (M : NFAData) : ℕ → List (Fin p) → ℕ → Prop
  | nil (s : ℕ) : Run p M s [] s
  | cons {s u t : ℕ} {a : Fin p} {w : List (Fin p)} :
      (s, a.val, u) ∈ M.trans → Run p M u w t → Run p M s (a :: w) t

theorem Run.nil_iff {M : NFAData} {s t : ℕ} : Run p M s [] t ↔ s = t := by
  constructor
  · rintro ⟨⟩; rfl
  · rintro rfl; exact .nil _

theorem Run.cons_iff {M : NFAData} {s t : ℕ} {a : Fin p} {w : List (Fin p)} :
    Run p M s (a :: w) t ↔ ∃ u, (s, a.val, u) ∈ M.trans ∧ Run p M u w t := by
  constructor
  · rintro (_ | ⟨h1, h2⟩); exact ⟨_, h1, h2⟩
  · rintro ⟨u, h1, h2⟩; exact .cons h1 h2

theorem Run.append_iff {M : NFAData} {s t : ℕ} {w1 w2 : List (Fin p)} :
    Run p M s (w1 ++ w2) t ↔ ∃ m, Run p M s w1 m ∧ Run p M m w2 t := by
  induction w1 generalizing s with
  | nil => simp [Run.nil_iff]
  | cons a w1 ih =>
    simp only [List.cons_append, Run.cons_iff, ih]
    constructor
    · rintro ⟨u, h1, m, h2, h3⟩; exact ⟨m, ⟨u, h1, h2⟩, h3⟩
    · rintro ⟨m, ⟨u, h1, h2⟩, h3⟩; exact ⟨u, h1, m, h2, h3⟩

theorem Run.append {M : NFAData} {s m t : ℕ} {w1 w2 : List (Fin p)}
    (h1 : Run p M s w1 m) (h2 : Run p M m w2 t) : Run p M s (w1 ++ w2) t :=
  Run.append_iff.2 ⟨m, h1, h2⟩

/-- Transport of runs along a map of states that sends transitions to transitions. -/
theorem Run.map {M M' : NFAData} (f : ℕ → ℕ)
    (hf : ∀ s a t, (s, a, t) ∈ M.trans → (f s, a, f t) ∈ M'.trans)
    {s t : ℕ} {w : List (Fin p)} (h : Run p M s w t) : Run p M' (f s) w (f t) := by
  induction h with
  | nil s => exact .nil _
  | cons h1 _ ih => exact .cons (hf _ _ _ h1) ih

theorem mem_evalFrom_iff (M : NFAData) (S : Set ℕ) (w : List (Fin p)) (t : ℕ) :
    t ∈ (M.toNFA p).evalFrom S w ↔ ∃ s ∈ S, Run p M s w t := by
  induction w generalizing S with
  | nil =>
    simp only [NFA.evalFrom_nil, Run.nil_iff]
    constructor
    · intro h; exact ⟨t, h, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact hs
  | cons a w ih =>
    rw [NFA.evalFrom_cons, ih]
    simp only [NFA.mem_stepSet, Run.cons_iff]
    constructor
    · rintro ⟨u, ⟨s, hs, hu⟩, hr⟩; exact ⟨s, hs, u, hu, hr⟩
    · rintro ⟨s, hs, u, hu, hr⟩; exact ⟨u, ⟨s, hs, hu⟩, hr⟩

/-- Membership in the language of an NFA, through paths. -/
theorem mem_lang_iff {M : NFAData} {w : List (Fin p)} :
    w ∈ M.lang p ↔ ∃ s ∈ M.init, ∃ t ∈ M.final, Run p M s w t := by
  unfold NFAData.lang
  rw [NFA.mem_accepts]
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨s, hs, hr⟩ := (mem_evalFrom_iff M _ w t).1 h
    exact ⟨s, hs, t, ht, hr⟩
  · rintro ⟨s, hs, t, ht, hr⟩
    exact ⟨t, ht, (mem_evalFrom_iff M _ w t).2 ⟨s, hs, hr⟩⟩

/-! ### Combinators -/

/-- Tag a state with a component number. -/
def tg (i s : ℕ) : ℕ := Nat.pair i s

theorem tg_inj {i s j t : ℕ} : tg i s = tg j t ↔ i = j ∧ s = t := Nat.pair_eq_pair

/-- Tagging of transitions. -/
def tagTrans (i : ℕ) (l : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  l.map fun t => (tg i t.1, t.2.1, tg i t.2.2)

/-- Tagging of state lists. -/
def tagStates (i : ℕ) (l : List ℕ) : List ℕ := l.map fun s => tg i s

theorem mem_tagTrans {i : ℕ} {l : List (ℕ × ℕ × ℕ)} {x : ℕ × ℕ × ℕ} :
    x ∈ tagTrans i l ↔ ∃ s a t, (s, a, t) ∈ l ∧ x = (tg i s, a, tg i t) := by
  unfold tagTrans
  simp only [List.mem_map]
  constructor
  · rintro ⟨⟨s, a, t⟩, h, rfl⟩; exact ⟨s, a, t, h, rfl⟩
  · rintro ⟨s, a, t, h, rfl⟩; exact ⟨(s, a, t), h, rfl⟩

theorem mem_tagStates {i : ℕ} {l : List ℕ} {x : ℕ} :
    x ∈ tagStates i l ↔ ∃ s ∈ l, x = tg i s := by
  unfold tagStates
  simp only [List.mem_map]
  constructor
  · rintro ⟨s, h, rfl⟩; exact ⟨s, h, rfl⟩
  · rintro ⟨s, h, rfl⟩; exact ⟨s, h, rfl⟩

/-- Union of a list of NFAs: component `i` is tagged with `i`. -/
def unionList (Ms : List NFAData) : NFAData where
  trans := Ms.zipIdx.flatMap fun Mi => tagTrans Mi.2 Mi.1.trans
  init := Ms.zipIdx.flatMap fun Mi => tagStates Mi.2 Mi.1.init
  final := Ms.zipIdx.flatMap fun Mi => tagStates Mi.2 Mi.1.final

theorem mem_zipIdx_iff' {α : Type*} {l : List α} {x : α} {i : ℕ} :
    (x, i) ∈ l.zipIdx ↔ ∃ h : i < l.length, l[i] = x := by
  rw [List.mem_zipIdx_iff_getElem?]
  constructor
  · intro h
    have hi : i < l.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
    exact ⟨hi, by rw [List.getElem?_eq_getElem hi] at h; exact Option.some.inj h⟩
  · rintro ⟨hi, rfl⟩; exact List.getElem?_eq_getElem hi

theorem unionList_trans_mem {Ms : List NFAData} {x : ℕ × ℕ × ℕ} :
    x ∈ (unionList Ms).trans ↔ ∃ i, ∃ h : i < Ms.length, ∃ s a t,
      (s, a, t) ∈ Ms[i].trans ∧ x = (tg i s, a, tg i t) := by
  simp only [unionList, List.mem_flatMap, mem_tagTrans]
  constructor
  · rintro ⟨⟨M, i⟩, hMi, s, a, t, h, rfl⟩
    obtain ⟨hi, rfl⟩ := mem_zipIdx_iff'.1 hMi
    exact ⟨i, hi, s, a, t, h, rfl⟩
  · rintro ⟨i, hi, s, a, t, h, rfl⟩
    exact ⟨⟨Ms[i], i⟩, mem_zipIdx_iff'.2 ⟨hi, rfl⟩, s, a, t, h, rfl⟩

theorem unionList_states_mem {Ms : List NFAData} (f : NFAData → List ℕ) {x : ℕ} :
    x ∈ Ms.zipIdx.flatMap (fun Mi => tagStates Mi.2 (f Mi.1)) ↔
      ∃ i, ∃ h : i < Ms.length, ∃ s ∈ f Ms[i], x = tg i s := by
  simp only [List.mem_flatMap, mem_tagStates]
  constructor
  · rintro ⟨⟨M, i⟩, hMi, s, h, rfl⟩
    obtain ⟨hi, rfl⟩ := mem_zipIdx_iff'.1 hMi
    exact ⟨i, hi, s, h, rfl⟩
  · rintro ⟨i, hi, s, h, rfl⟩
    exact ⟨⟨Ms[i], i⟩, mem_zipIdx_iff'.2 ⟨hi, rfl⟩, s, h, rfl⟩

theorem run_unionList_inv {Ms : List NFAData} {i : ℕ} (hi : i < Ms.length) {s t : ℕ}
    {w : List (Fin p)} (h : Run p (unionList Ms) (tg i s) w t) :
    ∃ t', t = tg i t' ∧ Run p Ms[i] s w t' := by
  generalize hx : tg i s = x at h
  induction h generalizing s with
  | nil x => exact ⟨s, hx.symm, .nil _⟩
  | cons h1 _ ih =>
    obtain ⟨j, hj, s', a', t', hm, he⟩ := unionList_trans_mem.1 h1
    simp only [Prod.mk.injEq] at he
    obtain ⟨he1, rfl, rfl⟩ := he
    rw [← hx, tg_inj] at he1
    obtain ⟨rfl, rfl⟩ := he1
    obtain ⟨t'', rfl, hr⟩ := ih rfl
    exact ⟨t'', rfl, .cons hm hr⟩

theorem mem_unionList {Ms : List NFAData} {w : List (Fin p)} :
    w ∈ (unionList Ms).lang p ↔ ∃ M ∈ Ms, w ∈ M.lang p := by
  simp only [mem_lang_iff]
  constructor
  · rintro ⟨x, hx, y, hy, hr⟩
    obtain ⟨i, hi, s, hs, rfl⟩ := (unionList_states_mem NFAData.init).1 hx
    obtain ⟨j, hj, t, ht, rfl⟩ := (unionList_states_mem NFAData.final).1 hy
    obtain ⟨t', he, hr'⟩ := run_unionList_inv hi hr
    rw [tg_inj] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨_, List.getElem_mem hi, s, hs, _, ht, hr'⟩
  · rintro ⟨M, hM, s, hs, t, ht, hr⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hM
    refine ⟨tg i s, (unionList_states_mem NFAData.init).2 ⟨i, hi, s, hs, rfl⟩,
      tg i t, (unionList_states_mem NFAData.final).2 ⟨i, hi, t, ht, rfl⟩, ?_⟩
    exact Run.map (tg i) (fun s a t h => unionList_trans_mem.2 ⟨i, hi, s, a, t, h, rfl⟩) hr

/-- Binary union. -/
def union (M1 M2 : NFAData) : NFAData := unionList [M1, M2]

theorem mem_union {M1 M2 : NFAData} {w : List (Fin p)} :
    w ∈ (union M1 M2).lang p ↔ w ∈ M1.lang p ∨ w ∈ M2.lang p := by
  simp [union, mem_unionList]

/-- Concatenation. -/
def concat (M1 M2 : NFAData) : NFAData where
  trans := tagTrans 0 M1.trans ++ tagTrans 1 M2.trans ++
    (M1.trans.filter fun t => M1.final.contains t.2.2).flatMap
      fun t => M2.init.map fun i => (tg 0 t.1, t.2.1, tg 1 i)
  init := tagStates 0 M1.init ++
    tagStates 1 (M2.init.filter fun _ => M1.init.any (fun i => M1.final.contains i))
  final := tagStates 1 M2.final

theorem concat_trans_mem {M1 M2 : NFAData} {x : ℕ × ℕ × ℕ} :
    x ∈ (concat M1 M2).trans ↔
      (∃ s a t, (s, a, t) ∈ M1.trans ∧ x = (tg 0 s, a, tg 0 t)) ∨
      (∃ s a t, (s, a, t) ∈ M2.trans ∧ x = (tg 1 s, a, tg 1 t)) ∨
      (∃ s a t i, (s, a, t) ∈ M1.trans ∧ t ∈ M1.final ∧ i ∈ M2.init ∧
        x = (tg 0 s, a, tg 1 i)) := by
  simp only [concat, List.mem_append, mem_tagTrans, List.mem_flatMap, List.mem_filter,
    List.contains_iff_mem, List.mem_map, or_assoc]
  constructor
  · rintro (h | h | ⟨⟨s, a, t⟩, ⟨h1, h2⟩, i, hi, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨s, a, t, i, h1, by simpa using h2, hi, rfl⟩)
  · rintro (h | h | ⟨s, a, t, i, h1, h2, hi, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨⟨s, a, t⟩, ⟨h1, by simpa using h2⟩, i, hi, rfl⟩)

theorem run_concat_one {M1 M2 : NFAData} {s y : ℕ} {w : List (Fin p)}
    (h : Run p (concat M1 M2) (tg 1 s) w y) : ∃ t, y = tg 1 t ∧ Run p M2 s w t := by
  generalize hx : tg 1 s = x at h
  induction h generalizing s with
  | nil x => exact ⟨s, hx.symm, .nil _⟩
  | cons h1 _ ih =>
    rcases concat_trans_mem.1 h1 with ⟨s', a', t', hm, he⟩ | ⟨s', a', t', hm, he⟩ |
      ⟨s', a', t', i, hm, -, -, he⟩ <;>
    simp only [Prod.mk.injEq] at he <;> obtain ⟨he1, rfl, rfl⟩ := he <;>
    rw [← hx, tg_inj] at he1
    · omega
    · obtain ⟨-, rfl⟩ := he1
      obtain ⟨t'', rfl, hr⟩ := ih rfl
      exact ⟨t'', rfl, .cons hm hr⟩
    · omega

theorem run_concat_zero {M1 M2 : NFAData} {s t : ℕ} {w : List (Fin p)}
    (h : Run p (concat M1 M2) (tg 0 s) w (tg 1 t)) :
    ∃ w1 a w2 m f i, w = w1 ++ a :: w2 ∧ Run p M1 s w1 m ∧ (m, a.val, f) ∈ M1.trans ∧
      f ∈ M1.final ∧ i ∈ M2.init ∧ Run p M2 i w2 t := by
  generalize hx : tg 0 s = x at h
  generalize hy : tg 1 t = y at h
  induction h generalizing s with
  | nil x =>
    rw [← hx, tg_inj] at hy; omega
  | @cons x u y a w h1 h2 ih =>
    rcases concat_trans_mem.1 h1 with ⟨s', a', t', hm, he⟩ | ⟨s', a', t', hm, he⟩ |
      ⟨s', a', t', i, hm, hf, hi, he⟩ <;>
    simp only [Prod.mk.injEq] at he <;> obtain ⟨he1, rfl, rfl⟩ := he <;>
    rw [← hx, tg_inj] at he1
    · obtain ⟨-, rfl⟩ := he1
      obtain ⟨w1, b, w2, m, f, i, rfl, hr1, hb, hf, hi, hr2⟩ := ih rfl hy
      exact ⟨a :: w1, b, w2, m, f, i, rfl, .cons hm hr1, hb, hf, hi, hr2⟩
    · omega
    · obtain ⟨-, rfl⟩ := he1
      subst hy
      obtain ⟨t'', he, hr⟩ := run_concat_one h2
      rw [tg_inj] at he
      obtain ⟨-, rfl⟩ := he
      exact ⟨[], a, w, s, t', i, rfl, .nil _, hm, hf, hi, hr⟩

theorem mem_concat {M1 M2 : NFAData} {w : List (Fin p)} :
    w ∈ (concat M1 M2).lang p ↔ ∃ w1 w2, w1 ∈ M1.lang p ∧ w2 ∈ M2.lang p ∧ w = w1 ++ w2 := by
  simp only [mem_lang_iff]
  constructor
  · rintro ⟨x, hx, y, hy, hr⟩
    simp only [concat, mem_tagStates] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    simp only [concat, List.mem_append, mem_tagStates] at hx
    rcases hx with ⟨s, hs, rfl⟩ | hx
    · obtain ⟨w1, a, w2, m, f, i, rfl, hr1, ha, hf, hi, hr2⟩ := run_concat_zero hr
      exact ⟨w1 ++ [a], w2, ⟨s, hs, f, hf, Run.append hr1 (.cons ha (.nil _))⟩,
        ⟨i, hi, t, ht, hr2⟩, by simp⟩
    · obtain ⟨s, hs, rfl⟩ := hx
      rw [List.mem_filter] at hs
      obtain ⟨hs, hc⟩ := hs
      obtain ⟨t', he, hr'⟩ := run_concat_one hr
      rw [tg_inj] at he
      obtain ⟨-, rfl⟩ := he
      simp only [List.any_eq_true, List.contains_iff_mem] at hc
      obtain ⟨i0, hi0, hf0⟩ := hc
      exact ⟨[], w, ⟨i0, hi0, i0, by simpa using hf0, .nil _⟩, ⟨s, hs, _, ht, hr'⟩, rfl⟩
  · rintro ⟨w1, w2, ⟨s1, hs1, t1, ht1, hr1⟩, ⟨s2, hs2, t2, ht2, hr2⟩, rfl⟩
    have h2 : Run p (concat M1 M2) (tg 1 s2) w2 (tg 1 t2) :=
      Run.map (tg 1) (fun s a t h => concat_trans_mem.2 (Or.inr (Or.inl ⟨s, a, t, h, rfl⟩))) hr2
    rcases List.eq_nil_or_concat' w1 with rfl | ⟨w1', a, rfl⟩
    · rw [Run.nil_iff] at hr1
      subst hr1
      refine ⟨tg 1 s2, ?_, tg 1 t2, mem_tagStates.2 ⟨t2, ht2, rfl⟩, h2⟩
      simp only [concat, List.mem_append]
      right
      refine mem_tagStates.2 ⟨s2, List.mem_filter.2 ⟨hs2, ?_⟩, rfl⟩
      simp only [List.any_eq_true, List.contains_iff_mem]
      exact ⟨s1, hs1, by simpa using ht1⟩
    · refine ⟨tg 0 s1, ?_, tg 1 t2, mem_tagStates.2 ⟨t2, ht2, rfl⟩, ?_⟩
      · simp only [concat, List.mem_append]
        exact Or.inl (mem_tagStates.2 ⟨s1, hs1, rfl⟩)
      rw [List.append_assoc, List.singleton_append]
      obtain ⟨m, hm1, hm2⟩ := Run.append_iff.1 hr1
      rw [Run.cons_iff] at hm2
      obtain ⟨u, hu, hu2⟩ := hm2
      rw [Run.nil_iff] at hu2
      subst hu2
      refine Run.append (Run.map (tg 0)
        (fun s a t h => concat_trans_mem.2 (Or.inl ⟨s, a, t, h, rfl⟩)) hm1) (.cons ?_ h2)
      exact concat_trans_mem.2 (Or.inr (Or.inr ⟨m, a.val, u, s2, hu, ht1, hs2, rfl⟩))

/-- Iteration at least once. -/
def plus (M : NFAData) : NFAData where
  trans := M.trans ++ (M.trans.filter fun t => M.final.contains t.2.2).flatMap
      fun t => M.init.map fun i => (t.1, t.2.1, i)
  init := M.init
  final := M.final

theorem plus_trans_mem {M : NFAData} {x : ℕ × ℕ × ℕ} :
    x ∈ (plus M).trans ↔ x ∈ M.trans ∨
      ∃ s a t i, (s, a, t) ∈ M.trans ∧ t ∈ M.final ∧ i ∈ M.init ∧ x = (s, a, i) := by
  simp only [plus, List.mem_append, List.mem_flatMap, List.mem_filter, List.contains_iff_mem,
    List.mem_map]
  constructor
  · rintro (h | ⟨⟨s, a, t⟩, ⟨h1, h2⟩, i, hi, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, a, t, i, h1, by simpa using h2, hi, rfl⟩
  · rintro (h | ⟨s, a, t, i, h1, h2, hi, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨s, a, t⟩, ⟨h1, by simpa using h2⟩, i, hi, rfl⟩

theorem run_plus_inv {M : NFAData} {s t : ℕ} {w : List (Fin p)}
    (h : Run p (plus M) s w t) (ht : t ∈ M.final) :
    ∃ (w1 : List (Fin p)) (ws : List (List (Fin p))), w = w1 ++ ws.flatten ∧
      (∃ f ∈ M.final, Run p M s w1 f) ∧ ∀ v ∈ ws, v ∈ M.lang p := by
  induction h with
  | nil s => exact ⟨[], [], rfl, ⟨s, ht, .nil _⟩, by simp⟩
  | @cons s u t a w h1 _ ih =>
    obtain ⟨w1, ws, rfl, ⟨f, hf, hr⟩, hws⟩ := ih ht
    rcases plus_trans_mem.1 h1 with h1 | ⟨s', a', t', i, hm, hf', hi, he⟩
    · exact ⟨a :: w1, ws, rfl, ⟨f, hf, .cons h1 hr⟩, hws⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      refine ⟨[a], w1 :: ws, by simp, ⟨t', hf', .cons hm (.nil _)⟩, ?_⟩
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact mem_lang_iff.2 ⟨u, hi, f, hf, hr⟩
      · exact hws v hv

theorem run_plus_of_mem {M : NFAData} {v : List (Fin p)} (hv : v ∈ M.lang p) :
    ∃ s ∈ M.init, ∃ f ∈ M.final, Run p (plus M) s v f := by
  obtain ⟨s, hs, f, hf, hr⟩ := mem_lang_iff.1 hv
  exact ⟨s, hs, f, hf, Run.map id (fun s a t h => plus_trans_mem.2 (Or.inl h)) hr⟩

theorem run_plus_redirect {M : NFAData} {v : List (Fin p)} (hv : v ∈ M.lang p)
    (hne : v ≠ []) {i : ℕ} (hi : i ∈ M.init) :
    ∃ s ∈ M.init, Run p (plus M) s v i := by
  obtain ⟨s, hs, f, hf, hr⟩ := mem_lang_iff.1 hv
  obtain ⟨v', a, rfl⟩ := List.eq_nil_or_concat' v |>.resolve_left hne
  obtain ⟨m, hm1, hm2⟩ := Run.append_iff.1 hr
  rw [Run.cons_iff] at hm2
  obtain ⟨u, hu, hu2⟩ := hm2
  rw [Run.nil_iff] at hu2
  subst hu2
  refine ⟨s, hs, Run.append (Run.map id (fun s a t h => plus_trans_mem.2 (Or.inl h)) hm1)
    (.cons ?_ (.nil _))⟩
  exact plus_trans_mem.2 (Or.inr ⟨m, a.val, u, i, hu, hf, hi, rfl⟩)

theorem mem_plus_of_ne {M : NFAData} (ws : List (List (Fin p))) (hne : ws ≠ [])
    (hws : ∀ v ∈ ws, v ∈ M.lang p ∧ v ≠ []) :
    ∃ s ∈ M.init, ∃ f ∈ M.final, Run p (plus M) s ws.flatten f := by
  induction ws with
  | nil => exact absurd rfl hne
  | cons v ws ih =>
    rcases ws with _ | ⟨v', ws'⟩
    · simpa using run_plus_of_mem (hws v (by simp)).1
    · obtain ⟨i, hi, f, hf, hr⟩ := ih (by simp) (fun x hx => hws x (List.mem_cons_of_mem _ hx))
      obtain ⟨s, hs, hr'⟩ := run_plus_redirect (hws v (by simp)).1 (hws v (by simp)).2 hi
      exact ⟨s, hs, f, hf, by rw [List.flatten_cons]; exact Run.append hr' hr⟩

theorem mem_plus {M : NFAData} {w : List (Fin p)} :
    w ∈ (plus M).lang p ↔ ∃ ws : List (List (Fin p)), ws ≠ [] ∧ (∀ v ∈ ws, v ∈ M.lang p) ∧
      w = ws.flatten := by
  constructor
  · intro h
    obtain ⟨s, hs, t, ht, hr⟩ := mem_lang_iff.1 h
    obtain ⟨w1, ws, rfl, ⟨f, hf, hr1⟩, hws⟩ := run_plus_inv hr ht
    refine ⟨w1 :: ws, by simp, ?_, by simp⟩
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact mem_lang_iff.2 ⟨s, hs, f, hf, hr1⟩
    · exact hws v hv
  · rintro ⟨ws, hne, hws, rfl⟩
    by_cases hall : ∀ v ∈ ws, v = []
    · have hfl : ws.flatten = [] := List.flatten_eq_nil_iff.2 hall
      rw [hfl]
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil ws hne
      have := hws v hv
      rw [hall v hv] at this
      obtain ⟨s, hs, t, ht, hr⟩ := mem_lang_iff.1 this
      rw [Run.nil_iff] at hr
      subst hr
      exact mem_lang_iff.2 ⟨s, hs, s, ht, .nil _⟩
    · push Not at hall
      have hflt : ws.flatten = (ws.filter fun v => !v.isEmpty).flatten := by
        induction ws with
        | nil => rfl
        | cons v ws ih =>
          rcases v with _ | ⟨a, v⟩
          · simp only [List.flatten_cons, List.nil_append, List.filter_cons, List.isEmpty_nil,
              Bool.not_true]
            exact List.flatten_filter_not_isEmpty.symm
          · simp only [List.flatten_cons, List.filter_cons, List.isEmpty_cons, Bool.not_false,
              ↓reduceIte, List.cons_append]
            rw [List.flatten_filter_not_isEmpty]
      rw [hflt]
      obtain ⟨v0, hv0, hv0ne⟩ := hall
      obtain ⟨s, hs, f, hf, hr⟩ := mem_plus_of_ne (M := M) (ws.filter fun v => !v.isEmpty)
        (by
          intro h
          have : v0 ∈ ws.filter fun v => !v.isEmpty := by
            simp only [List.mem_filter, hv0, true_and, Bool.not_eq_eq_eq_not, Bool.not_true,
              List.isEmpty_eq_false_iff]
            exact hv0ne
          rw [h] at this; simp at this)
        (by
          intro v hv
          simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
            List.isEmpty_eq_false_iff] at hv
          exact ⟨hws v hv.1, hv.2⟩)
      exact mem_lang_iff.2 ⟨s, hs, f, hf, hr⟩

/-- The NFA accepting only the empty word. -/
def epsN : NFAData := ⟨[], [0], [0]⟩

theorem mem_epsN {w : List (Fin p)} : w ∈ epsN.lang p ↔ w = [] := by
  rw [mem_lang_iff]
  constructor
  · rintro ⟨s, -, t, -, hr⟩
    cases hr with
    | nil => rfl
    | cons h => simp [epsN] at h
  · rintro rfl; exact ⟨0, by simp [epsN], 0, by simp [epsN], .nil _⟩

/-- Kleene star. -/
def star (M : NFAData) : NFAData := union epsN (plus M)

theorem mem_star {M : NFAData} {w : List (Fin p)} :
    w ∈ (star M).lang p ↔ ∃ ws : List (List (Fin p)), (∀ v ∈ ws, v ∈ M.lang p) ∧
      w = ws.flatten := by
  rw [star, mem_union, mem_epsN, mem_plus]
  constructor
  · rintro (rfl | ⟨ws, -, h1, h2⟩)
    · exact ⟨[], by simp, rfl⟩
    · exact ⟨ws, h1, h2⟩
  · rintro ⟨ws, h1, h2⟩
    rcases ws with _ | ⟨v, ws⟩
    · exact Or.inl h2
    · exact Or.inr ⟨v :: ws, by simp, h1, h2⟩

/-- Words of a fixed length with a set of allowed letters at each position. -/
def chain (Ss : List (List ℕ)) : NFAData where
  trans := Ss.zipIdx.flatMap fun Si => Si.1.map fun a => (Si.2, a, Si.2 + 1)
  init := [0]
  final := [Ss.length]

theorem chain_trans_mem {Ss : List (List ℕ)} {x : ℕ × ℕ × ℕ} :
    x ∈ (chain Ss).trans ↔ ∃ i, ∃ h : i < Ss.length, x.2.1 ∈ Ss[i] ∧ x.1 = i ∧ x.2.2 = i + 1 := by
  simp only [chain, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨S, i⟩, hSi, a, ha, rfl⟩
    obtain ⟨hi, rfl⟩ := mem_zipIdx_iff'.1 hSi
    exact ⟨i, hi, ha, rfl, rfl⟩
  · rintro ⟨i, hi, ha, h1, h2⟩
    exact ⟨⟨Ss[i], i⟩, mem_zipIdx_iff'.2 ⟨hi, rfl⟩, x.2.1, ha, by
      obtain ⟨x1, x2, x3⟩ := x; simp_all⟩

theorem run_chain_inv {Ss : List (List ℕ)} {i j : ℕ} {w : List (Fin p)}
    (h : Run p (chain Ss) i w j) : j = i + w.length ∧
      ∀ k (hk : k < w.length), ∃ h : i + k < Ss.length, (w[k]).val ∈ Ss[i + k] := by
  induction h with
  | nil s => simp
  | @cons s u t a w h1 _ ih =>
    obtain ⟨i', hi', ha, h2, h3⟩ := chain_trans_mem.1 h1
    simp only at h2 h3 ha
    subst h2 h3
    refine ⟨by simp [ih.1]; omega, ?_⟩
    intro k hk
    rcases k with _ | k
    · exact ⟨hi', by simpa using ha⟩
    · obtain ⟨hk', hm⟩ := ih.2 k (by simpa using hk)
      exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hm⟩

theorem run_chain_of {Ss : List (List ℕ)} {i : ℕ} {w : List (Fin p)}
    (h : ∀ k (hk : k < w.length), ∃ h : i + k < Ss.length, (w[k]).val ∈ Ss[i + k]) :
    Run p (chain Ss) i w (i + w.length) := by
  induction w generalizing i with
  | nil => exact .nil _
  | cons a w ih =>
    obtain ⟨h0, ha⟩ := h 0 (by simp)
    refine .cons (u := i + 1) (chain_trans_mem.2 ⟨i, by simpa using h0, by simpa using ha, rfl, rfl⟩) ?_
    have := ih (i := i + 1) (fun k hk => by
      obtain ⟨h1, h2⟩ := h (k + 1) (by simpa using hk)
      exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using h2⟩)
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

theorem mem_chain {Ss : List (List ℕ)} {w : List (Fin p)} :
    w ∈ (chain Ss).lang p ↔ w.length = Ss.length ∧
      ∀ k (hk : k < w.length) (h : k < Ss.length), (w[k]).val ∈ Ss[k] := by
  rw [mem_lang_iff]
  constructor
  · rintro ⟨s, hs, t, ht, hr⟩
    simp only [chain, List.mem_singleton] at hs ht
    subst hs ht
    obtain ⟨h1, h2⟩ := run_chain_inv hr
    refine ⟨by omega, fun k hk _ => by simpa using (h2 k hk).2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨0, by simp [chain], Ss.length, by simp [chain], ?_⟩
    have := run_chain_of (Ss := Ss) (i := 0) (w := w)
      (fun k hk => ⟨by omega, by simpa using h2 k hk (by omega)⟩)
    simpa [h1] using this

theorem mem_chain_cons {S : List ℕ} {Ss : List (List ℕ)} {w : List (Fin p)} :
    w ∈ (chain (S :: Ss)).lang p ↔ ∃ a w', w = a :: w' ∧ a.val ∈ S ∧ w' ∈ (chain Ss).lang p := by
  rw [mem_chain]
  constructor
  · rintro ⟨h1, h2⟩
    rcases w with _ | ⟨a, w'⟩
    · simp at h1
    · have h0 := h2 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h0
      refine ⟨a, w', rfl, h0, mem_chain.2 ⟨by simpa using h1, ?_⟩⟩
      intro k hk h
      have := h2 (k + 1) (by simpa using hk) (by simpa using h)
      simpa only [List.getElem_cons_succ] using this
  · rintro ⟨a, w', rfl, ha, hw'⟩
    rw [mem_chain] at hw'
    refine ⟨by simp [hw'.1], ?_⟩
    intro k hk h
    rcases k with _ | k
    · simpa using ha
    · simpa using hw'.2 k (by simpa using hk) (by simpa using h)

theorem mem_chain_nil {w : List (Fin p)} : w ∈ (chain []).lang p ↔ w = [] := by
  rw [mem_chain]; simp

/-! ### Letters used by the combinators -/

/-- All transitions of `M` use letters below `B`. -/
def Lett (B : ℕ) (M : NFAData) : Prop := ∀ t ∈ M.trans, t.2.1 < B

theorem lett_unionList {B : ℕ} {Ms : List NFAData} (h : ∀ M ∈ Ms, Lett B M) :
    Lett B (unionList Ms) := by
  intro x hx
  obtain ⟨i, hi, s, a, t, hm, rfl⟩ := unionList_trans_mem.1 hx
  have := h _ (List.getElem_mem hi) _ hm; exact this

theorem lett_union {B : ℕ} {M1 M2 : NFAData} (h1 : Lett B M1) (h2 : Lett B M2) :
    Lett B (union M1 M2) :=
  lett_unionList (by simp [h1, h2])

theorem lett_concat {B : ℕ} {M1 M2 : NFAData} (h1 : Lett B M1) (h2 : Lett B M2) :
    Lett B (concat M1 M2) := by
  intro x hx
  rcases concat_trans_mem.1 hx with ⟨s, a, t, hm, rfl⟩ | ⟨s, a, t, hm, rfl⟩ |
    ⟨s, a, t, i, hm, -, -, rfl⟩
  · have := h1 _ hm; exact this
  · have := h2 _ hm; exact this
  · have := h1 _ hm; exact this

theorem lett_plus {B : ℕ} {M : NFAData} (h : Lett B M) : Lett B (plus M) := by
  intro x hx
  rcases plus_trans_mem.1 hx with hx | ⟨s, a, t, i, hm, -, -, rfl⟩
  · exact h _ hx
  · have := h _ hm; exact this

theorem lett_epsN {B : ℕ} : Lett B epsN := by
  intro x hx; simp [epsN] at hx

theorem lett_star {B : ℕ} {M : NFAData} (h : Lett B M) : Lett B (star M) :=
  lett_union lett_epsN (lett_plus h)

theorem lett_chain {B : ℕ} {Ss : List (List ℕ)} (h : ∀ S ∈ Ss, ∀ a ∈ S, a < B) :
    Lett B (chain Ss) := by
  intro x hx
  obtain ⟨i, hi, ha, -, -⟩ := chain_trans_mem.1 hx
  exact h _ (List.getElem_mem hi) _ ha

end Red
