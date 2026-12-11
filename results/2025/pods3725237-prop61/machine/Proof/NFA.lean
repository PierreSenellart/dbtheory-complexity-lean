import Problem
import Proof.Bits

/-!
# Paths in NFA data, and NFA combinators
-/

namespace Problem.NFAData

variable {k : ℕ}

/-- `A.Reach s w f`: there is a path from `s` to `f` labelled by `w`. -/
def Reach (A : NFAData) : ℕ → List (Fin k) → ℕ → Prop
  | s, [], f => s = f
  | s, a :: w, f => ∃ s', (s, a.val, s') ∈ A.transitions ∧ A.Reach s' w f

@[simp] theorem reach_nil (A : NFAData) (s f : ℕ) : A.Reach (k := k) s [] f ↔ s = f := Iff.rfl

theorem reach_cons (A : NFAData) (s f : ℕ) (a : Fin k) (w : List (Fin k)) :
    A.Reach s (a :: w) f ↔ ∃ s', (s, a.val, s') ∈ A.transitions ∧ A.Reach s' w f := Iff.rfl

theorem reach_append (A : NFAData) (s f : ℕ) (u v : List (Fin k)) :
    A.Reach s (u ++ v) f ↔ ∃ m, A.Reach s u m ∧ A.Reach m v f := by
  induction u generalizing s with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, reach_cons, ih]
    constructor
    · rintro ⟨s', h1, m, h2, h3⟩; exact ⟨m, ⟨s', h1, h2⟩, h3⟩
    · rintro ⟨m, ⟨s', h1, h2⟩, h3⟩; exact ⟨s', h1, m, h2, h3⟩

theorem mem_evalFrom_iff (A : NFAData) (S : Set ℕ) (w : List (Fin k)) (f : ℕ) :
    f ∈ (A.toNFA k).evalFrom S w ↔ ∃ s ∈ S, A.Reach s w f := by
  induction w generalizing S with
  | nil => simp
  | cons a w ih =>
    rw [NFA.evalFrom_cons, ih]
    simp only [NFA.mem_stepSet, reach_cons]
    constructor
    · rintro ⟨s', ⟨s, hs, h1⟩, h2⟩; exact ⟨s, hs, s', h1, h2⟩
    · rintro ⟨s, hs, s', h1, h2⟩; exact ⟨s', ⟨s, hs, h1⟩, h2⟩

theorem mem_lang_iff (A : NFAData) (w : List (Fin k)) :
    w ∈ A.lang k ↔ ∃ s ∈ A.initial, ∃ f ∈ A.final, A.Reach s w f := by
  unfold lang
  rw [NFA.mem_accepts]
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨s, hs, h⟩ := (mem_evalFrom_iff A _ w f).1 h
    exact ⟨s, hs, f, hf, h⟩
  · rintro ⟨s, hs, f, hf, h⟩
    exact ⟨f, hf, (mem_evalFrom_iff A _ w f).2 ⟨s, hs, h⟩⟩

end Problem.NFAData

namespace Proof

open Problem Problem.NFAData

variable {k : ℕ}

/-! ## Chains: words of a given length with allowed letters at each position -/

/-- The NFA accepting the words `a₀ ⋯ a_{L-1}` with `aᵢ ∈ pat[i]`. -/
def chain (pat : List (List ℕ)) : NFAData :=
  ⟨pat.length + 1, pat.zipIdx.flatMap (fun p => p.1.map fun a => (p.2, a, p.2 + 1)), [0],
    [pat.length]⟩

theorem mem_chain_transitions (pat : List (List ℕ)) (s a s' : ℕ) :
    (s, a, s') ∈ (chain pat).transitions ↔ ∃ h : s < pat.length, a ∈ pat[s] ∧ s' = s + 1 := by
  simp only [chain, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨S, i⟩, hm, a', ha', rfl, rfl, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?] at hm
    simp only [zero_add] at hm
    have hi : i < pat.length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at hm; simp at hm
    refine ⟨hi, ?_, rfl⟩
    rw [List.getElem?_eq_getElem hi] at hm
    rw [Option.some.inj hm]; exact ha'
  · rintro ⟨h, ha, rfl⟩
    refine ⟨⟨pat[s], s⟩, ?_, a, ha, rfl, rfl, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simp [List.getElem?_eq_getElem h]

theorem chain_reach (pat : List (List ℕ)) (s f : ℕ) (w : List (Fin k)) :
    (chain pat).Reach s w f ↔
      f = s + w.length ∧ ∀ i (hi : i < w.length), ∃ h : s + i < pat.length, w[i].val ∈ pat[s + i] := by
  induction w generalizing s with
  | nil => simp [eq_comm]
  | cons a w ih =>
    rw [reach_cons]
    constructor
    · rintro ⟨s', h1, h2⟩
      obtain ⟨hs, ha, rfl⟩ := (mem_chain_transitions pat s a.val s').1 h1
      obtain ⟨hf, hw⟩ := (ih (s + 1)).1 h2
      refine ⟨by simp; omega, ?_⟩
      intro i hi
      cases i with
      | zero => exact ⟨hs, by simpa using ha⟩
      | succ i =>
        obtain ⟨h3, h4⟩ := hw i (by simpa using hi)
        refine ⟨by omega, ?_⟩
        simp only [List.getElem_cons_succ]
        have : s + (i + 1) = s + 1 + i := by omega
        simp only [this]; exact h4
    · rintro ⟨hf, hw⟩
      obtain ⟨hs, ha⟩ := hw 0 (by simp)
      refine ⟨s + 1, (mem_chain_transitions pat s a.val (s + 1)).2 ⟨hs, by simpa using ha, rfl⟩, ?_⟩
      refine (ih (s + 1)).2 ⟨by simp at hf; omega, ?_⟩
      intro i hi
      obtain ⟨h3, h4⟩ := hw (i + 1) (by simp; omega)
      have : s + (i + 1) = s + 1 + i := by omega
      simp only [this, List.getElem_cons_succ] at h3 h4
      exact ⟨h3, h4⟩

theorem mem_chain_lang (pat : List (List ℕ)) (w : List (Fin k)) :
    w ∈ (chain pat).lang k ↔ List.Forall₂ (fun (a : Fin k) S => a.val ∈ S) w pat := by
  rw [mem_lang_iff]
  simp only [chain, List.mem_singleton, exists_eq_left]
  change (chain pat).Reach 0 w pat.length ↔ _
  rw [chain_reach, List.forall₂_iff_get]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, fun i h h' => ?_⟩
    obtain ⟨_, h4⟩ := h2 i h
    simpa using h4
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, fun i hi => ⟨by omega, ?_⟩⟩
    simpa using h2 i hi (by omega)

/-! ## A loop followed by a letter -/

/-- The NFA accepting `u c` with all letters of `u` in `S` and `c = a`. -/
def loopThen (S : List ℕ) (a : ℕ) : NFAData :=
  ⟨2, S.map (fun c => (0, c, 0)) ++ [(0, a, 1)], [0], [1]⟩

theorem loopThen_trans (S : List ℕ) (a s c s' : ℕ) :
    (s, c, s') ∈ (loopThen S a).transitions ↔ s = 0 ∧ ((c ∈ S ∧ s' = 0) ∨ (c = a ∧ s' = 1)) := by
  simp only [loopThen, List.mem_append, List.mem_map, Prod.mk.injEq, List.mem_singleton]
  constructor
  · rintro (⟨c', hc', h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · subst h1 h2 h3; exact ⟨rfl, Or.inl ⟨hc', rfl⟩⟩
    · exact ⟨h1, Or.inr ⟨h2, h3⟩⟩
  · rintro ⟨rfl, ⟨hc, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨c, hc, rfl, rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl, rfl⟩

theorem loopThen_reach_one (S : List ℕ) (a : ℕ) (w : List (Fin k)) (f : ℕ) :
    (loopThen S a).Reach 1 w f ↔ w = [] ∧ f = 1 := by
  cases w with
  | nil => simp [eq_comm]
  | cons c w =>
    simp only [reach_cons, loopThen_trans, reduceCtorEq, false_and, false_iff]
    simp

theorem loopThen_reach_zero (S : List ℕ) (a : ℕ) (w : List (Fin k)) :
    (loopThen S a).Reach 0 w 1 ↔ ∃ u c, w = u ++ [c] ∧ (∀ x ∈ u, x.val ∈ S) ∧ c.val = a := by
  induction w with
  | nil => simp
  | cons c w ih =>
    rw [reach_cons]
    simp only [loopThen_trans, true_and]
    constructor
    · rintro ⟨s', (⟨hc, rfl⟩ | ⟨hc, rfl⟩), h⟩
      · obtain ⟨u, c'', rfl, hu, hc'⟩ := ih.1 h
        refine ⟨c :: u, c'', rfl, ?_, hc'⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hc
        · exact hu x hx
      · obtain ⟨rfl, -⟩ := (loopThen_reach_one S a w 1).1 h
        exact ⟨[], c, rfl, by simp, hc⟩
    · rintro ⟨u, c', hw, hu, hc⟩
      cases u with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        exact ⟨1, Or.inr ⟨hc, rfl⟩, (loopThen_reach_one S _ _ 1).2 ⟨rfl, rfl⟩⟩
      | cons x u =>
        simp only [List.cons_append, List.cons.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        refine ⟨0, Or.inl ⟨hu c (by simp), rfl⟩, ?_⟩
        exact ih.2 ⟨u, c', rfl, fun y hy => hu y (by simp [hy]), hc⟩

theorem mem_loopThen_lang (S : List ℕ) (a : ℕ) (w : List (Fin k)) :
    w ∈ (loopThen S a).lang k ↔ ∃ u c, w = u ++ [c] ∧ (∀ x ∈ u, x.val ∈ S) ∧ c.val = a := by
  rw [mem_lang_iff]
  simp only [loopThen, List.mem_singleton, exists_eq_left]
  exact loopThen_reach_zero S a w

/-! ## Unions -/

/-- The union of a list of NFAs; state `s` of the `i`-th NFA is `s * m + i`. -/
def union (As : List NFAData) : NFAData :=
  ⟨(As.map NFAData.numStates).sum * As.length,
    As.zipIdx.flatMap (fun p => p.1.transitions.map fun t =>
      (t.1 * As.length + p.2, t.2.1, t.2.2 * As.length + p.2)),
    As.zipIdx.flatMap (fun p => p.1.initial.map fun s => s * As.length + p.2),
    As.zipIdx.flatMap (fun p => p.1.final.map fun s => s * As.length + p.2)⟩

theorem mul_add_inj {m i j s t : ℕ} (hi : i < m) (hj : j < m) (h : s * m + i = t * m + j) :
    s = t ∧ i = j := mul_add_inj' hi hj h

theorem mem_zipIdx' {α : Type*} {l : List α} {a : α} {i : ℕ} :
    (a, i) ∈ l.zipIdx ↔ ∃ h : i < l.length, l[i] = a := by
  rw [List.mem_zipIdx_iff_getElem?]
  simp only [zero_add]
  constructor
  · intro h
    have hi : i < l.length := by
      by_contra h'; rw [List.getElem?_eq_none (by omega)] at h; simp at h
    rw [List.getElem?_eq_getElem hi] at h
    exact ⟨hi, Option.some.inj h⟩
  · rintro ⟨hi, rfl⟩; simp [List.getElem?_eq_getElem hi]

theorem union_reach (As : List NFAData) (i : ℕ) (hi : i < As.length) (s f : ℕ)
    (w : List (Fin k)) :
    (union As).Reach (s * As.length + i) w f ↔
      ∃ f', f = f' * As.length + i ∧ As[i].Reach s w f' := by
  induction w generalizing s with
  | nil =>
    simp only [reach_nil]
    constructor
    · rintro rfl; exact ⟨s, rfl, rfl⟩
    · rintro ⟨f', rfl, rfl⟩; rfl
  | cons a w ih =>
    simp only [reach_cons]
    simp only [union, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨s', ⟨⟨B, j⟩, hB, t, ht, h1, h2, h3⟩, hr⟩
      obtain ⟨hj, rfl⟩ := mem_zipIdx'.1 hB
      obtain ⟨rfl, rfl⟩ := mul_add_inj hj hi h1
      subst h3
      obtain ⟨f', rfl, hf'⟩ := (ih t.2.2).1 hr
      exact ⟨f', rfl, t.2.2, by rw [← h2]; exact ht, hf'⟩
    · rintro ⟨f', rfl, s', ht, hr⟩
      exact ⟨s' * As.length + i, ⟨⟨As[i], i⟩, mem_zipIdx'.2 ⟨hi, rfl⟩, (s, a.val, s'), ht,
        rfl, rfl, rfl⟩, (ih s').2 ⟨f', rfl, hr⟩⟩

theorem mem_union_lang (As : List NFAData) (w : List (Fin k)) :
    w ∈ (union As).lang k ↔ ∃ A ∈ As, w ∈ A.lang k := by
  rw [mem_lang_iff]
  simp only [union, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨⟨B, i⟩, hB, s, hs, rfl⟩, _, ⟨⟨C, j⟩, hC, f, hf, rfl⟩, hr⟩
    obtain ⟨hi, rfl⟩ := mem_zipIdx'.1 hB
    obtain ⟨hj, rfl⟩ := mem_zipIdx'.1 hC
    obtain ⟨f', h1, h2⟩ := (union_reach As i hi s _ w).1 hr
    obtain ⟨h3, h4⟩ := mul_add_inj hj hi h1
    subst h3 h4
    exact ⟨_, List.getElem_mem hi, (mem_lang_iff _ _).2 ⟨s, hs, f, hf, h2⟩⟩
  · rintro ⟨A, hA, hw⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
    obtain ⟨s, hs, f, hf, hr⟩ := (mem_lang_iff _ _).1 hw
    exact ⟨_, ⟨⟨As[i], i⟩, mem_zipIdx'.2 ⟨hi, rfl⟩, s, hs, rfl⟩, _,
      ⟨⟨As[i], i⟩, mem_zipIdx'.2 ⟨hi, rfl⟩, f, hf, rfl⟩, (union_reach As i hi s _ w).2 ⟨f, rfl, hr⟩⟩

/-! ## Concatenation -/

/-- Concatenation; the states of `A` are doubled, those of `B` doubled plus one. Correct when
`A` does not accept the empty word. -/
def concat (A B : NFAData) : NFAData :=
  ⟨2 * (A.numStates + B.numStates),
    A.transitions.map (fun t => (2 * t.1, t.2.1, 2 * t.2.2)) ++
    B.transitions.map (fun t => (2 * t.1 + 1, t.2.1, 2 * t.2.2 + 1)) ++
    (A.transitions.filter (fun t => decide (t.2.2 ∈ A.final))).flatMap
      (fun t => B.initial.map fun i => (2 * t.1, t.2.1, 2 * i + 1)),
    A.initial.map (2 * ·), B.final.map (2 * · + 1)⟩

theorem concat_reach_odd (A B : NFAData) (s y : ℕ) (w : List (Fin k)) :
    (concat A B).Reach (2 * s + 1) w y ↔ ∃ f, y = 2 * f + 1 ∧ B.Reach s w f := by
  induction w generalizing s with
  | nil =>
    simp only [reach_nil]
    exact ⟨fun h => ⟨s, h.symm, rfl⟩, fun ⟨f, h1, h2⟩ => by subst h1 h2; rfl⟩
  | cons a w ih =>
    simp only [reach_cons]
    simp only [concat, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
      Prod.mk.injEq]
    constructor
    · rintro ⟨s', ((⟨t, -, h1, -, -⟩ | ⟨t, ht, h1, h2, rfl⟩) | ⟨t, -, i, -, h1, -, -⟩), hr⟩
      · omega
      · have : t.1 = s := by omega
        subst this
        obtain ⟨f, rfl, hf⟩ := (ih t.2.2).1 hr
        exact ⟨f, rfl, t.2.2, by rw [← h2]; exact ht, hf⟩
      · omega
    · rintro ⟨f, rfl, s', ht, hr⟩
      exact ⟨2 * s' + 1, Or.inl (Or.inr ⟨(s, a.val, s'), ht, rfl, rfl, rfl⟩),
        (ih s').2 ⟨f, rfl, hr⟩⟩

theorem concat_reach_even (A B : NFAData) (s f : ℕ) (w : List (Fin k)) :
    (concat A B).Reach (2 * s) w (2 * f + 1) ↔
      ∃ u v, w = u ++ v ∧ u ≠ [] ∧ (∃ fa ∈ A.final, A.Reach s u fa) ∧
        ∃ i ∈ B.initial, B.Reach i v f := by
  induction w generalizing s with
  | nil => simp only [reach_nil]; constructor
           · intro h; omega
           · rintro ⟨u, v, h, hu, -⟩; simp at h; exact absurd h.1 hu
  | cons a w ih =>
    rw [reach_cons]
    simp only [concat, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
      Prod.mk.injEq, decide_eq_true_eq]
    constructor
    · rintro ⟨s', ((⟨t, ht, h1, h2, rfl⟩ | ⟨t, -, h1, -, -⟩) | ⟨t, ⟨ht, hfin⟩, i, hi, h1, h2, rfl⟩),
        hr⟩
      · have : t.1 = s := by omega
        subst this
        obtain ⟨u, v, rfl, hu, ⟨fa, hfa, hra⟩, i, hi, hrb⟩ := (ih t.2.2).1 hr
        exact ⟨a :: u, v, rfl, by simp, ⟨fa, hfa, t.2.2, by rw [← h2]; exact ht, hra⟩, i, hi, hrb⟩
      · omega
      · have : t.1 = s := by omega
        subst this
        obtain ⟨f', hf', hrb⟩ := (concat_reach_odd A B i _ w).1 hr
        have : f' = f := by omega
        subst this
        exact ⟨[a], w, rfl, by simp, ⟨t.2.2, hfin, t.2.2, by rw [← h2]; exact ht, rfl⟩, i, hi, hrb⟩
    · rintro ⟨u, v, hw, hu, ⟨fa, hfa, hra⟩, i, hi, hrb⟩
      cases u with
      | nil => exact absurd rfl hu
      | cons b u =>
        simp only [List.cons_append, List.cons.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        obtain ⟨s', hs', hra'⟩ := (reach_cons A s fa a u).1 hra
        cases u with
        | nil =>
          simp only [reach_nil] at hra'
          subst hra'
          refine ⟨2 * i + 1, Or.inr ⟨(s, a.val, s'), ⟨hs', hfa⟩, i, hi, rfl, rfl, rfl⟩, ?_⟩
          exact (concat_reach_odd A B i _ v).2 ⟨f, rfl, hrb⟩
        | cons c u =>
          refine ⟨2 * s', Or.inl (Or.inl ⟨(s, a.val, s'), hs', rfl, rfl, rfl⟩), ?_⟩
          exact (ih s').2 ⟨c :: u, v, rfl, by simp, ⟨fa, hfa, hra'⟩, i, hi, hrb⟩

theorem mem_concat_lang (A B : NFAData) (hA : [] ∉ A.lang k) (w : List (Fin k)) :
    w ∈ (concat A B).lang k ↔ ∃ u v, w = u ++ v ∧ u ∈ A.lang k ∧ v ∈ B.lang k := by
  rw [mem_lang_iff]
  simp only [concat, List.mem_map]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, _, ⟨f, hf, rfl⟩, hr⟩
    obtain ⟨u, v, rfl, -, ⟨fa, hfa, hra⟩, i, hi, hrb⟩ := (concat_reach_even A B s f w).1 hr
    exact ⟨u, v, rfl, (mem_lang_iff _ _).2 ⟨s, hs, fa, hfa, hra⟩,
      (mem_lang_iff _ _).2 ⟨i, hi, f, hf, hrb⟩⟩
  · rintro ⟨u, v, rfl, hu, hv⟩
    obtain ⟨s, hs, fa, hfa, hra⟩ := (mem_lang_iff _ _).1 hu
    obtain ⟨i, hi, f, hf, hrb⟩ := (mem_lang_iff _ _).1 hv
    have hne : u ≠ [] := by rintro rfl; exact hA hu
    exact ⟨_, ⟨s, hs, rfl⟩, _, ⟨f, hf, rfl⟩,
      (concat_reach_even A B s f _).2 ⟨u, v, rfl, hne, ⟨fa, hfa, hra⟩, i, hi, hrb⟩⟩

/-! ## Kleene plus -/

/-- Kleene plus; correct when `A` does not accept the empty word. -/
def plus (A : NFAData) : NFAData :=
  ⟨A.numStates, A.transitions ++
    (A.transitions.filter (fun t => decide (t.2.2 ∈ A.final))).flatMap
      (fun t => A.initial.map fun i => (t.1, t.2.1, i)), A.initial, A.final⟩

theorem plus_reach (A : NFAData) (s f : ℕ) (w : List (Fin k)) :
    (plus A).Reach s w f ↔ A.Reach s w f ∨
      ∃ u v, w = u ++ v ∧ u ≠ [] ∧ (∃ fa ∈ A.final, A.Reach s u fa) ∧
        ∃ i ∈ A.initial, (plus A).Reach i v f := by
  induction w generalizing s with
  | nil =>
    simp only [reach_nil]
    constructor
    · exact Or.inl
    · rintro (h | ⟨u, v, h, hu, -⟩)
      · exact h
      · simp at h; exact absurd h.1 hu
  | cons a w ih =>
    simp only [reach_cons]
    simp only [plus, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_map,
      Prod.mk.injEq, decide_eq_true_eq]
    constructor
    · rintro ⟨s', (ht | ⟨t, ⟨ht, hfin⟩, i, hi, h1, h2, rfl⟩), hr⟩
      · rcases (ih s').1 hr with hr | ⟨u, v, rfl, hu, ⟨fa, hfa, hra⟩, i, hi, hrv⟩
        · exact Or.inl ⟨s', ht, hr⟩
        · exact Or.inr ⟨a :: u, v, rfl, by simp, ⟨fa, hfa, s', ht, hra⟩, i, hi, hrv⟩
      · subst h1
        exact Or.inr ⟨[a], w, rfl, by simp, ⟨t.2.2, hfin, t.2.2, by rw [← h2]; exact ht, rfl⟩,
          i, hi, hr⟩
    · rintro (⟨s', ht, hr⟩ | ⟨u, v, hw, hu, ⟨fa, hfa, hra⟩, i, hi, hrv⟩)
      · exact ⟨s', Or.inl ht, (ih s').2 (Or.inl hr)⟩
      · cases u with
        | nil => exact absurd rfl hu
        | cons b u =>
          simp only [List.cons_append, List.cons.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          obtain ⟨s', hs', hra'⟩ := (reach_cons A s fa a u).1 hra
          cases u with
          | nil =>
            simp only [reach_nil] at hra'
            subst hra'
            exact ⟨i, Or.inr ⟨(s, a.val, s'), ⟨hs', hfa⟩, i, hi, rfl, rfl, rfl⟩, hrv⟩
          | cons c u =>
            exact ⟨s', Or.inl hs', (ih s').2 (Or.inr ⟨c :: u, v, rfl, by simp, ⟨fa, hfa, hra'⟩,
              i, hi, hrv⟩)⟩

theorem mem_plus_lang (A : NFAData) (hA : [] ∉ A.lang k) (w : List (Fin k)) :
    w ∈ (plus A).lang k ↔ ∃ ws : List (List (Fin k)), ws ≠ [] ∧ (∀ u ∈ ws, u ∈ A.lang k) ∧
      w = ws.flatten := by
  induction h : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
  constructor
  · intro hw
    obtain ⟨s, hs, f, hf, hr⟩ := (mem_lang_iff _ _).1 hw
    change s ∈ A.initial at hs
    change f ∈ A.final at hf
    rcases (plus_reach A s f w).1 hr with hr | ⟨u, v, rfl, hu, ⟨fa, hfa, hra⟩, i, hi, hrv⟩
    · exact ⟨[w], by simp, by simpa using (mem_lang_iff _ _).2 ⟨s, hs, f, hf, hr⟩, by simp⟩
    · have hv : v ∈ (plus A).lang k := (mem_lang_iff _ _).2 ⟨i, hi, f, hf, hrv⟩
      have hlen : v.length < n := by
        rw [← h, List.length_append]
        have : u.length ≠ 0 := by simpa using hu
        omega
      obtain ⟨ws, -, hws, rfl⟩ := (ih _ hlen v rfl).1 hv
      refine ⟨u :: ws, by simp, ?_, by simp⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact (mem_lang_iff _ _).2 ⟨s, hs, fa, hfa, hra⟩
      · exact hws x hx
  · rintro ⟨ws, hne, hws, rfl⟩
    cases ws with
    | nil => exact absurd rfl hne
    | cons u ws =>
      obtain ⟨s, hs, fa, hfa, hra⟩ := (mem_lang_iff _ _).1 (hws u (by simp))
      cases ws with
      | nil =>
        refine (mem_lang_iff _ _).2 ⟨s, hs, fa, hfa, ?_⟩
        exact (plus_reach A s fa _).2 (Or.inl (by simpa using hra))
      | cons u' ws' =>
        have hu : u ≠ [] := by rintro rfl; exact hA (hws [] (by simp))
        have hu' : u' ≠ [] := by rintro rfl; exact hA (hws [] (by simp))
        have hlen : (u' :: ws').flatten.length < n := by
          rw [← h]
          simp only [List.flatten_cons, List.length_append]
          have : u.length ≠ 0 := by simpa using hu
          omega
        have hrest := (ih _ hlen _ rfl).2 ⟨u' :: ws', by simp,
          fun x hx => hws x (List.mem_cons_of_mem _ hx), rfl⟩
        obtain ⟨i, hi, f, hf, hrv⟩ := (mem_lang_iff _ _).1 hrest
        refine (mem_lang_iff _ _).2 ⟨s, hs, f, hf, ?_⟩
        exact (plus_reach A s f _).2 (Or.inr ⟨u, _, by simp, hu, ⟨fa, hfa, hra⟩, i, hi, hrv⟩)

end Proof
