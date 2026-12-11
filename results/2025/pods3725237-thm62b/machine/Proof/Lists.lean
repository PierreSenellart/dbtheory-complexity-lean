import Mathlib

/-!
# Parsing lists with separators
-/

namespace Red

variable {α : Type} [DecidableEq α]

/-- `w` followed by the words of `ws`, each preceded by the separator `σ`. -/
def jn (σ : α) (w : List α) (ws : List (List α)) : List α := w ++ (ws.map (σ :: ·)).flatten

@[simp] theorem jn_nil (σ : α) (w : List α) : jn σ w [] = w := by simp [jn]

theorem jn_cons (σ : α) (w x : List α) (ws : List (List α)) :
    jn σ w (x :: ws) = w ++ σ :: jn σ x ws := by simp [jn]

theorem jn_append (σ : α) (w : List α) (ws ws' : List (List α)) :
    jn σ w (ws ++ ws') = jn σ w ws ++ (ws'.map (σ :: ·)).flatten := by
  simp [jn]

theorem split_last_mem {σ : α} {p : List α} (h : σ ∈ p) :
    ∃ p1 p2, p = p1 ++ σ :: p2 ∧ σ ∉ p2 := by
  induction p using List.reverseRecOn with
  | nil => simp at h
  | append_singleton p a ih =>
    by_cases ha : a = σ
    · subst ha; exact ⟨p, [], by simp, by simp⟩
    · rw [List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · obtain ⟨p1, p2, rfl, h2⟩ := ih h
        exact ⟨p1, p2 ++ [a], by simp, by simp [h2, Ne.symm ha]⟩
      · exact absurd h.symm ha

/-- Splitting at an occurrence of the separator. -/
theorem jn_split {σ : α} {w : List α} {ws : List (List α)} (hw : σ ∉ w)
    (hws : ∀ x ∈ ws, σ ∉ x) {p s : List α} (h : jn σ w ws = p ++ σ :: s) :
    ∃ t, ∃ ht : t < ws.length, p = jn σ w (ws.take t) ∧ s = jn σ ws[t] (ws.drop (t + 1)) := by
  induction ws generalizing w p with
  | nil =>
    simp only [jn_nil] at h
    exact absurd (h ▸ List.mem_append_right p List.mem_cons_self) hw
  | cons x ws ih =>
    rw [jn_cons] at h
    rcases List.append_eq_append_iff.1 h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · rcases a' with _ | ⟨b, a''⟩
      · simp only [List.append_nil] at h1
        simp only [List.nil_append, List.cons.injEq, true_and] at h2
        exact ⟨0, by simp, by simp [h1], by simp [h2]⟩
      · simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, h2⟩ := h2
        obtain ⟨t, ht, e1, e2⟩ := ih (hws x (by simp)) (fun y hy => hws y (by simp [hy])) h2
        refine ⟨t + 1, by simp [ht], ?_, ?_⟩
        · rw [h1, e1]; simp [jn_cons]
        · rw [e2]; simp
    · rcases c' with _ | ⟨b, c''⟩
      · simp only [List.append_nil] at h1
        simp only [List.nil_append, List.cons.injEq, true_and] at h2
        exact ⟨0, by simp, by simp [h1], by simp [h2]⟩
      · simp only [List.cons_append, List.cons.injEq] at h2
        rw [h1, ← h2.1] at hw
        simp at hw

/-- A factor without separator at the start lies in the first word. -/
theorem jn_prefix {σ : α} {w : List α} {ws : List (List α)} {v s : List α} (hv : σ ∉ v)
    (h : jn σ w ws = v ++ s) : v <+: w := by
  rcases ws with _ | ⟨x, ws⟩
  · simp only [jn_nil] at h; exact ⟨s, h.symm⟩
  · rw [jn_cons] at h
    rcases List.append_eq_append_iff.1 h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · rcases a' with _ | ⟨b, a''⟩
      · simp only [List.append_nil] at h1; exact ⟨[], by simp [h1]⟩
      · simp only [List.cons_append, List.cons.injEq] at h2
        rw [h1, ← h2.1] at hv
        simp at hv
    · exact ⟨c', h1.symm⟩

/-- A factor without separator at the end lies in the last word. -/
theorem jn_suffix {σ : α} {w : List α} {ws : List (List α)} {p v : List α} (hv : σ ∉ v)
    (h : jn σ w ws = p ++ v) : v <:+ (ws.getLast?.getD w) := by
  induction ws using List.reverseRecOn generalizing p with
  | nil => simp only [jn_nil] at h; exact ⟨p, h.symm⟩
  | append_singleton ws x ih =>
    rw [jn_append] at h
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil] at h
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.getD_some]
    rcases List.append_eq_append_iff.1 h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · rcases a' with _ | ⟨b, a''⟩
      · simp only [List.nil_append] at h2
        rw [← h2] at hv; simp at hv
      · simp only [List.cons_append, List.cons.injEq] at h2
        exact ⟨a'', h2.2.symm⟩
    · rw [h2] at hv; simp at hv

/-- A factor without separator lies in one of the words. -/
theorem jn_infix {σ : α} {w : List α} {ws : List (List α)} (hw : σ ∉ w)
    (hws : ∀ x ∈ ws, σ ∉ x) {p v s : List α} (hv : σ ∉ v) (h : jn σ w ws = p ++ v ++ s) :
    v <:+: w ∨ ∃ x ∈ ws, v <:+: x := by
  by_cases hp : σ ∈ p
  · obtain ⟨p1, p2, rfl, hp2⟩ := split_last_mem hp
    have h' : jn σ w ws = p1 ++ σ :: (p2 ++ v ++ s) := by rw [h]; simp
    obtain ⟨t, ht, -, e2⟩ := jn_split hw hws h'
    have hpre := jn_prefix (σ := σ) (v := p2 ++ v) (s := s)
      (by simp [hp2, hv]) (by rw [← e2])
    right
    exact ⟨ws[t], List.getElem_mem ht, (List.infix_append p2 v []).trans
      (by simpa using hpre.isInfix)⟩
  · left
    have hpre := jn_prefix (σ := σ) (v := p ++ v) (s := s) (by simp [hp, hv]) (by rw [h])
    exact (List.infix_append p v []).trans (by simpa using hpre.isInfix)

/-- Splitting a concatenation of words, each starting with `τ` and containing no other `τ`, at
an occurrence of `τ`. -/
theorem flatten_split {τ : α} {ws : List (List α)}
    (hws : ∀ x ∈ ws, ∃ y, x = τ :: y ∧ τ ∉ y) {p s : List α}
    (h : ws.flatten = p ++ τ :: s) :
    ∃ c, ∃ hc : c < ws.length, p = (ws.take c).flatten ∧ τ :: s = (ws.drop c).flatten := by
  induction ws generalizing p with
  | nil => simp at h
  | cons x ws ih =>
    obtain ⟨y, rfl, hy⟩ := hws x (by simp)
    rw [List.flatten_cons] at h
    rcases p with _ | ⟨b, p'⟩
    · exact ⟨0, by simp, by simp, by simpa using h.symm⟩
    · simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rcases List.append_eq_append_iff.1 h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
      · obtain ⟨c, hc, e1, e2⟩ := ih (fun z hz => hws z (by simp [hz])) h2
        refine ⟨c + 1, by simp [hc], ?_, ?_⟩
        · rw [h1, e1]; simp
        · rw [e2]; simp
      · rcases c' with _ | ⟨d, c''⟩
        · simp only [List.append_nil] at h1
          simp only [List.nil_append] at h2
          have hne : ws ≠ [] := by rintro rfl; simp at h2
          exact ⟨1, by simp; exact List.length_pos_of_ne_nil hne, by simp [h1],
            by simpa using h2⟩
        · simp only [List.cons_append, List.cons.injEq] at h2
          rw [h1, ← h2.1] at hy
          simp at hy

end Red
