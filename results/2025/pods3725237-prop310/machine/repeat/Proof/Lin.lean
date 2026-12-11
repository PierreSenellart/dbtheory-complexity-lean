import Problem

/-!
# Linear patterns and their NFAs

A *pattern* is a list of items `(L, S)` of letter sets; it denotes the concatenation of the
languages `L* S`. A union of patterns is compiled into an `NFAData` whose states are
`r * W + i` (pattern `r`, position `i`), for a bound `W` on the lengths of the patterns.
-/

open Problem

namespace Proof

/-- An item `(L, S)` denotes `L* S`. -/
abbrev Item := List ℕ × List ℕ

/-- The language of a pattern. -/
def LinLang : List Item → List ℕ → Prop
  | [], w => w = []
  | (L, S) :: p, w => ∃ u a v, w = u ++ a :: v ∧ (∀ x ∈ u, x ∈ L) ∧ a ∈ S ∧ LinLang p v

/-! ## Runs of an `NFAData` -/

/-- A run of an NFA from a state to a state reading a word. -/
inductive Run (A : NFAData) : ℕ → List ℕ → ℕ → Prop
  | nil (q : ℕ) : Run A q [] q
  | cons {q a q' w q''} : (q, a, q') ∈ A.trans → Run A q' w q'' → Run A q (a :: w) q''

lemma mem_evalFrom_iff (A : NFAData) (S : Set ℕ) (w : List ℕ) (q : ℕ) :
    q ∈ A.toNFA.evalFrom S w ↔ ∃ q0 ∈ S, Run A q0 w q := by
  induction w generalizing S with
  | nil =>
    rw [NFA.evalFrom_nil]
    constructor
    · intro h; exact ⟨q, h, Run.nil q⟩
    · rintro ⟨q0, h0, hr⟩; cases hr; exact h0
  | cons a w ih =>
    rw [NFA.evalFrom_cons, ih]
    constructor
    · rintro ⟨q1, h1, hr⟩
      obtain ⟨q0, h0, hstep⟩ := NFA.mem_stepSet.mp h1
      exact ⟨q0, h0, Run.cons hstep hr⟩
    · rintro ⟨q0, h0, hr⟩
      cases hr with
      | cons hstep hr => exact ⟨_, NFA.mem_stepSet.mpr ⟨q0, h0, hstep⟩, hr⟩

lemma mem_lang_iff (A : NFAData) (w : List ℕ) :
    w ∈ A.lang ↔ ∃ q0 ∈ A.initial, ∃ qf ∈ A.final, Run A q0 w qf := by
  rw [NFAData.lang, NFA.mem_accepts]
  constructor
  · rintro ⟨qf, hf, h⟩
    obtain ⟨q0, h0, hr⟩ := (mem_evalFrom_iff A _ w qf).mp h
    exact ⟨q0, h0, qf, hf, hr⟩
  · rintro ⟨q0, h0, qf, hf, hr⟩
    exact ⟨qf, hf, (mem_evalFrom_iff A _ w qf).mpr ⟨q0, h0, hr⟩⟩

/-! ## Unfolding the pattern languages -/

lemma linLang_nil (w : List ℕ) : LinLang [] w ↔ w = [] := Iff.rfl

lemma linLang_cons_nil (L S : List ℕ) (p : List Item) : ¬ LinLang ((L, S) :: p) [] := by
  rintro ⟨u, a, v, h, -⟩
  simp at h

lemma linLang_cons_cons (L S : List ℕ) (p : List Item) (a : ℕ) (w : List ℕ) :
    LinLang ((L, S) :: p) (a :: w) ↔
      (a ∈ L ∧ LinLang ((L, S) :: p) w) ∨ (a ∈ S ∧ LinLang p w) := by
  constructor
  · rintro ⟨u, b, v, h, hu, hb, hv⟩
    cases u with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨hb, hv⟩
    | cons x u =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl ⟨hu _ (by simp), u, b, v, rfl, fun y hy => hu y (by simp [hy]), hb, hv⟩
  · rintro (⟨ha, u, b, v, rfl, hu, hb, hv⟩ | ⟨ha, hw⟩)
    · exact ⟨a :: u, b, v, rfl, fun y hy => by
        simp only [List.mem_cons] at hy; rcases hy with rfl | hy; exacts [ha, hu y hy], hb, hv⟩
    · exact ⟨[], a, w, rfl, by simp, ha, hw⟩

/-! ## The NFA of a union of patterns -/

/-- The transitions of pattern number `r`. -/
def patTrans (W r : ℕ) (p : List Item) : List (ℕ × ℕ × ℕ) :=
  (List.range p.length).flatMap fun i =>
    ((p.getD i ([], [])).1.map fun a => (r * W + i, a, r * W + i)) ++
    ((p.getD i ([], [])).2.map fun a => (r * W + i, a, r * W + (i + 1)))

/-- The NFA of a union of patterns, all of length less than `W`. -/
def linNFA (W : ℕ) (pats : List (List Item)) : NFAData where
  initial := (List.range pats.length).map fun r => r * W
  final := (List.range pats.length).map fun r => r * W + (pats.getD r []).length
  trans := (List.range pats.length).flatMap fun r => patTrans W r (pats.getD r [])

section LinNFA

variable {W : ℕ} {pats : List (List Item)}

lemma state_inj {r i r' i' : ℕ} (hi : i < W) (hi' : i' < W) (h : r * W + i = r' * W + i') :
    r = r' ∧ i = i' := by
  have hW : 0 < W := by omega
  have h1 : (r * W + i) / W = r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hi]; simp
  have h2 : (r' * W + i') / W = r' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hi']; simp
  have hr : r = r' := by rw [← h1, ← h2, h]
  subst hr
  exact ⟨rfl, by omega⟩

lemma mem_linNFA_trans (hW : ∀ p ∈ pats, p.length < W) {r i : ℕ} (hr : r < pats.length)
    (hi : i ≤ (pats.getD r []).length) {a q' : ℕ} :
    (r * W + i, a, q') ∈ (linNFA W pats).trans ↔ i < (pats.getD r []).length ∧
      ((a ∈ ((pats.getD r []).getD i ([], [])).1 ∧ q' = r * W + i) ∨
       (a ∈ ((pats.getD r []).getD i ([], [])).2 ∧ q' = r * W + (i + 1))) := by
  have hWr : ∀ r < pats.length, (pats.getD r []).length < W := fun r hr => by
    rw [List.getD_eq_getElem _ _ hr]; exact hW _ (List.getElem_mem hr)
  simp only [linNFA, patTrans, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨r', hr', i', hi', (⟨b, hb, he⟩ | ⟨b, hb, he⟩)⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl, h3⟩ := he
      obtain ⟨rfl, rfl⟩ := state_inj (by have := hWr r' hr'; omega) (by have := hWr r hr; omega) h1
      exact ⟨hi', Or.inl ⟨hb, h3.symm⟩⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl, h3⟩ := he
      obtain ⟨rfl, rfl⟩ := state_inj (by have := hWr r' hr'; omega) (by have := hWr r hr; omega) h1
      exact ⟨hi', Or.inr ⟨hb, h3.symm⟩⟩
  · rintro ⟨hi', (⟨hb, rfl⟩ | ⟨hb, rfl⟩)⟩
    · exact ⟨r, hr, i, hi', Or.inl ⟨a, hb, rfl⟩⟩
    · exact ⟨r, hr, i, hi', Or.inr ⟨a, hb, rfl⟩⟩

lemma run_linNFA (hW : ∀ p ∈ pats, p.length < W) {r : ℕ} (hr : r < pats.length) (w : List ℕ) :
    ∀ i ≤ (pats.getD r []).length,
      ((∃ qf ∈ (linNFA W pats).final, Run (linNFA W pats) (r * W + i) w qf) ↔
        LinLang ((pats.getD r []).drop i) w) := by
  have hWr : ∀ r < pats.length, (pats.getD r []).length < W := fun r hr => by
    rw [List.getD_eq_getElem _ _ hr]; exact hW _ (List.getElem_mem hr)
  have hfin : ∀ i ≤ (pats.getD r []).length,
      (r * W + i ∈ (linNFA W pats).final ↔ i = (pats.getD r []).length) := by
    intro i hi
    simp only [linNFA, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨r', hr', he⟩
      have := state_inj (by have := hWr r' hr'; omega) (by have := hWr r hr; omega) he
      obtain ⟨rfl, h2⟩ := this
      exact h2.symm
    · rintro rfl; exact ⟨r, hr, rfl⟩
  induction w with
  | nil =>
    intro i hi
    constructor
    · rintro ⟨qf, hf, hrun⟩
      cases hrun
      have := (hfin i hi).mp hf
      subst this
      simp [LinLang]
    · intro h
      rcases Nat.lt_or_ge i (pats.getD r []).length with h1 | h1
      · rw [List.drop_eq_getElem_cons h1] at h
        exact absurd h (linLang_cons_nil _ _ _)
      · exact ⟨_, (hfin i hi).mpr (by omega), Run.nil _⟩
  | cons a w ih =>
    intro i hi
    constructor
    · rintro ⟨qf, hf, hrun⟩
      cases hrun with
      | cons hstep hrun =>
        rw [mem_linNFA_trans hW hr hi] at hstep
        obtain ⟨hil, hst⟩ := hstep
        rw [List.drop_eq_getElem_cons hil, linLang_cons_cons]
        have hget : (pats.getD r []).getD i ([], []) = (pats.getD r [])[i] :=
          List.getD_eq_getElem _ _ hil
        rw [hget] at hst
        rcases hst with ⟨ha, rfl⟩ | ⟨ha, rfl⟩
        · left
          refine ⟨ha, ?_⟩
          have := (ih i hi).mp ⟨qf, hf, hrun⟩
          rwa [List.drop_eq_getElem_cons hil] at this
        · right
          exact ⟨ha, (ih (i + 1) hil).mp ⟨qf, hf, hrun⟩⟩
    · intro h
      rcases Nat.lt_or_ge i (pats.getD r []).length with hil | hil
      · rw [List.drop_eq_getElem_cons hil, linLang_cons_cons] at h
        have hget : (pats.getD r []).getD i ([], []) = (pats.getD r [])[i] :=
          List.getD_eq_getElem _ _ hil
        rcases h with ⟨ha, hw⟩ | ⟨ha, hw⟩
        · obtain ⟨qf, hf, hrun⟩ := (ih i hi).mpr (by rwa [List.drop_eq_getElem_cons hil])
          refine ⟨qf, hf, Run.cons ?_ hrun⟩
          rw [mem_linNFA_trans hW hr hi, hget]
          exact ⟨hil, Or.inl ⟨ha, rfl⟩⟩
        · obtain ⟨qf, hf, hrun⟩ := (ih (i + 1) hil).mpr hw
          refine ⟨qf, hf, Run.cons ?_ hrun⟩
          rw [mem_linNFA_trans hW hr hi, hget]
          exact ⟨hil, Or.inr ⟨ha, rfl⟩⟩
      · have : i = (pats.getD r []).length := by omega
        subst this
        simp [LinLang] at h

/-- **Language of the NFA of a union of patterns.** -/
theorem mem_linNFA (hW : ∀ p ∈ pats, p.length < W) (w : List ℕ) :
    w ∈ (linNFA W pats).lang ↔ ∃ p ∈ pats, LinLang p w := by
  rw [mem_lang_iff]
  constructor
  · rintro ⟨q0, h0, qf, hf, hrun⟩
    simp only [linNFA, List.mem_map, List.mem_range] at h0
    obtain ⟨r, hr, rfl⟩ := h0
    have := (run_linNFA hW hr w 0 (Nat.zero_le _)).mp ⟨qf, hf, by simpa using hrun⟩
    refine ⟨pats.getD r [], ?_, by simpa using this⟩
    rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
  · rintro ⟨p, hp, hw⟩
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hp
    have hget : pats.getD r [] = pats[r] := List.getD_eq_getElem _ _ hr
    obtain ⟨qf, hf, hrun⟩ := (run_linNFA hW hr w 0 (Nat.zero_le _)).mpr (by rw [hget]; simpa using hw)
    refine ⟨r * W, ?_, qf, hf, by simpa using hrun⟩
    simp only [linNFA, List.mem_map, List.mem_range]
    exact ⟨r, hr, rfl⟩

end LinNFA

/-! ## Algebra of pattern languages -/

lemma linLang_append (p q : List Item) (w : List ℕ) :
    LinLang (p ++ q) w ↔ ∃ u v, w = u ++ v ∧ LinLang p u ∧ LinLang q v := by
  induction p generalizing w with
  | nil =>
    simp only [List.nil_append, LinLang]
    constructor
    · intro h; exact ⟨[], w, rfl, rfl, h⟩
    · rintro ⟨u, v, rfl, rfl, hv⟩; simpa using hv
  | cons it p ih =>
    obtain ⟨L, S⟩ := it
    simp only [List.cons_append, LinLang]
    constructor
    · rintro ⟨u, a, v, rfl, hu, ha, hv⟩
      obtain ⟨v1, v2, rfl, h1, h2⟩ := (ih v).mp hv
      exact ⟨u ++ a :: v1, v2, by simp, ⟨u, a, v1, rfl, hu, ha, h1⟩, h2⟩
    · rintro ⟨u', v', rfl, ⟨u, a, v, rfl, hu, ha, hv⟩, h2⟩
      exact ⟨u, a, v ++ v', by simp, hu, ha, (ih _).mpr ⟨v, v', rfl, hv, h2⟩⟩

/-- A pattern without loops. -/
def fixedPat (l : List (List ℕ)) : List Item := l.map fun S => ([], S)

lemma linLang_fixed (l : List (List ℕ)) (w : List ℕ) :
    LinLang (fixedPat l) w ↔ w.length = l.length ∧ ∀ i (h : i < w.length) (h' : i < l.length),
      w[i] ∈ l[i] := by
  induction l generalizing w with
  | nil => simp [fixedPat, LinLang, List.length_eq_zero_iff]
  | cons S l ih =>
    simp only [fixedPat, List.map_cons, LinLang] at ih ⊢
    constructor
    · rintro ⟨u, a, v, rfl, hu, ha, hv⟩
      have hu' : u = [] := by
        cases u with
        | nil => rfl
        | cons x u => exact absurd (hu x (by simp)) (by simp)
      subst hu'
      obtain ⟨h1, h2⟩ := (ih v).mp hv
      refine ⟨by simp [h1], fun i h h' => ?_⟩
      rcases i with _ | i
      · simpa using ha
      · simpa using h2 i (by simpa using h) (by simpa using h')
    · rintro ⟨h1, h2⟩
      cases w with
      | nil => simp at h1
      | cons a v =>
        have ha : a ∈ S := by
          have := h2 0 (by simp) (by simp)
          simpa using this
        have hv : LinLang (List.map (fun S => (([] : List ℕ), S)) l) v := by
          refine (ih v).mpr ⟨by simpa using h1, fun i h h' => ?_⟩
          have := h2 (i + 1) (by simpa using h) (by simpa using h')
          simpa using this
        exact ⟨[], a, v, rfl, by simp, ha, hv⟩

lemma linLang_single (L S : List ℕ) (w : List ℕ) :
    LinLang [(L, S)] w ↔ ∃ u a, w = u ++ [a] ∧ (∀ x ∈ u, x ∈ L) ∧ a ∈ S := by
  simp only [LinLang]
  constructor
  · rintro ⟨u, a, v, rfl, hu, ha, rfl⟩; exact ⟨u, a, rfl, hu, ha⟩
  · rintro ⟨u, a, rfl, hu, ha⟩; exact ⟨u, a, [], rfl, hu, ha, rfl⟩

end Proof
