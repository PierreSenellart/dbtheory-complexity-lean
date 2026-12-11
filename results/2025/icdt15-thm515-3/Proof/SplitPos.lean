import Mathlib

/-!
# Splitting lists, positionally

`List.splitOnP` commutes with `List.map`, and on a strictly increasing list the
segments closed by delimiters are filters of the list.
-/

namespace PF

namespace SP

theorem modifyHead_map {α β : Type*} (f : α → β) (x : α) (S : List (List α)) :
    (S.map (List.map f)).modifyHead (List.cons (f x)) = (S.modifyHead (List.cons x)).map (List.map f) := by
  cases S <;> simp

theorem splitOnP_map {α β : Type*} (f : α → β) (p : β → Bool) (l : List α) :
    (l.map f).splitOnP p = (l.splitOnP (p ∘ f)).map (List.map f) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.splitOnP_cons_eq_ite_modifyHead, List.splitOnP_cons_eq_ite_modifyHead, ih]
    simp only [Function.comp]
    split_ifs
    · simp
    · exact modifyHead_map f x _

theorem dropLast_modifyHead {α : Type*} (g : α → α) (S : List α) (hS : S ≠ []) :
    (S.modifyHead g).dropLast = S.dropLast.modifyHead g := by
  match S, hS with
  | [a], _ => simp
  | a :: b :: S, _ => simp [List.dropLast_cons_of_ne_nil]

variable {α : Type*} [LinearOrder α]

open Classical in
/-- The segment closed by the delimiter `d`. -/
noncomputable def seg (l : List α) (p : α → Bool) (d : α) : List α :=
  l.filter fun i => decide (i < d ∧ p i = false ∧ ∀ j ∈ l, p j = true → ¬ (i < j ∧ j < d))

theorem mem_seg {l : List α} {p : α → Bool} {d i : α} :
    i ∈ seg l p d ↔ i ∈ l ∧ i < d ∧ p i = false ∧ ∀ j ∈ l, p j = true → ¬ (i < j ∧ j < d) := by
  classical
  simp [seg]

theorem seg_cons (p : α → Bool) (x : α) (l : List α) (hx : ∀ i ∈ l, x < i) (d : α) :
    seg (x :: l) p d = if (x < d ∧ p x = false ∧ ∀ j ∈ x :: l, p j = true → ¬ (x < j ∧ j < d))
      then x :: seg l p d else seg l p d := by
  classical
  unfold seg
  rw [List.filter_cons]
  have hcongr : (l.filter fun i => decide (i < d ∧ p i = false ∧
      ∀ j ∈ x :: l, p j = true → ¬ (i < j ∧ j < d))) =
      l.filter fun i => decide (i < d ∧ p i = false ∧ ∀ j ∈ l, p j = true → ¬ (i < j ∧ j < d)) := by
    refine List.filter_congr fun i hi => ?_
    refine decide_eq_decide.mpr (and_congr_right fun _ => and_congr_right fun _ => ?_)
    constructor
    · exact fun h j hj => h j (List.mem_cons_of_mem _ hj)
    · intro h j hj hpj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact fun h' => lt_asymm h'.1 (hx i hi)
      · exact h j hj hpj
  rw [hcongr]
  by_cases hc : (x < d ∧ p x = false ∧ ∀ j ∈ x :: l, p j = true → ¬ (x < j ∧ j < d))
  · rw [if_pos (decide_eq_true hc), if_pos hc]
  · rw [if_neg (by simpa using hc), if_neg hc]

/-- **The segments of a strictly increasing list.** -/
theorem dropLast_splitOnP (p : α → Bool) :
    ∀ (l : List α), l.Pairwise (· < ·) → (l.splitOnP p).dropLast = (l.filter p).map (seg l p) := by
  classical
  intro l
  induction l with
  | nil => intro _; simp
  | cons x l ih =>
    intro hl
    rw [List.pairwise_cons] at hl
    obtain ⟨hx, hl⟩ := hl
    rw [List.splitOnP_cons_eq_ite_modifyHead]
    by_cases hpx : p x = true
    · rw [if_pos hpx, List.dropLast_cons_of_ne_nil (List.splitOnP_ne_nil _ _), ih hl,
        List.filter_cons_of_pos hpx, List.map_cons]
      congr 1
      · rw [seg_cons p x l hx, if_neg (by simp [hpx])]
        symm
        rw [List.eq_nil_iff_forall_not_mem]
        intro i hi
        rw [mem_seg] at hi
        exact lt_asymm hi.2.1 (hx i hi.1)
      · refine List.map_congr_left fun d hd => ?_
        rw [seg_cons p x l hx, if_neg (by simp [hpx])]
    · rw [if_neg hpx, dropLast_modifyHead _ _ (List.splitOnP_ne_nil _ _), ih hl,
        List.filter_cons_of_neg hpx]
      rcases hf : l.filter p with _ | ⟨d₀, ds⟩
      · rfl
      · have hd₀ : d₀ ∈ l ∧ p d₀ = true := List.mem_filter.mp (hf ▸ List.mem_cons_self)
        have hpw : (l.filter p).Pairwise (· < ·) := hl.filter p
        rw [hf, List.pairwise_cons] at hpw
        have hfirst : ∀ j ∈ l, p j = true → d₀ ≤ j := by
          intro j hj hpj
          have hjf : j ∈ l.filter p := List.mem_filter.mpr ⟨hj, hpj⟩
          rw [hf] at hjf
          rcases List.mem_cons.mp hjf with rfl | hjd
          · exact le_refl _
          · exact le_of_lt (hpw.1 j hjd)
        simp only [List.map_cons, List.modifyHead_cons]
        congr 1
        · rw [seg_cons p x l hx, if_pos]
          refine ⟨hx d₀ hd₀.1, by simpa using hpx, fun j hj' hpj => ?_⟩
          rcases List.mem_cons.mp hj' with rfl | hj'
          · exact absurd hpj hpx
          · exact fun h => absurd (hfirst j hj' hpj) (not_le.mpr h.2)
        · refine List.map_congr_left fun d hd => ?_
          rw [seg_cons p x l hx, if_neg]
          rintro ⟨-, -, h⟩
          exact h d₀ (List.mem_cons_of_mem _ hd₀.1) hd₀.2 ⟨hx d₀ hd₀.1, hpw.1 d hd⟩

end SP

end PF
