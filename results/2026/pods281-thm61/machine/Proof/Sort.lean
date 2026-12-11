import Proof.Defs

/-! # `sortW` computes `Finset.sort` -/

namespace Thm61

theorem rank_eq (L : List (List Bool)) (w : List Bool) :
    rank L w = L.countP (fun w' => decide (w' < w)) := by
  unfold rank
  congr 1
  funext w'
  rcases lt_or_ge w' w with h | h
  · simp [h, not_le.2 h]
  · simp [h, not_lt.2 h]

theorem countP_lt_countP {α : Type*} {L : List α} {p q : α → Bool}
    (h : ∀ x ∈ L, p x = true → q x = true) {x : α} (hx : x ∈ L) (hq : q x = true)
    (hp : p x = false) : L.countP p < L.countP q := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    have hmono : L.countP p ≤ L.countP q :=
      List.countP_mono_left fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.countP_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [hq, hp]; omega
    · have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) hx
      by_cases hpa : p a = true
      · have hqa := h a List.mem_cons_self hpa
        simp only [hpa, hqa, ite_true]; omega
      · simp only [Bool.not_eq_true] at hpa
        simp only [hpa, Bool.false_eq_true, ite_false, Nat.add_zero]
        omega

theorem rank_lt {L : List (List Bool)} {w₁ w₂ : List Bool} (h : w₁ < w₂) (hw : w₁ ∈ L) :
    rank L w₁ < rank L w₂ := by
  rw [rank_eq, rank_eq]
  exact countP_lt_countP (fun x _ hx => by simp at hx ⊢; exact lt_trans hx h) hw
    (by simpa using h) (by simp)

theorem rank_mono (L : List (List Bool)) {w₁ w₂ : List Bool} (h : w₁ ≤ w₂) :
    rank L w₁ ≤ rank L w₂ := by
  rw [rank_eq, rank_eq]
  exact List.countP_mono_left fun x _ hx => by simp at hx ⊢; exact lt_of_lt_of_le hx h

theorem rank_lt_length {L : List (List Bool)} {w : List Bool} (hw : w ∈ L) :
    rank L w < L.length := by
  rw [rank_eq]
  calc _ < L.countP (fun _ => true) := countP_lt_countP (fun _ _ _ => rfl) hw rfl (by simp)
    _ = L.length := congrFun List.countP_true L

theorem rank_inj {L : List (List Bool)} {w₁ w₂ : List Bool} (h₁ : w₁ ∈ L) (h₂ : w₂ ∈ L)
    (h : rank L w₁ = rank L w₂) : w₁ = w₂ := by
  rcases lt_trichotomy w₁ w₂ with hl | he | hl
  · exact absurd h (rank_lt hl h₁).ne
  · exact he
  · exact absurd h (rank_lt hl h₂).ne'

theorem mem_block {L : List (List Bool)} {i : ℕ} {x : List Bool}
    (hx : x ∈ (L.filter (fun w => decide (rank L w = i))).take 1) : x ∈ L ∧ rank L x = i := by
  have := List.mem_of_mem_take hx
  simpa using this

theorem mem_sortW {L : List (List Bool)} {w : List Bool} : w ∈ sortW L ↔ w ∈ L := by
  unfold sortW
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i, -, hi⟩
    exact (mem_block hi).1
  · intro hw
    refine ⟨rank L w, List.mem_range.2 (rank_lt_length hw), ?_⟩
    have hmem : w ∈ L.filter (fun x => decide (rank L x = rank L w)) := by simp [hw]
    rcases hl : L.filter (fun x => decide (rank L x = rank L w)) with _ | ⟨a, t⟩
    · simp [hl] at hmem
    · have ha : a ∈ L.filter (fun x => decide (rank L x = rank L w)) := by simp [hl]
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      rw [rank_inj ha.1 hw ha.2]
      simp

theorem pairwise_take_one {α : Type*} {R : α → α → Prop} (l : List α) :
    (l.take 1).Pairwise R := by
  rcases l with _ | ⟨a, t⟩ <;> simp

theorem sortW_pairwise (L : List (List Bool)) : (sortW L).Pairwise (· < ·) := by
  unfold sortW
  rw [List.pairwise_flatMap]
  refine ⟨fun _ _ => pairwise_take_one _, ?_⟩
  refine (List.pairwise_lt_range (n := L.length)).imp_of_mem ?_
  intro i j _ _ hij x hx y hy
  obtain ⟨hxL, rfl⟩ := mem_block hx
  obtain ⟨hyL, rfl⟩ := mem_block hy
  by_contra hxy
  have := rank_mono L (not_lt.1 hxy)
  omega

theorem sortW_eq (L : List (List Bool)) : sortW L = L.toFinset.sort (· ≤ ·) := by
  have hnd : (sortW L).Nodup := (sortW_pairwise L).imp ne_of_lt
  have hs : (sortW L).toFinset = L.toFinset := by
    ext w
    simp [mem_sortW]
  rw [← hs]
  exact ((List.toFinset_sort _ hnd).2 ((sortW_pairwise L).imp le_of_lt)).symm

end Thm61
