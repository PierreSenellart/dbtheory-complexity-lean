import Proof.Construction

/-! List-level facts about the constructed bit lists. -/

namespace Proof

open Cslib.Complexity

/-- Indicator bit list of a finite set of naturals, over the positions `0, …, V - 1`. -/
def vp (V : ℕ) (S : Finset ℕ) : List Bool := (List.range V).map fun i => decide (i ∈ S)

@[simp] theorem length_vp (V : ℕ) (S : Finset ℕ) : (vp V S).length = V := by simp [vp]

theorem getD_vp (V : ℕ) (S : Finset ℕ) (i : ℕ) (hi : i < V) :
    (vp V S).getD i false = decide (i ∈ S) := by
  simp [vp, List.getD_eq_getElem?_getD, hi]

@[simp] theorem length_onehot (M p : ℕ) (hp : p < M) : (onehot M p).length = M := by
  simp [onehot]; omega

theorem getD_onehot (M p i : ℕ) (hp : p < M) : (onehot M p).getD i false = decide (i = p) := by
  unfold onehot
  rcases lt_trichotomy i p with h | rfl | h
  · rw [List.getD_append _ _ _ _ (by simpa using h)]
    simp [List.getD_eq_getElem?_getD, h, h.ne]
  · rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_replicate]
    obtain ⟨j, hj⟩ : ∃ j, i - p = j + 1 := ⟨i - p - 1, by omega⟩
    rw [hj]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_replicate]
    have : i ≠ p := by omega
    simp only [this, decide_false]
    split_ifs <;> rfl

/-- The bit list of a slot vector. -/
theorem getD_onehot_append (M V p : ℕ) (S : Finset ℕ) (hp : p < M) (i : ℕ) (hi : i < M + V) :
    (onehot M p ++ vp V S).getD i false = decide (i = p ∨ (M ≤ i ∧ i - M ∈ S)) := by
  by_cases h : i < M
  · rw [List.getD_append _ _ _ _ (by simpa [hp] using h), getD_onehot _ _ _ hp]
    simp; omega
  · rw [List.getD_append_right _ _ _ _ (by simp [hp]; omega), length_onehot _ _ hp,
      getD_vp _ _ _ (by omega)]
    simp only [decide_eq_decide]
    constructor
    · intro h'; exact Or.inr ⟨by omega, h'⟩
    · rintro (h' | ⟨-, h'⟩)
      · omega
      · exact h'

/-- Lexicographic order: a slot vector with a later slot is smaller. -/
theorem replicate_lt (p : ℕ) (A B : List Bool) :
    List.replicate p false ++ false :: A < List.replicate p false ++ true :: B := by
  induction p with
  | zero => simp [List.cons_lt_cons_iff]
  | succ p ih => simp [List.replicate_succ, ih]

theorem onehot_lt (M p q : ℕ) (hpq : p < q) (u w : List Bool) :
    onehot M q ++ u < onehot M p ++ w := by
  unfold onehot
  have : List.replicate q false = List.replicate p false ++ false :: List.replicate (q - p - 1) false := by
    rw [← List.replicate_succ, ← List.replicate_add]; congr 1; omega
  rw [this]
  simp only [List.append_assoc, List.cons_append]
  exact replicate_lt p _ _

theorem pairwise_zipIdx {α : Type*} (l : List α) (n : ℕ) :
    l.zipIdx n |>.Pairwise (fun a b => a.2 < b.2) := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    rw [List.zipIdx_cons, List.pairwise_cons]
    refine ⟨fun b hb => ?_, ih (n + 1)⟩
    rw [List.zipIdx_eq_zip_range'] at hb
    have := List.of_mem_zip hb
    have := List.mem_range'.1 this.2
    omega

theorem mem_desc2 {a b x : List Bool} : x ∈ desc2 a b ↔ x = a ∨ x = b := by
  unfold desc2; split_ifs <;> simp [or_comm]

theorem pairwise_desc2 {a b : List Bool} (h : a ≠ b) :
    (desc2 a b).Pairwise (fun x y => y < x) := by
  unfold desc2
  split_ifs with hab
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    exact lt_of_le_of_ne (by simpa using hab) h
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    exact lt_of_not_ge (by simpa using hab)

/-- `getD` in a list where every entry is repeated `r + 1` times. -/
theorem getD_flatMap_replicate {α : Type*} (l : List α) (r p : ℕ) (d : α) :
    (l.flatMap fun c => List.replicate (r + 1) c).getD p d = l.getD (p / (r + 1)) d := by
  induction l generalizing p with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons]
    by_cases hp : p < r + 1
    · rw [List.getD_append _ _ _ _ (by simpa using hp), Nat.div_eq_of_lt hp]
      simp [List.getD_eq_getElem?_getD, hp]
    · rw [List.getD_append_right _ _ _ _ (by simp; omega), ih]
      simp only [List.length_replicate]
      have : p / (r + 1) = (p - (r + 1)) / (r + 1) + 1 := by
        have h1 : p = (p - (r + 1)) + (r + 1) := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_div_right _ (by omega)]
      rw [this]
      simp

theorem length_flatMap_replicate {α : Type*} (l : List α) (r : ℕ) :
    (l.flatMap fun c => List.replicate (r + 1) c).length = (r + 1) * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]; ring

end Proof
