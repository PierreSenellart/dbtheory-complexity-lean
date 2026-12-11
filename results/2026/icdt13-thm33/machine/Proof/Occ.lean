import Proof.Parser
import Proof.Events

/-!
# Events of number occurrences
-/

namespace Proof

section FlatMap

variable {γ β : Type} (f : γ → List β) (l : List γ)

/-- The offset of block `i` in `l.flatMap f`. -/
def offB (i : ℕ) : ℕ := ((l.take i).map (fun x => (f x).length)).sum

variable {f l}

theorem offB_succ {i : ℕ} (hi : i < l.length) : offB f l (i + 1) = offB f l i + (f l[i]).length := by
  unfold offB
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append]
  simp

theorem offB_mono {i i' : ℕ} (h : i ≤ i') : offB f l i ≤ offB f l i' := by
  unfold offB
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, List.map_append, List.sum_append]
  omega

theorem offB_length : offB f l l.length = (l.flatMap f).length := by
  unfold offB
  rw [List.take_length, List.length_flatMap]

theorem flatMap_getElem? {i t : ℕ} (hi : i < l.length) (ht : t < (f l[i]).length) :
    (l.flatMap f)[offB f l i + t]? = (f l[i])[t]? := by
  have hl : l.flatMap f = (l.take i).flatMap f ++ (f l[i] ++ (l.drop (i + 1)).flatMap f) := by
    rw [← List.flatMap_cons, List.getElem_cons_drop, ← List.flatMap_append,
      List.take_append_drop]
  have hlen : ((l.take i).flatMap f).length = offB f l i := by
    unfold offB; rw [List.length_flatMap]
  rw [hl, List.getElem?_append_right (by omega), hlen,
    Nat.add_sub_cancel_left, List.getElem?_append_left ht]

theorem flatMap_decomp {j : ℕ} (hj : j < (l.flatMap f).length) :
    ∃ i, ∃ hi : i < l.length, ∃ t, t < (f l[i]).length ∧ j = offB f l i + t := by
  classical
  have hex : ∃ i, j < offB f l (i + 1) := ⟨l.length, by
    have := offB_mono (f := f) (l := l) (show l.length ≤ l.length + 1 by omega)
    rw [offB_length] at this; omega⟩
  let i := Nat.find hex
  have h1 : j < offB f l (i + 1) := Nat.find_spec hex
  have h2 : offB f l i ≤ j := by
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [h]; simp [offB]
    · have := Nat.find_min hex (show i - 1 < i by omega)
      rw [show i - 1 + 1 = i by omega] at this; omega
  have hi : i < l.length := by
    by_contra hc
    have e2 : offB f l i = offB f l l.length := by
      unfold offB; rw [List.take_of_length_le (by omega), List.take_length]
    rw [e2, offB_length] at h2
    omega
  rw [offB_succ hi] at h1
  exact ⟨i, hi, j - offB f l i, by omega, by omega⟩

theorem offB_unique {i i' t t' : ℕ} (hi : i < l.length) (hi' : i' < l.length)
    (ht : t < (f l[i]).length) (ht' : t' < (f l[i']).length)
    (h : offB f l i + t = offB f l i' + t') : i = i' ∧ t = t' := by
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · have := offB_mono (f := f) (l := l) (show i + 1 ≤ i' by omega)
    rw [offB_succ hi] at this; omega
  · subst heq; omega
  · have := offB_mono (f := f) (l := l) (show i' + 1 ≤ i by omega)
    rw [offB_succ hi'] at this; omega

end FlatMap

/-! ### Events of numbers -/

/-- The kind of an event. -/
def Ev.kind : Ev → Kind
  | .data k _ _ => k
  | .fin k _ => k

/-- The first-flag of an event. -/
def Ev.first : Ev → Bool
  | .data _ f _ => f
  | .fin _ f => f

/-- Whether an event is a data event. -/
def Ev.isData : Ev → Bool
  | .data .. => true
  | .fin .. => false

@[simp] theorem length_natEvs (k : Kind) (s : Bool) (l : List Bool) :
    (natEvs k s l).length = l.length + 1 := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih => simp [natEvs, ih]

theorem natEvs_getElem (k : Kind) (s : Bool) (l : List Bool) (t : ℕ)
    (ht : t < (natEvs k s l).length) :
    (natEvs k s l)[t] = if h : t < l.length then .data k (!s && t == 0) l[t]
      else .fin k (!s && l.isEmpty) := by
  induction l generalizing s t with
  | nil =>
    simp only [length_natEvs, List.length_nil] at ht
    obtain rfl : t = 0 := by omega
    simp [natEvs]
  | cons b l ih =>
    cases t with
    | zero => simp [natEvs]
    | succ t =>
      simp only [natEvs, List.getElem_cons_succ]
      rw [ih]
      simp only [List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ,
        Bool.not_true, Bool.false_and, List.isEmpty_cons]
      split <;> simp

theorem blk_ne (o : Kind × ℕ) : (blk o).length = o.2.bits.length + 1 := by
  simp [blk]

end Proof
