import Proof.Defs
import Proof.Rank

/-! The row layout of the query matrix and the counting of zero rows. -/

namespace Thm16

open Problem

/-- Row `i` is a test row: a clause row (`i < 4n`, even) or a `Y` row. -/
def isTest (n i : ℕ) : Prop :=
  (i < 4 * n ∧ i % 2 = 0) ∨ (4 * n + 1 ≤ i ∧ i < 4 * n + 1 + 2 * pp n ∧ (i - 4 * n - 1) % 2 = 0)

instance (n : ℕ) : DecidablePred (isTest n) := fun i => by unfold isTest; infer_instance

/-- Closed form of the number of non-test rows below `x`. -/
def ntf (n x : ℕ) : ℕ :=
  if x ≤ 4 * n then x / 2
  else if x ≤ 4 * n + 1 + 2 * pp n then 2 * n + 1 + (x - 4 * n - 1) / 2
  else 2 * n + 1 + pp n + (x - 4 * n - 1 - 2 * pp n)

theorem card_nontest (n x : ℕ) :
    ((Finset.range x).filter fun j => ¬isTest n j).card = ntf n x := by
  induction x with
  | zero => simp [ntf]
  | succ x ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [ih]
      unfold isTest at h; unfold ntf
      split_ifs <;> omega
    · rw [Finset.card_insert_of_notMem (by simp), ih]
      unfold isTest at h; unfold ntf
      split_ifs <;> omega

theorem card_test (n x : ℕ) :
    ((Finset.range x).filter fun j => isTest n j).card = x - ntf n x := by
  have := Finset.card_filter_add_card_filter_not (s := Finset.range x) (p := fun j => isTest n j)
  rw [card_nontest, Finset.card_range] at this
  omega

theorem NN_eq (n : ℕ) : NN n = 6 * n + 3 * pp n + 1 := by unfold NN MM; ring

theorem ntf_NN (n : ℕ) : ntf n (NN n) = 2 * MM n + 1 := by
  unfold ntf MM; rw [NN_eq]; split_ifs <;> omega

theorem ntf_C (n a : ℕ) (ha : a ≤ 2 * n) : ntf n (2 * a) = a := by
  unfold ntf; split_ifs <;> omega

theorem ntf_Y (n t : ℕ) (ht : t ≤ pp n) : ntf n (4 * n + 1 + 2 * t) = 2 * n + 1 + t := by
  unfold ntf; split_ifs <;> omega

/-- Counting over `Fin N` below a bound reduces to counting over `range`. -/
theorem card_fin_filter_lt {N : ℕ} (P : ℕ → Prop) [DecidablePred P] (x : ℕ) (hx : x ≤ N) :
    (Finset.univ.filter fun j : Fin N => P j ∧ (j : ℕ) < x).card =
      ((Finset.range x).filter P).card := by
  apply Finset.card_bij (fun (j : Fin N) _ => (j : ℕ))
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [hj.1, hj.2]
  · intro a _ b _ h; exact Fin.ext h
  · intro b hb; simp only [Finset.mem_filter, Finset.mem_range] at hb
    exact ⟨⟨b, by omega⟩, by simp [hb.1, hb.2], rfl⟩

theorem card_fin_filter {N : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j : Fin N => P j).card = ((Finset.range N).filter P).card := by
  rw [← card_fin_filter_lt P N le_rfl]
  congr 1; ext j; simp [j.2]

end Thm16
