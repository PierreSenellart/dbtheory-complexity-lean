import Proof.Split
import Proof.Bits

/-!
# Consequences of the local grammar conditions
-/

namespace FCD

open Spec

/-- The end of the digit run following position `m`: the next marker, or the end. -/
def digEnd (l : List Token) (m : ℕ) : ℕ := firstFrom Kind.IsMarker l (m + 1) l.length

/-- The number written by the digits following the marker at position `m`. -/
def nameAt (l : List Token) (m : ℕ) : ℕ := numVal (seg l (m + 1) (digEnd l m))

theorem markerNext_univ (κ : Kind) : Kind.MarkerNext κ .univ = false := by cases κ <;> rfl

theorem isMarker_univ : Kind.IsMarker .univ = true := rfl

variable {l : List Token}


theorem m_lt_digEnd_le (m : ℕ) (hm : m < l.length) : m + 1 ≤ digEnd l m ∧ digEnd l m ≤ l.length :=
  ⟨le_firstFrom (by omega), firstFrom_le _ _ _ _⟩

theorem digEnd_le (m : ℕ) : digEnd l m ≤ l.length := firstFrom_le _ _ _ _

theorem not_marker_of_lt_digEnd {m j : ℕ} (h1 : m < j) (h2 : j < digEnd l m) :
    (kk l j).IsMarker = false := firstFrom_not (by omega) h2

theorem marker_digEnd {m : ℕ} (h : digEnd l m < l.length) : (kk l (digEnd l m)).IsMarker = true :=
  firstFrom_hit h

section Grammar

variable (hg : GrammarOK l)
include hg

theorem g_next {i : ℕ} (h : i + 1 < l.length) : Kind.Next (kk l i) (kk l (i + 1)) = true := by
  rw [kk_eq (by omega), kk_eq h]
  exact hg.2.2.2 i h

theorem g_digit {i : ℕ} (h : i + 1 < l.length) (hd : (kk l (i + 1)).IsMarker = false) :
    (kk l (i + 1)).base = (kk l i).base := by
  have := g_next hg h
  simp only [Kind.Next, hd] at this
  simpa using this

theorem g_marker {i : ℕ} (h : i + 1 < l.length) (hd : (kk l (i + 1)).IsMarker = true) :
    Kind.MarkerNext (kk l i).base (kk l (i + 1)) = true := by
  have := g_next hg h
  simpa [Kind.Next, hd] using this

theorem g_run {m : ℕ} : ∀ j, m < j → j < digEnd l m → (kk l j).base = (kk l m).base := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro h1 h2
    have hj : j + 1 < l.length := lt_of_lt_of_le h2 (digEnd_le m)
    rw [g_digit hg hj (not_marker_of_lt_digEnd h1 h2)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h1) with h | h
    · rw [h]
    · exact ih h (by omega)

theorem g_after {m : ℕ} (hd : digEnd l m < l.length) :
    Kind.MarkerNext (kk l m).base (kk l (digEnd l m)) = true := by
  have hmn : m + 1 ≤ l.length := by
    by_contra h
    have : digEnd l m = l.length := firstFrom_of_ge (by omega)
    omega
  have hm1 : m + 1 ≤ digEnd l m := le_firstFrom hmn
  have hmk := marker_digEnd hd
  obtain ⟨d, hd'⟩ : ∃ d, digEnd l m = d + 1 := ⟨digEnd l m - 1, by omega⟩
  rw [hd'] at hmk hd ⊢
  have := g_marker hg hd hmk
  rcases Nat.eq_or_lt_of_le (show m ≤ d by omega) with h | h
  · rw [h]; exact this
  · rwa [g_run hg d h (by omega)] at this

theorem g_last {m : ℕ} (hm : m < l.length) (hd : digEnd l m = l.length) :
    (kk l m).IsLast = true := by
  have hlast := hg.2.2.1 (by omega)
  rw [← kk_eq (by omega)] at hlast
  rcases Nat.eq_or_lt_of_le (show m ≤ l.length - 1 by omega) with h | h
  · rw [h]; exact hlast
  · rw [← Kind.isLast_base, ← g_run hg (l.length - 1) h (by omega), Kind.isLast_base]
    exact hlast

theorem g_first (h : 0 < l.length) : kk l 0 = .univ := by
  rw [kk_eq h]; exact hg.2.1 h

theorem g_univ {i : ℕ} (hi : i < l.length) (hu : kk l i = .univ) : i = 0 := by
  rcases i with _ | i
  · rfl
  · have := g_marker hg hi (by rw [hu]; rfl)
    rw [hu, markerNext_univ] at this
    exact absurd this (by decide)

end Grammar

end FCD
