import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import Mathlib

/-!
# Layout of bits and frames inside a word

`At w b s X`: the bits of `X` are at the positions `b + s * k` of `w`.
-/

namespace WM.FO
open Turing.MultiTapeTM

/-- The bits of `X` are laid out at `b, b + s, b + 2s, …` in `w`. -/
def At (w : List Bool) (b s : ℕ) (X : List Bool) : Prop :=
  ∀ k < X.length, w[b + s * k]? = X[k]?

/-- `frame X` is laid out at `(p, s)`. -/
def FrameAt (w : List Bool) (p s : ℕ) (X : List Bool) : Prop := At w p s (frame X)

/-- The frames of `Xs`, one after the other, are laid out at `(b, s)`. -/
def FramesAt (w : List Bool) (b s : ℕ) (Xs : List (List Bool)) : Prop :=
  At w b s (Xs.flatMap frame)

theorem At.mono_nil (w : List Bool) (b s : ℕ) : At w b s [] := fun k hk => absurd hk (by simp)

theorem at_append {w : List Bool} {b s : ℕ} {X Y : List Bool} :
    At w b s (X ++ Y) ↔ At w b s X ∧ At w (b + s * X.length) s Y := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rw [h k (by simp; omega), List.getElem?_append_left hk]
    · have := h (X.length + k) (by simp; omega)
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at this
      rw [← this]; congr 1; ring
  · rintro ⟨h1, h2⟩ k hk
    rcases Nat.lt_or_ge k X.length with hlt | hge
    · rw [h1 k hlt, List.getElem?_append_left hlt]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, ← h2 j (by simp at hk; omega)]
      congr 1; ring

theorem at_cons {w : List Bool} {b s : ℕ} {x : Bool} {X : List Bool} :
    At w b s (x :: X) ↔ w[b]? = some x ∧ At w (b + s) s X := by
  rw [show x :: X = [x] ++ X from rfl, at_append]
  simp only [List.length_singleton, Nat.mul_one]
  constructor
  · rintro ⟨h, h'⟩; exact ⟨by simpa using h 0 (by simp), h'⟩
  · rintro ⟨h, h'⟩; exact ⟨fun k hk => by simp at hk; subst hk; simpa using h, h'⟩

theorem frame_cons' (c : Bool) (X : List Bool) : frame (c :: X) = true :: c :: frame X := rfl
theorem frame_nil' : frame [] = [false] := rfl

/-- The frame of `X` at `(p, s)`: markers at `p + 2 s m`, bits at `p + 2 s m + s`. -/
theorem frameAt_iff {w : List Bool} {p s : ℕ} {X : List Bool} :
    FrameAt w p s X ↔ (∀ m < X.length, w[p + 2 * s * m]? = some true ∧
      w[p + 2 * s * m + s]? = some X[m]!) ∧ w[p + 2 * s * X.length]? = some false := by
  unfold FrameAt
  induction X generalizing p with
  | nil => simp [frame_nil', At, Nat.lt_one_iff]
  | cons c X ih =>
    rw [frame_cons', at_cons, at_cons, ih]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨fun m hm => ?_, ?_⟩
      · rcases m with _ | m
        · simpa using ⟨h1, h2⟩
        · have := h3 m (by simp at hm; omega)
          simp only [List.getElem!_cons_succ]
          constructor
          · rw [← this.1]; congr 1; ring
          · rw [← this.2]; congr 1; ring
      · rw [← h4]; simp only [List.length_cons]; congr 1; ring
    · rintro ⟨h1, h2⟩
      have h0 := h1 0 (by simp)
      simp only [Nat.mul_zero, Nat.add_zero, List.getElem!_cons_zero] at h0
      refine ⟨h0.1, h0.2, fun m hm => ?_, ?_⟩
      · have := h1 (m + 1) (by simp; omega)
        simp only [List.getElem!_cons_succ] at this
        constructor
        · rw [← this.1]; congr 1; ring
        · rw [← this.2]; congr 1; ring
      · rw [← h2]; simp only [List.length_cons]; congr 1; ring

/-- The content of a frame at `(p, s)` is at `(p + s, 2 s)`. -/
theorem FrameAt.inner {w : List Bool} {p s : ℕ} {X : List Bool} (h : FrameAt w p s X) :
    At w (p + s) (2 * s) X := by
  intro k hk
  have := (frameAt_iff.mp h).1 k hk
  rw [show p + s + 2 * s * k = p + 2 * s * k + s by ring, this.2, List.getElem?_eq_getElem hk,
    List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

theorem FrameAt.lt_length {w : List Bool} {p s : ℕ} {X : List Bool} (h : FrameAt w p s X) :
    p + 2 * s * X.length < w.length := by
  have := (frameAt_iff.mp h).2
  exact (List.getElem?_eq_some_iff.mp this).1

theorem FrameAt.unique {w : List Bool} {p s : ℕ} {X Y : List Bool} (hs : 0 < s)
    (hX : FrameAt w p s X) (hY : FrameAt w p s Y) : X = Y := by
  rw [frameAt_iff] at hX hY
  have hlen : X.length = Y.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := (hY.1 X.length h).1; rw [hX.2] at this; simp at this
    · have := (hX.1 Y.length h).1; rw [hY.2] at this; simp at this
  apply List.ext_getElem hlen
  intro m h1 h2
  have e1 := (hX.1 m h1).2
  have e2 := (hY.1 m h2).2
  rw [e1] at e2
  simp only [Option.some.injEq] at e2
  rwa [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at e2

theorem framesAt_nil {w : List Bool} {b s : ℕ} : FramesAt w b s [] := At.mono_nil w b s

theorem framesAt_cons {w : List Bool} {b s : ℕ} {X : List Bool} {Xs : List (List Bool)} :
    FramesAt w b s (X :: Xs) ↔
      FrameAt w b s X ∧ FramesAt w (b + s * (2 * X.length + 1)) s Xs := by
  unfold FramesAt FrameAt
  rw [List.flatMap_cons, at_append]
  have : (frame X).length = 2 * X.length + 1 := by simp [frame, List.length_flatMap]; ring
  rw [this]

/-- The start position of the `j`-th frame of a list laid out at `(b, s)`. -/
def off (b s : ℕ) (Xs : List (List Bool)) (j : ℕ) : ℕ :=
  b + s * ((Xs.take j).map fun X => 2 * X.length + 1).sum

theorem off_zero (b s : ℕ) (Xs : List (List Bool)) : off b s Xs 0 = b := by simp [off]

theorem off_succ (b s : ℕ) (Xs : List (List Bool)) {j : ℕ} (hj : j < Xs.length) :
    off b s Xs (j + 1) = off b s Xs j + s * (2 * Xs[j].length + 1) := by
  simp only [off, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero]
  ring

theorem off_cons (b s : ℕ) (X : List Bool) (Xs : List (List Bool)) (j : ℕ) :
    off b s (X :: Xs) (j + 1) = off (b + s * (2 * X.length + 1)) s Xs j := by
  simp only [off, List.take_succ_cons, List.map_cons, List.sum_cons]
  ring

theorem length_flatMap_frame (Xs : List (List Bool)) :
    (Xs.flatMap frame).length = (Xs.map fun X => 2 * X.length + 1).sum := by
  induction Xs with
  | nil => rfl
  | cons X Xs ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.map_cons, List.sum_cons]
    simp [frame, List.length_flatMap]; ring

theorem off_length (b s : ℕ) (Xs : List (List Bool)) :
    off b s Xs Xs.length = b + s * (Xs.flatMap frame).length := by
  simp [off, length_flatMap_frame]

theorem off_lt_off {b s : ℕ} (hs : 0 < s) (Xs : List (List Bool)) {i j : ℕ} (hij : i < j)
    (hj : j ≤ Xs.length) : off b s Xs i < off b s Xs j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [off_succ b s Xs (by omega)]
    rcases Nat.lt_or_ge i j with h | h
    · have := ih h (by omega); nlinarith
    · have : i = j := by omega
      subst this; nlinarith

theorem off_mono {b s : ℕ} (hs : 0 < s) (Xs : List (List Bool)) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ Xs.length) : off b s Xs i ≤ off b s Xs j := by
  rcases Nat.eq_or_lt_of_le hij with rfl | h
  · exact le_rfl
  · exact (off_lt_off hs Xs h hj).le

theorem off_injective {b s : ℕ} (hs : 0 < s) (Xs : List (List Bool)) {i j : ℕ}
    (hi : i ≤ Xs.length) (hj : j ≤ Xs.length) (h : off b s Xs i = off b s Xs j) : i = j := by
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (off_lt_off hs Xs hlt hj).ne
  · exact heq
  · exact absurd h (off_lt_off hs Xs hgt hi).ne'

theorem FramesAt.get {w : List Bool} {b s : ℕ} {Xs : List (List Bool)} (h : FramesAt w b s Xs)
    {j : ℕ} (hj : j < Xs.length) : FrameAt w (off b s Xs j) s Xs[j] := by
  induction Xs generalizing b j with
  | nil => simp at hj
  | cons X Xs ih =>
    rw [framesAt_cons] at h
    rcases j with _ | j
    · simpa [off_zero] using h.1
    · rw [off_cons]; exact ih h.2 (by simpa using hj)

end WM.FO
