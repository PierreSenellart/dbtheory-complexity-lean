import Spec
import Proof.HardWriter

/-!
# The instance of the hardness reduction and its encoding
-/

set_option linter.unusedVariables false
set_option linter.deprecated false

open Turing Turing.MultiTapeTM Cslib.Complexity

namespace PGQ.Hard

/-- Vertex `v` as the number `2 ^ v - 1`, whose binary digits are `v` ones. -/
def ev (v : ℕ) : ℕ := 2 ^ v - 1

theorem bits_ev (v : ℕ) : (ev v).bits = List.replicate v true := by
  induction v with
  | zero => simp [ev]
  | succ v ih =>
    have : ev (v + 1) = 2 * ev v + 1 := by
      simp only [ev, pow_succ]; have := Nat.one_le_two_pow (n := v); omega
    rw [this, Nat.bit1_bits, ih, List.replicate_succ]

theorem ev_strictMono : StrictMono ev := by
  intro a b h
  simp only [ev]
  have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) h
  have := Nat.one_le_two_pow (n := a)
  omega

/-- The arcs and loops of an instance, as pairs of numbers, row by row. -/
def edgeList (I : STCONInstance) : List (List ℕ) :=
  (List.range I.n).flatMap fun r => (List.range I.n).filterMap fun c =>
    if edgeB I r c then some [ev r, ev c] else none

/-- **The reduction**: the database of arcs and loops and the candidate tuple `(s, s, t, t)`. -/
def red (I : STCONInstance) : Problem.Instance :=
  ⟨[(edgeList I).toFinset], [ev I.s, ev I.s, ev I.t, ev I.t]⟩

theorem lt_pair {a b a' b' : ℕ} (h : a < a' ∨ (a = a' ∧ b < b')) : [a, b] < [a', b'] := by
  rcases h with h | ⟨rfl, h⟩
  · exact List.Lex.rel h
  · exact List.Lex.cons (List.Lex.rel h)

theorem pairwise_edgeList (I : STCONInstance) : (edgeList I).Pairwise (· < ·) := by
  unfold edgeList
  rw [List.pairwise_flatMap]
  refine ⟨fun r _ => ?_, ?_⟩
  · refine List.Pairwise.filterMap _ ?_ (List.pairwise_lt_range (n := I.n))
    intro c c' hcc' x hx y hy
    split_ifs at hx hy
    cases hx; cases hy
    exact lt_pair (Or.inr ⟨rfl, ev_strictMono hcc'⟩)
  · refine List.Pairwise.imp ?_ (List.pairwise_lt_range (n := I.n))
    intro r r' hrr' x hx y hy
    simp only [List.mem_filterMap] at hx hy
    obtain ⟨c, -, hc⟩ := hx
    obtain ⟨c', -, hc'⟩ := hy
    split_ifs at hc hc'
    cases hc; cases hc'
    exact lt_pair (Or.inl (ev_strictMono hrr'))

theorem relList_edges (I : STCONInstance) : Spec.relList (edgeList I).toFinset = edgeList I := by
  have hp := pairwise_edgeList I
  exact (List.toFinset_sort (· ≤ ·) (hp.imp ne_of_lt |>.nodup)).mpr (hp.imp le_of_lt)

/-! ### Doubling -/

/-- The framed bits of a word, without its end marker. -/
def dbl (l : List Bool) : List Bool := l.flatMap fun b => [true, b]

theorem frame_eq (l : List Bool) : frame l = dbl l ++ [false] := rfl

@[simp] theorem dbl_append (l l' : List Bool) : dbl (l ++ l') = dbl l ++ dbl l' := by
  simp [dbl, List.flatMap_append]

@[simp] theorem dbl_cons (b : Bool) (l : List Bool) : dbl (b :: l) = true :: b :: dbl l := rfl

@[simp] theorem dbl_nil : dbl [] = [] := rfl

@[simp] theorem dbl_replicate (m : ℕ) : dbl (List.replicate m true) = List.replicate (2 * m) true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, dbl_cons, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    simp [List.replicate_succ]

theorem dbl_flatMap {α : Type*} (l : List α) (f : α → List Bool) :
    dbl (l.flatMap f) = l.flatMap fun a => dbl (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem encTuple_pair (a b : ℕ) :
    Spec.encTuple [ev a, ev b] =
      List.replicate (2 * a) true ++ false :: (List.replicate (2 * b) true ++ [false]) := by
  change frame (encNat (ev a)) ++ (frame (encNat (ev b)) ++ []) = _
  rw [encNat_apply, encNat_apply, bits_ev, bits_ev, frame_replicate_true, frame_replicate_true]
  simp

theorem block_eq (a b : ℕ) : dbl (dbl (frame (Spec.encTuple [ev a, ev b]))) = blockE a b := by
  rw [frame_eq, encTuple_pair]
  simp only [dbl_append, dbl_cons, dbl_replicate, dbl_nil, blockE]
  rw [show 16 * a + 7 = 2 * (2 * (2 * (2 * a))) + 7 by omega,
    show 16 * b + 7 = 2 * (2 * (2 * (2 * b))) + 7 by omega, List.replicate_add, List.replicate_add]
  simp [List.replicate_succ]

theorem flatMap_filterMap {α β γ : Type*} (l : List α) (f : α → Option β) (g : β → List γ) :
    (l.filterMap f).flatMap g = l.flatMap fun x => (f x).elim [] g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons]
    cases h : f a <;> simp [h, ih, List.flatMap_cons]

/-- **The encoding of the reduced instance is what the writer emits.** -/
theorem enc_red (I : STCONInstance) : Spec.enc (red I) = outBits I := by
  change frame (Spec.encDb [(edgeList I).toFinset]) ++ Spec.encTuple [ev I.s, ev I.s, ev I.t, ev I.t] = _
  have hdb : Spec.encDb [(edgeList I).toFinset] = frame (Spec.encRel (edgeList I).toFinset) := by
    change frame (Spec.encRel _) ++ [] = _; rw [List.append_nil]
  have hrel : Spec.encRel (edgeList I).toFinset = encList Spec.encTuple (edgeList I) := by
    change encList Spec.encTuple (Spec.relList _) = _; rw [relList_edges]
  have hcand : Spec.encTuple [ev I.s, ev I.s, ev I.t, ev I.t] =
      List.replicate (2 * I.s) true ++ false :: (List.replicate (2 * I.s) true ++ false ::
        (List.replicate (2 * I.t) true ++ false :: (List.replicate (2 * I.t) true ++ [false]))) := by
    change frame (encNat (ev I.s)) ++ (frame (encNat (ev I.s)) ++ (frame (encNat (ev I.t)) ++
      (frame (encNat (ev I.t)) ++ []))) = _
    simp only [encNat_apply, bits_ev, frame_replicate_true, List.append_nil, List.append_assoc,
      List.singleton_append]
  have hrows : dbl (dbl (encList Spec.encTuple (edgeList I))) =
      (List.range I.n).flatMap fun r => (List.range I.n).flatMap fun c =>
        if edgeB I r c then blockE r c else [] := by
    change dbl (dbl ((edgeList I).flatMap (frame ∘ Spec.encTuple))) = _
    rw [dbl_flatMap, dbl_flatMap, edgeList, List.flatMap_assoc]
    congr 1; funext r
    rw [flatMap_filterMap]
    congr 1; funext c
    split_ifs <;> simp [block_eq]
  rw [hdb, hrel, frame_eq, frame_eq, dbl_append, hrows, hcand, outBits]
  simp

/-- **The reduction is computed in logarithmic space.** -/
theorem logspace_red : ComputableInLogSpace red encSTCON Spec.enc := by
  refine writer.computableInLogSpace_of_reachesOut 3 fun I => ?_
  simp only [encSTCON_apply]
  set B := (I.encode.length + 1) ^ 3
  have hlen := I.length_encode
  have hn1 := I.n_pos
  have hsq : 1 ≤ I.n * I.n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hx : I.n + 5 ≤ I.encode.length + 1 := by omega
  have hB : (I.encode.length + 1) * 25 ≤ B := by
    have h5 : 5 ≤ I.encode.length + 1 := by omega
    have : (I.encode.length + 1) * 25 ≤ (I.encode.length + 1) * ((I.encode.length + 1) ^ 2) := by
      apply Nat.mul_le_mul_left; nlinarith
    calc (I.encode.length + 1) * 25 ≤ (I.encode.length + 1) * ((I.encode.length + 1) ^ 2) := this
      _ = B := by ring
  obtain ⟨regs, hr, hregs⟩ := reachesOut_writer (B := B) I (by omega) (by omega)
  exact ⟨(52, regs), outBits I, [], hr, rfl, by rw [enc_red, List.append_nil], hregs⟩

end PGQ.Hard
