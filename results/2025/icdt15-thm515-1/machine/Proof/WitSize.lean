import Proof.Witness

/-!
# Witnesses have polynomial size
-/

namespace Memb

open Turing.MultiTapeTM Problem

theorem encList_le {α : Type} (e : α ↪ List Bool) (l : List α) (k : ℕ)
    (h : ∀ a ∈ l, (e a).length ≤ k) : (encList e l).length ≤ l.length * (2 * k + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h a (by simp)
    have := ih fun b hb => h b (by simp [hb])
    nlinarith

theorem length_adomL_le (I : List Atom) (k : ℕ) (h : ∀ f ∈ I, f.2.length ≤ k) :
    (adomL I).length ≤ I.length * k := by
  induction I with
  | nil => simp [adomL]
  | cons f I ih =>
    simp only [adomL, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have := h f (by simp)
    have := ih fun g hg => h g (by simp [hg])
    nlinarith

theorem encAtom_le (f : Atom) (s ar : ℕ) (h1 : f.1.size ≤ s) (h2 : f.2.length ≤ ar)
    (h3 : ∀ u ∈ f.2, u.size ≤ s) : (Spec.encAtom f).length ≤ 2 * s + 1 + ar * (2 * s + 1) := by
  rw [Spec.length_encAtom]
  have := encList_le encNat f.2 s fun u hu => by rw [Spec.length_encNat]; exact h3 u hu
  have := Nat.mul_le_mul_right (2 * s + 1) h2
  omega

theorem encPairNat_le (p : ℕ × ℕ) (s : ℕ) (h1 : p.1.size ≤ s) (h2 : p.2.size ≤ s) :
    (encPair encNat encNat p).length ≤ 3 * s + 1 := by
  simp only [encPair_apply, List.length_append, length_frame, Spec.length_encNat]
  omega

/-- The polynomial bounding witness sizes. -/
noncomputable def witPoly : Polynomial ℕ := 300 * (Polynomial.X + 1) ^ 4

theorem witPoly_eval (n : ℕ) : witPoly.eval n = 300 * (n + 1) ^ 4 := by
  simp [witPoly]

theorem b1 (N : ℕ) : N * (2 * N + 1) ≤ 3 * (N + 1) ^ 4 := by
  have e1 : N * (2 * N + 1) = 2 * N ^ 2 + N := by ring
  have e2 : 3 * (N + 1) ^ 4 = 3 * N ^ 4 + 12 * N ^ 3 + 18 * N ^ 2 + 12 * N + 3 := by ring
  omega

theorem b2 (N : ℕ) : (2 * N) * (2 * (2 * (2 * N + 1) + 1 + N * (2 * (2 * N + 1) + 1)) + 1) ≤
    40 * (N + 1) ^ 4 := by
  have e1 : (2 * N) * (2 * (2 * (2 * N + 1) + 1 + N * (2 * (2 * N + 1) + 1)) + 1) =
      16 * N ^ 3 + 28 * N ^ 2 + 14 * N := by ring
  have e2 : 40 * (N + 1) ^ 4 = 40 * N ^ 4 + 160 * N ^ 3 + 240 * N ^ 2 + 160 * N + 40 := by ring
  omega

theorem b3 (N : ℕ) : (N * N + N) * (2 * (3 * (2 * N + 1) + 1) + 1) ≤ 30 * (N + 1) ^ 4 := by
  have e1 : (N * N + N) * (2 * (3 * (2 * N + 1) + 1) + 1) = 12 * N ^ 3 + 21 * N ^ 2 + 9 * N := by
    ring
  have e2 : 30 * (N + 1) ^ 4 = 30 * N ^ 4 + 120 * N ^ 3 + 180 * N ^ 2 + 120 * N + 30 := by ring
  omega

theorem b4 (N : ℕ) : N * (2 * ((2 * N * N + N) * (2 * (3 * (2 * N + 1) + 1) + 1)) + 1) ≤
    100 * (N + 1) ^ 4 := by
  have e1 : N * (2 * ((2 * N * N + N) * (2 * (3 * (2 * N + 1) + 1) + 1)) + 1) =
      48 * N ^ 4 + 60 * N ^ 3 + 18 * N ^ 2 + N := by ring
  have e2 : 100 * (N + 1) ^ 4 = 100 * N ^ 4 + 400 * N ^ 3 + 600 * N ^ 2 + 400 * N + 100 := by
    ring
  omega

theorem pow4_pos (N : ℕ) : 1 ≤ (N + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)

theorem small_size {x : Instance} (hwf : x.WellFormed) {W : Wit} (hs : SmallW x W) :
    (encWit W).length ≤ witPoly.eval (Spec.enc x).length := by
  rw [witPoly_eval]
  obtain ⟨⟨h1n, h1s⟩, ⟨h2n, h2l, h2a⟩, ⟨h3l, h3m⟩, ⟨h4l, h4m⟩⟩ := hs
  set N := (Spec.enc x).length with hN
  -- sizes of numbers
  have hbody : x.query.body.length ≤ N := (length_le_encList' _ _).trans (body_le x)
  have hpos : x.pos.length ≤ N := (length_le_encList' _ _).trans (pos_le x)
  have hbd : x.bound ≤ N := bound_le x
  have sz_body : ∀ u ∈ adomL x.query.body, u.size ≤ N := by
    intro u hu
    obtain ⟨f, hf, huf⟩ := mem_adomL.1 hu
    exact (size_le_of_mem_atom huf).trans (atom_le x (.inl hf))
  have sz_ans : ∀ u ∈ x.query.answer, u.size ≤ N := by
    intro u hu
    have := length_le_encList_of_mem encNat hu
    have := answer_le x
    rw [Spec.length_encNat] at *
    omega
  have sz_W1 : ∀ u ∈ adomL W.1 ++ x.query.answer, u.size ≤ N := by
    intro u hu
    rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨f, hf, huf⟩ := mem_adomL.1 hu
      exact sz_body u (mem_adomL.2 ⟨f, h1s f hf, huf⟩)
    · exact sz_ans u hu
  have big : ∀ u, u < 2 ^ N + x.bound * N → u.size ≤ 2 * N + 1 := by
    intro u hu
    apply Nat.size_le.2
    have h1 : N < 2 ^ N := Nat.lt_two_pow_self
    have h2 : x.bound * N ≤ N * N := Nat.mul_le_mul_right _ hbd
    have h3 : N * N ≤ 2 ^ N * 2 ^ N := Nat.mul_le_mul h1.le h1.le
    have h4 : 2 ^ (2 * N + 1) = 2 * (2 ^ N * 2 ^ N) := by rw [pow_succ, two_mul, pow_add]; ring
    have h5 : 2 ^ N ≤ 2 ^ N * 2 ^ N := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos N)
    omega
  have sz_J : ∀ f ∈ W.2.1, ∀ u ∈ f.2, u.size ≤ 2 * N + 1 := by
    intro f hf u hu
    rcases (h2a f hf).2 u hu with h | h
    · have := sz_body u h; omega
    · exact big u h.2
  have sz_J' : ∀ u ∈ adomL W.2.1 ++ x.query.answer, u.size ≤ 2 * N + 1 := by
    intro u hu
    rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨f, hf, huf⟩ := mem_adomL.1 hu
      exact sz_J f hf u huf
    · have := sz_ans u hu; omega
  have ar_J : ∀ f ∈ W.2.1, f.2.length ≤ N := fun f hf =>
    arity_le_N hwf (h2a f hf).1.1 (h2a f hf).1.2
  -- lengths of lists
  have l1 : W.1.length ≤ N := (h1n.length_le_of_subset fun f hf => h1s f hf).trans hbody
  have l2 : W.2.1.length ≤ 2 * N := by omega
  have l3 : W.2.2.1.length ≤ N * N + N := by
    rw [h3l, List.length_append]
    have := length_adomL_le x.query.body N fun f hf =>
      (arity_le f).trans (atom_le x (.inl hf))
    have := Nat.mul_le_mul_right N hbody
    have : x.query.answer.length ≤ N := (length_le_encList' _ _).trans (answer_le x)
    omega
  -- encodings
  have e1 : (encList Spec.encAtom W.1).length ≤ N * (2 * N + 1) := by
    refine (encList_le _ _ N fun f hf => atom_le x (.inl (h1s f hf))).trans ?_
    exact Nat.mul_le_mul_right _ l1
  have e2 : (encList Spec.encAtom W.2.1).length ≤
      (2 * N) * (2 * (2 * (2 * N + 1) + 1 + N * (2 * (2 * N + 1) + 1)) + 1) := by
    refine (encList_le _ _ _ fun f hf => encAtom_le f (2 * N + 1) N ?_ (ar_J f hf)
      (sz_J f hf)).trans (Nat.mul_le_mul_right _ l2)
    have := sym_size_le (h2a f hf).1.1; omega
  have e3 : (encMap W.2.2.1).length ≤ (N * N + N) * (2 * (3 * (2 * N + 1) + 1) + 1) := by
    refine (encList_le _ _ _ fun p hp => encPairNat_le p (2 * N + 1) ?_ ?_).trans
      (Nat.mul_le_mul_right _ l3)
    · rcases List.mem_append.1 (h3m p hp).1 with hu | hu
      · have := sz_body _ hu; omega
      · have := sz_ans _ hu; omega
    · have := sz_W1 _ (h3m p hp).2; omega
  have em : ∀ m ∈ W.2.2.2, (encMap m).length ≤
      (2 * N * N + N) * (2 * (3 * (2 * N + 1) + 1) + 1) := by
    intro m hm
    obtain ⟨hl, hp⟩ := h4m m hm
    have hml : m.length ≤ 2 * N * N + N := by
      rw [hl, List.length_append]
      have := length_adomL_le W.2.1 N ar_J
      have := Nat.mul_le_mul_right N l2
      have : x.query.answer.length ≤ N := (length_le_encList' _ _).trans (answer_le x)
      nlinarith
    refine (encList_le _ _ _ fun p hp' => encPairNat_le p (2 * N + 1) (sz_J' _ (hp p hp').1)
      ?_).trans (Nat.mul_le_mul_right _ hml)
    obtain ⟨e, he, hpe⟩ := (hp p hp').2
    have hex : e ∈ x.pos ++ x.neg := List.mem_append_left _ he
    rcases List.mem_append.1 hpe with hu | hu
    · obtain ⟨f, hf, huf⟩ := mem_adomL.1 hu
      have := (size_le_of_mem_atom huf).trans (atom_le x (.inr ⟨e, hex, hf⟩)); omega
    · have := length_le_encList_of_mem encNat hu
      have := tuple_le x hex
      rw [Spec.length_encNat] at *; omega
  have e4 : (encList encMap W.2.2.2).length ≤
      N * (2 * ((2 * N * N + N) * (2 * (3 * (2 * N + 1) + 1) + 1)) + 1) := by
    refine (encList_le _ _ _ em).trans (Nat.mul_le_mul_right _ ?_)
    omega
  simp only [encWit, encPair_apply, List.length_append, length_frame]
  have := b1 N
  have := b2 N
  have := b3 N
  have := b4 N
  have := pow4_pos N
  omega

end Memb
