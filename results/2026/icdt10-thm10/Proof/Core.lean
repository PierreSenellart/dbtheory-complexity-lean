import Spec

/-!
# The core of the hardness proof

The reduction of the paper (Proposition 12), from 2-Orientability, i.e. from
3-colorability (Proposition 11, Gallai–Roy–Vitaver): one transaction `T_v` per vertex `v`,
consisting of three blocks of writes, each block having one write per edge slot. Here the
edge slots are all the pairs `(a, b)` of vertices, so that the operations of `T_v` are
indexed by `Fin 3 × V × V`, ordered lexicographically (`idx`). The operation of `T_v` at
slot `(k, a, b)` writes a shared object when `(a, b)` is an edge containing `v`, and a fresh
object otherwise. (A self-loop `(a, a)` puts the same shared object in all three blocks of
`T_a`, so that the instance violates the read/write-at-most-once assumption.)

The bound is the length of the transactions plus `2`. (The paper states the bound
`3|E| + 3`; with it a 4-clique would be accepted, the right bound being `3|E| + 2`, i.e.
the length plus 2.)

`core_holds_iff` shows that the frame of this instance holds iff the graph is 3-colorable.
-/

namespace SchedProof

open Spec

/-- `i * m + a < j * m + b` is lexicographic comparison when `a, b < m`. -/
theorem lex_lt {m i j a b : ℕ} (ha : a < m) (hb : b < m) :
    i * m + a < j * m + b ↔ i < j ∨ (i = j ∧ a < b) := by
  constructor
  · intro h
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact Or.inl hij
    · exact Or.inr ⟨rfl, by omega⟩
    · exfalso
      have : (j + 1) * m ≤ i * m := Nat.mul_le_mul_right _ hij
      rw [Nat.succ_mul] at this
      omega
  · rintro (hij | ⟨rfl, hab⟩)
    · have : (i + 1) * m ≤ j * m := Nat.mul_le_mul_right _ hij
      rw [Nat.succ_mul] at this
      omega
    · omega

theorem lex_eq {m i j a b : ℕ} (ha : a < m) (hb : b < m) :
    i * m + a = j * m + b ↔ i = j ∧ a = b := by
  constructor
  · intro h
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact absurd h (ne_of_lt ((lex_lt ha hb).2 (Or.inl hij)))
    · exact ⟨rfl, by omega⟩
    · exact absurd h.symm (ne_of_lt ((lex_lt hb ha).2 (Or.inl hij)))
  · rintro ⟨rfl, rfl⟩
    rfl

section Core

open Classical

variable {V : Type} {n : ℕ} (e : V ≃ Fin n) (adj : V → V → Prop)

/-- The slots of a transaction. -/
abbrev Slot (V : Type) := Fin 3 × V × V

/-- The position of a slot in each transaction. -/
def idx (p : Slot V) : ℕ := (p.1 : ℕ) * (n * n) + ((e p.2.1 : ℕ) * n + e p.2.2)

variable {e}

theorem inner_lt (a b : V) : (e a : ℕ) * n + e b < n * n := by
  have ha := (e a).2
  have hb := (e b).2
  have : ((e a : ℕ) + 1) * n ≤ n * n := Nat.mul_le_mul_right _ ha
  rw [Nat.succ_mul] at this
  omega

theorem idx_lt (p : Slot V) : idx e p < 3 * (n * n) := by
  have h1 := inner_lt (e := e) p.2.1 p.2.2
  have h2 : ((p.1 : ℕ) + 1) * (n * n) ≤ 3 * (n * n) := Nat.mul_le_mul_right _ p.1.2
  unfold idx
  rw [Nat.succ_mul] at h2
  omega

theorem idx_lt_iff (p q : Slot V) :
    idx e p < idx e q ↔ (p.1 : ℕ) < q.1 ∨ ((p.1 : ℕ) = q.1 ∧
      ((e p.2.1 : ℕ) < e q.2.1 ∨ ((e p.2.1 : ℕ) = e q.2.1 ∧ (e p.2.2 : ℕ) < e q.2.2))) := by
  unfold idx
  rw [lex_lt (inner_lt _ _) (inner_lt _ _), lex_lt (e p.2.2).2 (e q.2.2).2]

theorem idx_inj {p q : Slot V} (h : idx e p = idx e q) : p = q := by
  unfold idx at h
  rw [lex_eq (inner_lt _ _) (inner_lt _ _), lex_eq (e p.2.2).2 (e q.2.2).2] at h
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨k, a, b⟩ := p
  obtain ⟨k', a', b'⟩ := q
  simp only at h1 h2 h3
  have := e.injective (Fin.ext h2)
  have := e.injective (Fin.ext h3)
  subst_vars
  simp [Fin.ext h1]

theorem idx_surj {j : ℕ} (hj : j < 3 * (n * n)) : ∃ p : Slot V, idx e p = j := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hj
    · exact h
  have hnn : 0 < n * n := Nat.mul_pos hn hn
  set r := j % (n * n)
  have hr : r < n * n := Nat.mod_lt _ hnn
  have hk : j / (n * n) < 3 := (Nat.div_lt_iff_lt_mul hnn).2 hj
  have ha : r / n < n := (Nat.div_lt_iff_lt_mul hn).2 hr
  have hb : r % n < n := Nat.mod_lt _ hn
  refine ⟨(⟨j / (n * n), hk⟩, e.symm ⟨r / n, ha⟩, e.symm ⟨r % n, hb⟩), ?_⟩
  simp only [idx, Equiv.apply_symm_apply]
  rw [Nat.div_add_mod' r n, Nat.div_add_mod' j (n * n)]

variable (e)

/-- The object written at slot `p` of the transaction of `v`: a shared object when the
slot is an edge containing `v` (the same in the three blocks for a self-loop), a fresh one
otherwise. -/
noncomputable def obj (v : V) (p : Slot V) : Slot V ⊕ (V × Slot V) :=
  if adj p.2.1 p.2.2 ∧ (v = p.2.1 ∨ v = p.2.2) then
    .inl (if p.2.1 = p.2.2 then 0 else p.1, p.2.1, p.2.2)
  else .inr (v, p)

/-- The frame of the instance built from the graph: operations `(v, p)`, all writes. -/
def coreFrame : Frame (V × Slot V) where
  op := fun _ => True
  sameTxn := fun x y => x.1 = y.1
  prec := fun x y => x.1 = y.1 ∧ idx e x.2 < idx e y.2
  write := fun _ => True
  sameObj := fun x y => obj adj x.1 x.2 = obj adj y.1 y.2
  bound := 3 * (n * n) + 2

variable {e adj}

theorem ite_pos' {c : Prop} [Decidable c] {β : Type} {a b : β} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_neg' {c : Prop} [Decidable c] {β : Type} {a b : β} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

theorem obj_same (hnl : ∀ a, ¬ adj a a) {v : V} {p q : Slot V} (h : obj adj v p = obj adj v q) :
    p = q := by
  obtain ⟨k, a, b⟩ := p
  obtain ⟨k', a', b'⟩ := q
  unfold obj at h
  by_cases h1 : adj a b ∧ (v = a ∨ v = b) <;> by_cases h2 : adj a' b' ∧ (v = a' ∨ v = b')
  · rw [ite_pos' h1, ite_pos' h2] at h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    obtain ⟨hk, ha, hb⟩ := h
    subst ha hb
    by_cases hab : a = b
    · subst hab; exact absurd h1.1 (hnl a)
    · rw [ite_neg' hab, ite_neg' hab] at hk
      rw [hk]
  · rw [ite_pos' h1, ite_neg' h2] at h
    exact absurd h (by simp)
  · rw [ite_neg' h1, ite_pos' h2] at h
    exact absurd h (by simp)
  · rw [ite_neg' h1, ite_neg' h2] at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    rw [h.2.1, h.2.2.1, h.2.2.2]

theorem obj_conflict (hnl : ∀ a, ¬ adj a a) {u v : V} {p q : Slot V}
    (h : obj adj u p = obj adj v q) (huv : u ≠ v) :
    p = q ∧ adj p.2.1 p.2.2 ∧ (u = p.2.1 ∨ u = p.2.2) ∧ (v = p.2.1 ∨ v = p.2.2) := by
  obtain ⟨k, a, b⟩ := p
  obtain ⟨k', a', b'⟩ := q
  unfold obj at h
  by_cases h1 : adj a b ∧ (u = a ∨ u = b) <;> by_cases h2 : adj a' b' ∧ (v = a' ∨ v = b')
  · rw [ite_pos' h1, ite_pos' h2] at h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    obtain ⟨hk, ha, hb⟩ := h
    subst ha hb
    by_cases hab : a = b
    · subst hab; exact absurd h1.1 (hnl a)
    · rw [ite_neg' hab, ite_neg' hab] at hk
      exact ⟨by rw [hk], h1.1, h1.2, h2.2⟩
  · rw [ite_pos' h1, ite_neg' h2] at h
    exact absurd h (by simp)
  · rw [ite_neg' h1, ite_pos' h2] at h
    exact absurd h (by simp)
  · rw [ite_neg' h1, ite_neg' h2] at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    exact absurd h.1 huv

/-- Two endpoints of an edge write the same object at the slot of this edge. -/
theorem obj_edge {a b : V} (h : adj a b) (k : Fin 3) {v : V} (hv : v = a ∨ v = b) :
    obj adj v (k, a, b) = .inl (if a = b then 0 else k, a, b) := by
  unfold obj
  exact ite_pos' ⟨h, hv⟩

end Core

end SchedProof
