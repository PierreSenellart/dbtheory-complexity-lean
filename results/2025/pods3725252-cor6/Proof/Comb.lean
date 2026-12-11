import Mathlib
import Problem

/-!
# The binary strings of a hypergraph (Section 4 of the paper)

Pure list combinatorics behind Theorem 1.2 of the paper: for a hypergraph on the
vertices `0, …, m - 1` (with `m ≥ 2`) whose hyperedges `e` are given as Boolean
lists of length `m`, the strings are `S₀ = (01)^m` and, for each hyperedge,
`S(e) = T₁ ⋯ T_{m+|e|-1}` (here `Sx e`). The maximal common subsequences are
`(01)^(m-1)` and the strings `ψ(U)` of the maximal independent sets `U`
(`isMCS_iff`), whence the count (`count_eq`).
-/

namespace MCSProof

open List

/-- The optional extra `0` of a vertex in a hyperedge string. -/
def zo (b : Bool) : List Bool := if b then [false] else []

/-- The optional `1` of a vertex in `ψ(U)`. -/
def oo (b : Bool) : List Bool := if b then [true] else []

/-- The string `S(e)` of a hyperedge `e`: for each vertex `j`, a `0` if `j ∈ e`,
followed by `01` unless `j` is the last vertex. -/
def Sx : List Bool → List Bool
  | [] => []
  | [b] => zo b
  | b :: c :: r => zo b ++ false :: true :: Sx (c :: r)

/-- `(01)^k`. -/
def ab : ℕ → List Bool
  | 0 => []
  | k + 1 => false :: true :: ab k

/-- `ψ(U)`: for each vertex `j`, a `0`, followed by a `1` if `j ∈ U`. -/
def psi : List Bool → List Bool
  | [] => []
  | c :: u => false :: (oo c ++ psi u)

@[simp] theorem psi_nil : psi [] = [] := rfl
@[simp] theorem psi_cons (c : Bool) (u : List Bool) : psi (c :: u) = false :: (oo c ++ psi u) :=
  rfl
@[simp] theorem ab_zero : ab 0 = [] := rfl
@[simp] theorem ab_succ (k : ℕ) : ab (k + 1) = false :: true :: ab k := rfl

theorem cons_sub_cons_ne {a b : Bool} {l s : List Bool} (h : a ≠ b) :
    a :: l <+ b :: s ↔ a :: l <+ s := by
  rw [sublist_cons_iff]
  constructor
  · rintro (h1 | ⟨r, hr, _⟩)
    · exact h1
    · exact absurd (List.cons.inj hr).1 h
  · exact Or.inl

theorem true_cons_sub_false_cons {l s : List Bool} :
    true :: l <+ false :: s ↔ true :: l <+ s := cons_sub_cons_ne (by decide)

theorem false_cons_sub_true_cons {l s : List Bool} :
    false :: l <+ true :: s ↔ false :: l <+ s := cons_sub_cons_ne (by decide)

theorem psi_sub_ab (u : List Bool) : psi u <+ ab u.length := by
  induction u with
  | nil => simp
  | cons c u ih =>
    simp only [psi_cons, length_cons, ab_succ, cons_sublist_cons]
    cases c
    · simp only [oo, Bool.false_eq_true, ↓reduceIte, nil_append]
      exact ih.cons _
    · simpa [oo] using ih

theorem ab_mono {k k' : ℕ} (h : k ≤ k') : ab k <+ ab k' := by
  induction k' generalizing k with
  | zero => obtain rfl : k = 0 := by omega
            exact Sublist.refl _
  | succ k' ih =>
    rcases Nat.lt_or_ge k (k' + 1) with hk | hk
    · exact (ih (by omega)).trans ((sublist_cons_self _ _).trans (sublist_cons_self _ _))
    · obtain rfl : k = k' + 1 := by omega
      exact Sublist.refl _

theorem ab_sub_Sx : ∀ (e : List Bool), ab (e.length - 1) <+ Sx e
  | [] => by simp [Sx]
  | [b] => by simp
  | b :: c :: r => by
    have ih := ab_sub_Sx (c :: r)
    simp only [length_cons, Nat.add_sub_cancel] at ih ⊢
    rw [show r.length + 1 = r.length + 1 - 1 + 1 by omega, ab_succ, Sx]
    exact (cons_sublist_cons.mpr (cons_sublist_cons.mpr ih)).trans (sublist_append_right _ _)

theorem count_true_Sx : ∀ (e : List Bool), (Sx e).count true = e.length - 1
  | [] => by simp [Sx]
  | [b] => by cases b <;> simp [Sx, zo]
  | b :: c :: r => by
    have ih := count_true_Sx (c :: r)
    simp only [Sx, count_append, count_cons, length_cons] at ih ⊢
    cases b <;> simp [zo, ih]

theorem count_false_ab (k : ℕ) : (ab k).count false = k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

theorem count_true_ab (k : ℕ) : (ab k).count true = k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

theorem count_false_psi (u : List Bool) : (psi u).count false = u.length := by
  induction u with
  | nil => simp
  | cons c u ih => cases c <;> simp [oo, ih]

theorem count_true_psi (u : List Bool) : (psi u).count true = u.count true := by
  induction u with
  | nil => simp
  | cons c u ih => cases c <;> simp [oo, ih]

theorem length_psi (u : List Bool) : (psi u).length = u.length + u.count true := by
  have := count_true_add_count_false (psi u)
  rw [count_true_psi, count_false_psi] at this
  omega

/-- **Lemma 5** (strengthened for the induction): `ψ(U)` is not a subsequence of
`S(e)` when `e ⊆ U`, nor of `1 S(e)`. -/
theorem not_psi_sub_Sx : ∀ (e u : List Bool), Forall₂ (· ≤ ·) e u → e ≠ [] →
    ¬ psi u <+ Sx e ∧ ¬ psi u <+ true :: Sx e
  | [], _, _, h => absurd rfl h
  | [b], u, hf, _ => by
    obtain ⟨c, rfl, hbc⟩ : ∃ c, u = [c] ∧ b ≤ c := by
      cases hf with
      | cons h1 h2 => cases h2; exact ⟨_, rfl, h1⟩
    cases b <;> cases c
    all_goals first | exact absurd hbc (by decide) | simp_all [Sx, zo, oo, sublist_cons_iff]
  | b :: c :: r, u, hf, _ => by
    obtain ⟨d, d', u', rfl, hbd, hf'⟩ : ∃ d d' u', u = d :: d' :: u' ∧ b ≤ d ∧
        Forall₂ (· ≤ ·) (c :: r) (d' :: u') := by
      cases hf with
      | cons h1 h2 => cases h2 with
        | cons h3 h4 => exact ⟨_, _, _, rfl, h1, Forall₂.cons h3 h4⟩
    obtain ⟨ih1, ih2⟩ := not_psi_sub_Sx (c :: r) (d' :: u') hf' (by simp)
    have hP : psi (d' :: u') = false :: (oo d' ++ psi u') := rfl
    rw [hP] at ih1 ih2
    simp only [psi_cons, Sx]
    generalize oo d' ++ psi u' = P at ih1 ih2
    generalize Sx (c :: r) = S' at ih1 ih2
    cases b <;> cases d
    all_goals first | exact absurd hbd (by decide) |
      (simp only [oo, zo, Bool.false_eq_true, ↓reduceIte, nil_append, cons_append,
        cons_sublist_cons, false_cons_sub_true_cons, true_cons_sub_false_cons] at ih1 ih2 ⊢
       tauto)

/-- The positive half: `ψ(U)` is a subsequence of `S(e)` when `e ⊄ U`. -/
theorem psi_sub_Sx : ∀ (e u : List Bool), e.length = u.length → ¬ Forall₂ (· ≤ ·) e u →
    psi u <+ Sx e
  | [], u, hl, hf => by
    obtain rfl : u = [] := by simpa using hl.symm
    exact absurd Forall₂.nil hf
  | [b], u, hl, hf => by
    obtain ⟨d, rfl⟩ : ∃ d, u = [d] := by
      match u, hl with
      | [d], _ => exact ⟨d, rfl⟩
    cases b <;> cases d <;> simp_all [Sx, zo, oo]
  | b :: c :: r, u, hl, hf => by
    obtain ⟨d, d', u', rfl⟩ : ∃ d d' u', u = d :: d' :: u' := by
      match u, hl with
      | d :: d' :: u', _ => exact ⟨d, d', u', rfl⟩
    simp only [length_cons, Nat.add_right_cancel_iff] at hl
    rw [psi_cons d, Sx]
    by_cases hbd : b ≤ d
    · have hf' : ¬ Forall₂ (· ≤ ·) (c :: r) (d' :: u') := fun h => hf (Forall₂.cons hbd h)
      have ih := psi_sub_Sx (c :: r) (d' :: u') (by simp [hl]) hf'
      rw [psi_cons] at ih
      have h1 : false :: oo d <+ zo b ++ [false, true] := by
        cases b <;> cases d <;> simp [zo, oo]
      have := h1.append ih
      simpa using this
    · obtain ⟨rfl, rfl⟩ : b = true ∧ d = false := by
        cases b <;> cases d <;> simp_all
      simp only [zo, oo, ↓reduceIte, Bool.false_eq_true, nil_append, cons_append,
        cons_sublist_cons]
      have h2 := psi_sub_ab (d' :: u')
      have h3 := ab_sub_Sx (c :: r)
      simp only [length_cons, Nat.add_sub_cancel] at h2 h3
      rw [hl] at h3
      refine h2.trans ?_
      rw [ab_succ]
      exact cons_sublist_cons.mpr (cons_sublist_cons.mpr h3)

/-! ### Shape lemmas -/

theorem psi_shape : ∀ u : List Bool, psi u = [] ∨ ∃ r, psi u = false :: r
  | [] => Or.inl rfl
  | _ :: _ => Or.inr ⟨_, rfl⟩

theorem psi_sub_of_sub_true_cons {v : List Bool} {s : List Bool} (h : psi v <+ true :: s) :
    psi v <+ s := by
  rcases psi_shape v with h0 | ⟨r, hr⟩
  · rw [h0]; exact nil_sublist _
  · rw [hr] at h ⊢; exact false_cons_sub_true_cons.mp h

theorem oo_sub {c c' : Bool} (h : c ≤ c') : oo c <+ oo c' := by
  cases c <;> cases c'
  all_goals first | exact absurd h (by decide) | simp [oo]

/-- `ψ` is monotone. -/
theorem psi_mono {u u' : List Bool} (h : Forall₂ (· ≤ ·) u u') : psi u <+ psi u' := by
  induction h with
  | nil => exact Sublist.refl _
  | cons hc _ ih => exact cons_sublist_cons.mpr ((oo_sub hc).append ih)

/-- `ψ` reflects the order, on lists of the same length. -/
theorem le_of_psi_sub : ∀ {u u' : List Bool}, psi u <+ psi u' → u.length = u'.length →
    Forall₂ (· ≤ ·) u u'
  | [], [], _, _ => Forall₂.nil
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | c :: v, c' :: v', hs, hl => by
    simp only [length_cons, Nat.add_right_cancel_iff] at hl
    rw [psi_cons, psi_cons, cons_sublist_cons] at hs
    cases c <;> cases c'
    · exact Forall₂.cons le_rfl (le_of_psi_sub (by simpa [oo] using hs) hl)
    · exact Forall₂.cons (by decide)
        (le_of_psi_sub (psi_sub_of_sub_true_cons (by simpa [oo] using hs)) hl)
    · exfalso
      simp only [oo, ↓reduceIte, Bool.false_eq_true, nil_append, singleton_append] at hs
      rcases v' with _ | ⟨c'', v''⟩
      · obtain rfl : v = [] := by simpa using hl
        simp at hs
      · rw [psi_cons, true_cons_sub_false_cons] at hs
        have := hs.count_le false
        simp only [count_cons, count_append, count_false_psi] at this
        simp only [length_cons] at hl
        cases c'' <;> simp [oo] at this <;> omega
    · exact Forall₂.cons le_rfl (le_of_psi_sub (by simpa [oo] using hs) hl)

theorem psi_inj {u u' : List Bool} (h : psi u = psi u') : u = u' := by
  have hl : u.length = u'.length := by
    have := congrArg (List.count false) h
    rwa [count_false_psi, count_false_psi] at this
  have h1 := le_of_psi_sub (h ▸ Sublist.refl _) hl
  have h2 := le_of_psi_sub (h ▸ Sublist.refl _) hl.symm
  clear h hl
  induction h1 with
  | nil => rfl
  | @cons a b l l' hab _ ih =>
    cases h2 with
    | cons hba h2' => rw [le_antisymm hab hba, ih h2']

/-- **A string of `0`s and at most `m` `0`s, under `(01)^m`, with all `m` zeros,
is `ψ(U)`.** -/
theorem eq_psi_of_sub_ab : ∀ (m : ℕ) (X : List Bool), X <+ ab m → X.count false = m →
    ∃ u, u.length = m ∧ X = psi u
  | 0, X, h, _ => ⟨[], rfl, by simpa using h⟩
  | m + 1, [], _, hc => by simp at hc
  | m + 1, true :: X', h, hc => by
    exfalso
    rw [ab_succ, true_cons_sub_false_cons, cons_sublist_cons] at h
    have := h.count_le false
    rw [count_false_ab] at this
    simp at hc
    omega
  | m + 1, false :: X', h, hc => by
    rw [ab_succ, cons_sublist_cons] at h
    simp only [count_cons_self, Nat.add_right_cancel_iff] at hc
    rcases X' with _ | ⟨b, X''⟩
    · simp at hc
      subst hc
      exact ⟨[false], rfl, rfl⟩
    · cases b
      · obtain ⟨u, hu, hX⟩ :=
          eq_psi_of_sub_ab m (false :: X'') (false_cons_sub_true_cons.mp h) hc
        exact ⟨false :: u, by simp [hu], by simp [oo, ← hX]⟩
      · rw [cons_sublist_cons] at h
        simp only [count_cons, beq_iff_eq, Bool.true_eq_false, ↓reduceIte, Nat.add_zero] at hc
        obtain ⟨u, hu, rfl⟩ := eq_psi_of_sub_ab m X'' h hc
        exact ⟨true :: u, by simp [hu], by simp [oo]⟩

/-! ### No two consecutive `1`s -/

/-- No two consecutive `1`s. -/
def no11 : List Bool → Prop
  | a :: b :: t => ¬(a = true ∧ b = true) ∧ no11 (b :: t)
  | _ => True

@[simp] theorem no11_nil : no11 [] := trivial

theorem no11_false_cons (l : List Bool) : no11 (false :: l) ↔ no11 l := by
  cases l <;> simp [no11]

theorem no11_true_cons (l : List Bool) : no11 (true :: l) ↔ no11 l ∧ l.head? ≠ some true := by
  cases l with
  | nil => simp [no11]
  | cons b t => cases b <;> simp [no11]

theorem no11_tail {a : Bool} {l : List Bool} (h : no11 (a :: l)) : no11 l := by
  cases a
  · exact (no11_false_cons l).mp h
  · exact ((no11_true_cons l).mp h).1

theorem no11_of_append {l₁ l₂ : List Bool} (h : no11 (l₁ ++ l₂)) : no11 l₂ := by
  induction l₁ with
  | nil => exact h
  | cons a l ih => exact ih (no11_tail h)

theorem no11_ab (k : ℕ) : no11 (ab k) ∧ (ab k).head? ≠ some true := by
  induction k with
  | zero => simp
  | succ k ih => simp [no11_false_cons, no11_true_cons, ih]

theorem no11_Sx : ∀ (e : List Bool), no11 (Sx e) ∧ (Sx e).head? ≠ some true
  | [] => by simp [Sx]
  | [b] => by cases b <;> simp [Sx, zo, no11]
  | b :: c :: r => by
    have ih := no11_Sx (c :: r)
    cases b <;> simp [Sx, zo, no11_false_cons, no11_true_cons, ih]

theorem exists_11_of_not_no11 : ∀ (X : List Bool), ¬ no11 X →
    ∃ A B, X = A ++ true :: true :: B
  | [] => by simp
  | [_] => by simp [no11]
  | a :: b :: t => by
    intro h
    simp only [no11, not_and_or] at h
    by_cases hab : a = true ∧ b = true
    · obtain ⟨rfl, rfl⟩ := hab
      exact ⟨[], t, rfl⟩
    · have h' : ¬ no11 (b :: t) := by tauto
      obtain ⟨A, B, hAB⟩ := exists_11_of_not_no11 (b :: t) h'
      exact ⟨a :: A, B, by rw [cons_append, ← hAB]⟩

theorem ins0_aux : ∀ (S : List Bool) (Y : List Bool), no11 S → true :: true :: Y <+ S →
    true :: false :: true :: Y <+ S
  | [], _, _, h => by simp at h
  | false :: T, Y, hn, h =>
    (ins0_aux T Y ((no11_false_cons T).mp hn) (true_cons_sub_false_cons.mp h)).cons _
  | true :: T, Y, hn, h => by
    rw [no11_true_cons] at hn
    rcases sublist_cons_iff.mp h with h1 | ⟨r, hr, h2⟩
    · exact (ins0_aux T Y hn.1 h1).cons _
    · obtain rfl := (List.cons.inj hr).2
      rcases T with _ | ⟨b, T'⟩
      · simp at h2
      · cases b
        · rw [true_cons_sub_false_cons] at h2
          exact cons_sublist_cons.mpr (cons_sublist_cons.mpr h2)
        · simp at hn

/-- **Observation 2**, the key step: in a string with no `11`, a `11` of a
subsequence can be widened to `101`. -/
theorem ins0 {S X Y : List Bool} (hS : no11 S) (h : X ++ true :: true :: Y <+ S) :
    X ++ true :: false :: true :: Y <+ S := by
  obtain ⟨r₁, r₂, rfl, h1, h2⟩ := append_sublist_iff.mp h
  exact h1.append (ins0_aux r₂ Y (no11_of_append hS) h2)

theorem eq_psi_of_no11 : ∀ (X : List Bool), no11 X → X.head? ≠ some true → ∃ u, X = psi u
  | [], _, _ => ⟨[], rfl⟩
  | true :: _, _, h => by simp at h
  | [false], _, _ => ⟨[false], rfl⟩
  | false :: false :: t, hn, _ => by
    obtain ⟨u, hu⟩ := eq_psi_of_no11 (false :: t) ((no11_false_cons _).mp hn) (by simp)
    exact ⟨false :: u, by rw [psi_cons, ← hu]; rfl⟩
  | false :: true :: t, hn, _ => by
    rw [no11_false_cons, no11_true_cons] at hn
    obtain ⟨u, hu⟩ := eq_psi_of_no11 t hn.1 hn.2
    exact ⟨true :: u, by rw [psi_cons, ← hu]; rfl⟩

/-! ### Pointwise order -/

theorem forall₂_le_iff {e u : List Bool} : Forall₂ (· ≤ ·) e u ↔
    e.length = u.length ∧ ∀ i (h1 : i < e.length) (h2 : i < u.length), e[i] ≤ u[i] := by
  rw [forall₂_iff_get]
  simp

theorem le_set_true (u : List Bool) (a : ℕ) : Forall₂ (· ≤ ·) u (u.set a true) := by
  rw [forall₂_le_iff]
  refine ⟨by simp, fun i h1 h2 => ?_⟩
  rw [getElem_set]
  split_ifs
  · exact Bool.le_true _
  · exact le_rfl

theorem exists_of_le_ne {u u' : List Bool} (h : Forall₂ (· ≤ ·) u u') (hne : u ≠ u') :
    ∃ a, ∃ h : a < u.length, u[a] = false ∧ ∃ h' : a < u'.length, u'[a] = true := by
  rw [forall₂_le_iff] at h
  by_contra hc
  push Not at hc
  apply hne
  refine List.ext_getElem h.1 fun i h1 h2 => ?_
  have := h.2 i h1 h2
  cases hu : u[i] <;> cases hu' : u'[i]
  · rfl
  · exact absurd hu' (hc i h1 hu h2)
  · rw [hu, hu'] at this; exact absurd this (by decide)
  · rfl

theorem le_trans_set {e u u' : List Bool} {a : ℕ} (h1 : Forall₂ (· ≤ ·) e (u.set a true))
    (h2 : Forall₂ (· ≤ ·) u u') (ha : ∃ h : a < u'.length, u'[a] = true) :
    Forall₂ (· ≤ ·) e u' := by
  rw [forall₂_le_iff] at h1 h2 ⊢
  obtain ⟨ha, ha'⟩ := ha
  refine ⟨by simpa [h2.1] using h1.1, fun i hi1 hi2 => ?_⟩
  have := h1.2 i hi1 (by simpa using hi1.trans_eq (by simpa using h1.1))
  rw [getElem_set] at this
  split_ifs at this with hai
  · subst hai; rw [ha']; exact Bool.le_true _
  · exact this.trans (h2.2 i (by simpa [h1.1] using hi1) hi2)

theorem one_false_of_count : ∀ (u : List Bool), u.count true + 1 = u.length →
    ∃ a, ∃ h : a < u.length, u[a] = false ∧ ∀ j (hj : j < u.length), j ≠ a → u[j] = true
  | [], h => by simp at h
  | c :: v, h => by
    cases c
    · simp only [count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
        length_cons, Nat.add_right_cancel_iff] at h
      have hall := count_eq_length.mp h
      refine ⟨0, by simp, rfl, fun j hj hj0 => ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp only [getElem_cons_succ]
      exact (hall _ (getElem_mem _)).symm
    · simp only [count_cons_self, length_cons, Nat.add_right_cancel_iff] at h
      obtain ⟨a, ha, hfa, hall⟩ := one_false_of_count v h
      refine ⟨a + 1, by simp [ha], by simpa using hfa, fun j hj hja => ?_⟩
      rcases j with _ | j
      · rfl
      · simp only [getElem_cons_succ]
        exact hall j (by simpa using hj) (by omega)

/-! ### The maximal common subsequences -/

section MCS

variable (m : ℕ) (es : List (List Bool))

/-- The strings `S(H)` of the hypergraph whose hyperedges are `es`. -/
def strs : Problem.Instance := ab m :: es.map Sx

/-- `u` is independent: it contains no hyperedge. -/
def IndepL (u : List Bool) : Prop := ∀ e ∈ es, ¬ Forall₂ (· ≤ ·) e u

/-- `u` is a maximal independent set of the hypergraph on `m` vertices. -/
def MISL (u : List Bool) : Prop :=
  u.length = m ∧ IndepL es u ∧
    ∀ a (h : a < u.length), u[a] = false → ¬ IndepL es (u.set a true)

variable {m es}

theorem common_iff (X : List Bool) :
    Problem.IsCommonSubseq (strs m es) X ↔ X <+ ab m ∧ ∀ e ∈ es, X <+ Sx e := by
  simp [Problem.IsCommonSubseq, strs, Problem.IsSubseq]

variable (hm : 2 ≤ m) (hlen : ∀ e ∈ es, e.length = m)
  (hcov : ∀ a (h : a < m), ∃ e ∈ es, ∃ h' : a < e.length, e[a] = false)
include hm hlen hcov

theorem w_common : Problem.IsCommonSubseq (strs m es) (ab (m - 1)) := by
  rw [common_iff]
  refine ⟨ab_mono (by omega), fun e he => ?_⟩
  have := ab_sub_Sx e
  rwa [hlen e he] at this

theorem psi_common {u : List Bool} (hu : u.length = m) (hi : IndepL es u) :
    Problem.IsCommonSubseq (strs m es) (psi u) := by
  rw [common_iff]
  refine ⟨hu ▸ psi_sub_ab u, fun e he => psi_sub_Sx e u (by rw [hlen e he, hu]) (hi e he)⟩

theorem starts_false {S : List Bool} (hS : S ∈ strs m es) : ∃ S', S = false :: S' := by
  simp only [strs, mem_cons, mem_map] at hS
  rcases hS with rfl | ⟨e, he, rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact ⟨_, rfl⟩
  · have := hlen e he
    obtain ⟨b, c, r, rfl⟩ : ∃ b c r, e = b :: c :: r := by
      match e with
      | b :: c :: r => exact ⟨b, c, r, rfl⟩
      | [] => simp at this; omega
      | [_] => simp at this; omega
    cases b <;> exact ⟨_, rfl⟩

theorem no11_strs {S : List Bool} (hS : S ∈ strs m es) : no11 S := by
  simp only [strs, mem_cons, mem_map] at hS
  rcases hS with rfl | ⟨e, he, rfl⟩
  · exact (no11_ab m).1
  · exact (no11_Sx e).1

theorem count_true_le {X : List Bool} (hX : Problem.IsCommonSubseq (strs m es) X) :
    X.count true ≤ m - 1 := by
  obtain ⟨e, he, -⟩ := hcov 0 (by omega)
  rw [common_iff] at hX
  have := (hX.2 e he).count_le true
  rwa [count_true_Sx, hlen e he] at this

theorem count_false_le {X : List Bool} (hX : Problem.IsCommonSubseq (strs m es) X) :
    X.count false ≤ m := by
  rw [common_iff] at hX
  have := hX.1.count_le false
  rwa [count_false_ab] at this

/-- **Lemma 4**: `(01)^(m-1)` is an MCS. -/
theorem w_isMCS : Problem.IsMCS (strs m es) (ab (m - 1)) := by
  refine ⟨w_common hm hlen hcov, fun Y hwY hY => ?_⟩
  by_contra hne
  have hlt : (ab (m - 1)).length < Y.length := by
    rcases Nat.lt_or_ge (ab (m - 1)).length Y.length with h | h
    · exact h
    · exact absurd (hwY.eq_of_length (le_antisymm hwY.length_le h)).symm hne
  have hct := count_true_le hm hlen hcov hY
  have hcf := count_false_le hm hlen hcov hY
  have hct' := hwY.count_le true
  rw [count_true_ab] at hct'
  have hsum := count_true_add_count_false Y
  have hsum' := count_true_add_count_false (ab (m - 1))
  rw [count_true_ab, count_false_ab] at hsum'
  obtain ⟨u, hu, rfl⟩ := eq_psi_of_sub_ab m Y ((common_iff Y).mp hY).1 (by omega)
  rw [count_true_psi] at hct hct'
  obtain ⟨a, ha, hfa, hall⟩ := one_false_of_count u (by omega)
  obtain ⟨e, he, hae, hea⟩ := hcov a (hu ▸ ha)
  have hle : Forall₂ (· ≤ ·) e u := by
    rw [forall₂_le_iff]
    refine ⟨by rw [hlen e he, hu], fun i h1 h2 => ?_⟩
    by_cases hia : i = a
    · subst hia; rw [hea]; exact Bool.false_le _
    · rw [hall i h2 hia]; exact Bool.le_true _
  exact (not_psi_sub_Sx e u hle (by rintro rfl; have := hlen _ he; simp at this; omega)).1
    (((common_iff _).mp hY).2 e he)

/-- `ψ(U)` is an MCS for every maximal independent set `U`. -/
theorem psi_isMCS {u : List Bool} (hu : MISL m es u) : Problem.IsMCS (strs m es) (psi u) := by
  refine ⟨psi_common hm hlen hcov hu.1 hu.2.1, fun Y hpY hY => ?_⟩
  have hcf := count_false_le hm hlen hcov hY
  have hcf' := hpY.count_le false
  rw [count_false_psi, hu.1] at hcf'
  obtain ⟨u', hu', rfl⟩ := eq_psi_of_sub_ab m Y ((common_iff Y).mp hY).1 (by omega)
  have hle := le_of_psi_sub hpY (by rw [hu.1, hu'])
  by_cases heq : u = u'
  · rw [heq]
  exfalso
  obtain ⟨a, ha, hfa, ha'⟩ := exists_of_le_ne hle heq
  have hni := hu.2.2 a ha hfa
  simp only [IndepL, not_forall, not_not] at hni
  obtain ⟨e, he, hle'⟩ := hni
  have hle'' := le_trans_set hle' hle ha'
  exact (not_psi_sub_Sx e u' hle'' (by rintro rfl; have := hlen _ he; simp at this; omega)).1
    (((common_iff _).mp hY).2 e he)

/-- **Theorem 1.2**: the MCSs of `S(H)` are `(01)^(m-1)` and the strings `ψ(U)` of
the maximal independent sets. -/
theorem isMCS_iff (X : List Bool) :
    Problem.IsMCS (strs m es) X ↔ X = ab (m - 1) ∨ ∃ u, MISL m es u ∧ X = psi u := by
  constructor
  · rintro ⟨hX, hmax⟩
    -- no `11`
    have hn : no11 X := by
      by_contra hn
      obtain ⟨A, B, rfl⟩ := exists_11_of_not_no11 X hn
      have hc : Problem.IsCommonSubseq (strs m es) (A ++ true :: false :: true :: B) :=
        fun S hS => ins0 (no11_strs hm hlen hcov hS) (hX S hS)
      have := hmax _ ((Sublist.refl A).append ((sublist_cons_self _ _).cons_cons _)) hc
      have := congrArg List.length this
      simp at this
    -- starts with `0`
    have hh : X.head? ≠ some true := by
      intro hh
      obtain ⟨X', rfl⟩ : ∃ X', X = true :: X' := by
        rcases X with _ | ⟨b, X'⟩
        · simp at hh
        · simp at hh; exact ⟨X', by rw [hh]⟩
      have hc : Problem.IsCommonSubseq (strs m es) (false :: true :: X') := by
        intro S hS
        obtain ⟨S', rfl⟩ := starts_false hm hlen hcov hS
        exact cons_sublist_cons.mpr (true_cons_sub_false_cons.mp (hX _ hS))
      have := hmax _ (sublist_cons_self _ _) hc
      simp at this
    obtain ⟨u, rfl⟩ := eq_psi_of_no11 X hn hh
    have hcf := count_false_le hm hlen hcov hX
    rw [count_false_psi] at hcf
    rcases Nat.lt_or_ge u.length m with hlt | hge
    · left
      have hsub : psi u <+ ab (m - 1) := (psi_sub_ab u).trans (ab_mono (by omega))
      exact (hmax _ hsub (w_common hm hlen hcov)).symm
    · right
      have hum : u.length = m := le_antisymm hcf hge
      have hind : IndepL es u := fun e he hle =>
        (not_psi_sub_Sx e u hle (by rintro rfl; have := hlen _ he; simp at this; omega)).1
          (((common_iff _).mp hX).2 e he)
      refine ⟨u, ⟨hum, hind, fun a ha hfa hi => ?_⟩, rfl⟩
      have hc := psi_common hm hlen hcov (u := u.set a true) (by simp [hum]) hi
      have := psi_inj (hmax _ (psi_mono (le_set_true u a)) hc)
      have h2 := congrArg (fun l => l[a]?) this
      simp [ha, hfa] at h2
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · exact w_isMCS hm hlen hcov
    · exact psi_isMCS hm hlen hcov hu

/-- **The count**: the number of MCSs of `S(H)` is one more than the number of
maximal independent sets. -/
theorem count_eq : Problem.count (strs m es) = Nat.card {u // MISL m es u} + 1 := by
  rw [Problem.count_eq_ncard]
  have hset : {X | Problem.IsMCS (strs m es) X} = insert (ab (m - 1)) (psi '' {u | MISL m es u}) := by
    ext X
    rw [Set.mem_ofPred_eq, isMCS_iff hm hlen hcov, Set.mem_insert_iff, Set.mem_image]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro (h | ⟨u, hu, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨u, hu, rfl⟩
    · rintro (h | ⟨u, hu, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨u, hu, rfl⟩
  have hfin : {u | MISL m es u}.Finite :=
    (List.finite_length_eq Bool m).subset fun u hu => hu.1
  have hnot : ab (m - 1) ∉ psi '' {u | MISL m es u} := by
    rintro ⟨u, hu, hw⟩
    have := congrArg (List.count false) hw
    rw [count_false_psi, count_false_ab, hu.1] at this
    omega
  rw [hset, Set.ncard_insert_of_notMem hnot (hfin.image _),
    Set.ncard_image_of_injective _ (fun _ _ h => psi_inj h), ← Nat.card_coe_set_eq]
  rfl

end MCS

end MCSProof
