import Proof.Decode
import Proof.Bin

/-!
# Bit positions

Single elements and triples of elements of a well-formed structure, ordered
along `lt` (lexicographically for triples), serve as bit positions. This file
relates the first-order definable notions (first, last, successor, order) to the
ranks `pos` and `r3`, and defines the numbers carried by predicates on
positions.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

variable {A : Type} [L.Structure A] [Fintype A] (h : WFP A)

/-- The number of elements. -/
abbrev nA (A : Type) [Fintype A] : ℕ := Fintype.card A

theorem card_CP' : (CP A).card = nA A := rfl

theorem pos_lt (a : A) : (pos h a).val < nA A := (pos h a).isLt

/-- An element from a rank. -/
noncomputable def elN (i : ℕ) (hi : i < nA A) : A := el A ⟨i, hi⟩

theorem pos_elN {i : ℕ} (hi : i < nA A) : (pos h (elN i hi)).val = i := by
  simp [elN, pos_el]

/-- Digits in base `n`. -/
theorem digits3 {n a0 a1 a2 : ℕ} (h1 : a1 < n) (h2 : a2 < n) :
    (a0 * n ^ 2 + a1 * n + a2) % n = a2 ∧ (a0 * n ^ 2 + a1 * n + a2) / n % n = a1 ∧
      (a0 * n ^ 2 + a1 * n + a2) / n / n = a0 := by
  have hn : 0 < n := by omega
  have e : a0 * n ^ 2 + a1 * n + a2 = a2 + n * (a0 * n + a1) := by ring
  rw [e]
  refine ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2], ?_, ?_⟩
  · rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h2, zero_add,
      Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  · rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h2, zero_add,
      Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h1, zero_add]

theorem digits3_inj {n a0 a1 a2 b0 b1 b2 : ℕ} (h1 : a1 < n) (h2 : a2 < n) (g1 : b1 < n)
    (g2 : b2 < n) (e : a0 * n ^ 2 + a1 * n + a2 = b0 * n ^ 2 + b1 * n + b2) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
  obtain ⟨x2, x1, x0⟩ := digits3 (a0 := a0) h1 h2
  obtain ⟨y2, y1, y0⟩ := digits3 (a0 := b0) g1 g2
  rw [e] at x2 x1 x0
  exact ⟨x0.symm.trans y0, x1.symm.trans y1, x2.symm.trans y2⟩

/-- The rank of a position triple. -/
noncomputable def r3 (p : Fin 3 → A) : ℕ :=
  (pos h (p 0)).val * nA A ^ 2 + (pos h (p 1)).val * nA A + (pos h (p 2)).val

theorem r3_lt (p : Fin 3 → A) : r3 h p < nA A ^ 3 := by
  have h0 := pos_lt h (p 0)
  have h1 := pos_lt h (p 1)
  have h2 := pos_lt h (p 2)
  unfold r3
  have : (pos h (p 0)).val * nA A ^ 2 + (pos h (p 1)).val * nA A + (pos h (p 2)).val <
      ((pos h (p 0)).val + 1) * nA A ^ 2 := by nlinarith
  calc _ < ((pos h (p 0)).val + 1) * nA A ^ 2 := this
    _ ≤ nA A * nA A ^ 2 := Nat.mul_le_mul_right _ h0
    _ = nA A ^ 3 := by ring

theorem nA_pos_of {i : ℕ} (hi : i < nA A ^ 3) : 0 < nA A :=
  Nat.pos_of_ne_zero fun h0 => by simp [h0] at hi

/-- The triple of a rank. -/
noncomputable def unr3 (i : ℕ) (hi : i < nA A ^ 3) : Fin 3 → A :=
  ![elN (i / nA A / nA A) (by
      rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by
        have := nA_pos_of hi; positivity)]
      rw [show nA A * (nA A * nA A) = nA A ^ 3 by ring]; exact hi),
    elN (i / nA A % nA A) (Nat.mod_lt _ (nA_pos_of hi)),
    elN (i % nA A) (Nat.mod_lt _ (nA_pos_of hi))]

theorem r3_unr3 {i : ℕ} (hi : i < nA A ^ 3) : r3 h (unr3 i hi) = i := by
  have hN := nA_pos_of hi
  unfold r3 unr3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, pos_elN]
  have e1 := Nat.div_add_mod i (nA A)
  have e2 := Nat.div_add_mod (i / nA A) (nA A)
  rw [pow_two]
  nlinarith

theorem r3_inj {p q : Fin 3 → A} (hpq : r3 h p = r3 h q) : p = q := by
  unfold r3 at hpq
  obtain ⟨d0, d1, d2⟩ := digits3_inj (pos_lt h (p 1)) (pos_lt h (p 2)) (pos_lt h (q 1))
    (pos_lt h (q 2)) hpq
  funext i
  fin_cases i
  · exact pos_injective h (Fin.ext d0)
  · exact pos_injective h (Fin.ext d1)
  · exact pos_injective h (Fin.ext d2)

theorem unr3_r3 (p : Fin 3 → A) : unr3 (r3 h p) (r3_lt h p) = p :=
  r3_inj h (r3_unr3 h (r3_lt h p))

/-! ### First-order notions on single elements -/

/-- The first element. -/
def IsFirst (a : A) : Prop := ∀ b, ¬ Lt b a
/-- The last element. -/
def IsLast (a : A) : Prop := ∀ b, ¬ Lt a b
/-- The successor. -/
def IsSucc (a b : A) : Prop := Lt a b ∧ ∀ c, ¬ (Lt a c ∧ Lt c b)

theorem isFirst_iff (a : A) : IsFirst a ↔ (pos h a).val = 0 := by
  constructor
  · intro ha
    by_contra hne
    have hp : 0 < (pos h a).val := Nat.pos_of_ne_zero hne
    have hlt : 0 < nA A := by have := pos_lt h a; omega
    exact ha (elN 0 hlt) ((lt_iff_pos h _ _).mpr (by rw [Fin.lt_def, pos_elN]; exact hp))
  · intro ha b hb
    rw [lt_iff_pos h, Fin.lt_def, ha] at hb
    omega

theorem isLast_iff (a : A) : IsLast a ↔ (pos h a).val + 1 = nA A := by
  have := pos_lt h a
  constructor
  · intro ha
    by_contra hne
    exact ha (elN ((pos h a).val + 1) (by omega))
      ((lt_iff_pos h _ _).mpr (by rw [Fin.lt_def, pos_elN]; omega))
  · intro ha b hb
    rw [lt_iff_pos h, Fin.lt_def] at hb
    have := pos_lt h b
    omega

theorem isSucc_iff (a b : A) : IsSucc a b ↔ (pos h b).val = (pos h a).val + 1 := by
  constructor
  · rintro ⟨hab, hno⟩
    rw [lt_iff_pos h, Fin.lt_def] at hab
    by_contra hne
    have := pos_lt h b
    exact hno (elN ((pos h a).val + 1) (by omega))
      ⟨(lt_iff_pos h _ _).mpr (by rw [Fin.lt_def, pos_elN]; omega),
       (lt_iff_pos h _ _).mpr (by rw [Fin.lt_def, pos_elN]; omega)⟩
  · intro hb
    refine ⟨(lt_iff_pos h _ _).mpr (by rw [Fin.lt_def]; omega), fun c ⟨h1, h2⟩ => ?_⟩
    rw [lt_iff_pos h, Fin.lt_def] at h1 h2
    omega

/-! ### First-order notions on triples -/

/-- The first triple. -/
def IsFirst3 (p : Fin 3 → A) : Prop := IsFirst (p 0) ∧ IsFirst (p 1) ∧ IsFirst (p 2)
/-- The last triple. -/
def IsLast3 (p : Fin 3 → A) : Prop := IsLast (p 0) ∧ IsLast (p 1) ∧ IsLast (p 2)
/-- The successor of a triple. -/
def IsSucc3 (p q : Fin 3 → A) : Prop :=
  (p 0 = q 0 ∧ p 1 = q 1 ∧ IsSucc (p 2) (q 2)) ∨
  (p 0 = q 0 ∧ IsSucc (p 1) (q 1) ∧ IsLast (p 2) ∧ IsFirst (q 2)) ∨
  (IsSucc (p 0) (q 0) ∧ IsLast (p 1) ∧ IsLast (p 2) ∧ IsFirst (q 1) ∧ IsFirst (q 2))
/-- The lexicographic order of triples. -/
def Lt3 (p q : Fin 3 → A) : Prop :=
  Lt (p 0) (q 0) ∨ (p 0 = q 0 ∧ Lt (p 1) (q 1)) ∨ (p 0 = q 0 ∧ p 1 = q 1 ∧ Lt (p 2) (q 2))
/-- The low positions: the first `|A|` ones. -/
def IsLow (p : Fin 3 → A) : Prop := IsFirst (p 0) ∧ IsFirst (p 1)

theorem peq_iff (a b : A) : a = b ↔ (pos h a).val = (pos h b).val :=
  ⟨fun e => by rw [e], fun e => pos_injective h (Fin.ext e)⟩

theorem isFirst3_iff (p : Fin 3 → A) : IsFirst3 p ↔ r3 h p = 0 := by
  have hN : 0 < nA A := by have := pos_lt h (p 0); omega
  simp only [IsFirst3, isFirst_iff h]
  unfold r3
  constructor
  · rintro ⟨a, b, c⟩; rw [a, b, c]; ring
  · intro e
    have e' : (pos h (p 0)).val * nA A ^ 2 + (pos h (p 1)).val * nA A + (pos h (p 2)).val =
        0 * nA A ^ 2 + 0 * nA A + 0 := by rw [e]; ring
    obtain ⟨a, b, c⟩ := digits3_inj (pos_lt h (p 1)) (pos_lt h (p 2)) hN hN e'
    exact ⟨a, b, c⟩

theorem isLast3_iff (p : Fin 3 → A) : IsLast3 p ↔ r3 h p + 1 = nA A ^ 3 := by
  have h0 := pos_lt h (p 0)
  have hN : 0 < nA A := by omega
  obtain ⟨m, hm⟩ : ∃ m, nA A = m + 1 := ⟨nA A - 1, by omega⟩
  have em : nA A ^ 3 = m * nA A ^ 2 + m * nA A + m + 1 := by rw [hm]; ring
  simp only [IsLast3, isLast_iff h]
  unfold r3
  rw [em]
  constructor
  · rintro ⟨a, b, c⟩
    rw [show (pos h (p 0)).val = m by omega, show (pos h (p 1)).val = m by omega,
      show (pos h (p 2)).val = m by omega]
  · intro e
    have e' : (pos h (p 0)).val * nA A ^ 2 + (pos h (p 1)).val * nA A + (pos h (p 2)).val =
        m * nA A ^ 2 + m * nA A + m := by omega
    obtain ⟨a, b, c⟩ := digits3_inj (pos_lt h (p 1)) (pos_lt h (p 2)) (by omega) (by omega) e'
    omega

theorem isSucc3_iff (p q : Fin 3 → A) : IsSucc3 p q ↔ r3 h q = r3 h p + 1 := by
  have h0 := pos_lt h (p 0); have h1 := pos_lt h (p 1); have h2 := pos_lt h (p 2)
  have g0 := pos_lt h (q 0); have g1 := pos_lt h (q 1); have g2 := pos_lt h (q 2)
  simp only [IsSucc3, isSucc_iff h, isLast_iff h, isFirst_iff h, peq_iff h]
  unfold r3
  set a0 := (pos h (p 0)).val; set a1 := (pos h (p 1)).val; set a2 := (pos h (p 2)).val
  set b0 := (pos h (q 0)).val; set b1 := (pos h (q 1)).val; set b2 := (pos h (q 2)).val
  set n := nA A
  constructor
  · rintro (⟨a, b, c⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d, e⟩)
    · rw [a, b, c]; ring
    · rw [a, b, d]
      have : a2 + 1 = n := c
      nlinarith
    · rw [a, d, e]
      have hb : a1 + 1 = n := b
      have hc : a2 + 1 = n := c
      nlinarith
  · intro e
    by_cases c2 : a2 + 1 < n
    · left
      have e' : b0 * n ^ 2 + b1 * n + b2 = a0 * n ^ 2 + a1 * n + (a2 + 1) := by omega
      obtain ⟨x, y, z⟩ := digits3_inj g1 g2 h1 c2 e'
      exact ⟨x.symm, y.symm, z⟩
    · right
      have ha2 : a2 + 1 = n := by omega
      by_cases c1 : a1 + 1 < n
      · left
        have e' : b0 * n ^ 2 + b1 * n + b2 = a0 * n ^ 2 + (a1 + 1) * n + 0 := by
          rw [e]; nlinarith
        obtain ⟨x, y, z⟩ := digits3_inj g1 g2 c1 (by omega) e'
        exact ⟨x.symm, y, ha2, z⟩
      · right
        have ha1 : a1 + 1 = n := by omega
        have e' : b0 * n ^ 2 + b1 * n + b2 = (a0 + 1) * n ^ 2 + 0 * n + 0 := by
          rw [e]; nlinarith
        obtain ⟨x, y, z⟩ := digits3_inj g1 g2 (by omega) (by omega) e'
        exact ⟨x, ha1, ha2, y, z⟩

theorem lt3_iff (p q : Fin 3 → A) : Lt3 p q ↔ r3 h p < r3 h q := by
  have h0 := pos_lt h (p 0); have h1 := pos_lt h (p 1); have h2 := pos_lt h (p 2)
  have g0 := pos_lt h (q 0); have g1 := pos_lt h (q 1); have g2 := pos_lt h (q 2)
  simp only [Lt3, lt_iff_pos h, Fin.lt_def, peq_iff h]
  unfold r3
  set a0 := (pos h (p 0)).val; set a1 := (pos h (p 1)).val; set a2 := (pos h (p 2)).val
  set b0 := (pos h (q 0)).val; set b1 := (pos h (q 1)).val; set b2 := (pos h (q 2)).val
  set n := nA A
  constructor
  · rintro (a | ⟨a, b⟩ | ⟨a, b, c⟩)
    · have : (a0 + 1) * n ^ 2 ≤ b0 * n ^ 2 := Nat.mul_le_mul_right _ a
      nlinarith
    · rw [a]; nlinarith
    · rw [a, b]; omega
  · intro hlt
    rcases lt_trichotomy a0 b0 with c | c | c
    · exact Or.inl c
    · right
      rw [c] at hlt
      rcases lt_trichotomy a1 b1 with d | d | d
      · exact Or.inl ⟨c, d⟩
      · right; rw [d] at hlt; exact ⟨c, d, by omega⟩
      · exfalso; nlinarith
    · exfalso
      have : (b0 + 1) * n ^ 2 ≤ a0 * n ^ 2 := Nat.mul_le_mul_right _ c
      nlinarith

theorem isLow_iff (p : Fin 3 → A) : IsLow p ↔ r3 h p < nA A := by
  have h0 := pos_lt h (p 0); have h1 := pos_lt h (p 1); have h2 := pos_lt h (p 2)
  simp only [IsLow, isFirst_iff h]
  unfold r3
  constructor
  · rintro ⟨a, b⟩; rw [a, b]; simpa using h2
  · intro hlt
    constructor
    · by_contra hne
      have : 0 < (pos h (p 0)).val := Nat.pos_of_ne_zero hne
      nlinarith
    · by_contra hne
      have : 0 < (pos h (p 1)).val := Nat.pos_of_ne_zero hne
      nlinarith

/-! ### Numbers on positions -/

open Classical in
/-- The bits of a predicate on triples, indexed by rank. -/
noncomputable def bits3 (X : (Fin 3 → A) → Prop) : ℕ → Bool :=
  fun i => decide (∃ hi : i < nA A ^ 3, X (unr3 i hi))

/-- The number carried by a predicate on triples. -/
noncomputable def num3 (X : (Fin 3 → A) → Prop) : ℕ := bv (nA A ^ 3) (bits3 X)

open Classical in
/-- The bits of a predicate on single elements, indexed by `pos`. -/
noncomputable def bits1 (X : A → Prop) : ℕ → Bool :=
  fun i => decide (∃ b, (pos h b).val = i ∧ X b)

/-- The number carried by a predicate on single elements. -/
noncomputable def num1 (X : A → Prop) : ℕ := bv (nA A) (bits1 h X)

open Classical in
theorem bits3_r3 (X : (Fin 3 → A) → Prop) (p : Fin 3 → A) :
    bits3 X (r3 h p) = decide (X p) := by
  simp only [bits3]
  congr 1
  apply propext
  constructor
  · rintro ⟨hi, hx⟩; rwa [unr3_r3] at hx
  · intro hx; exact ⟨r3_lt h p, by rwa [unr3_r3]⟩

open Classical in
theorem bits1_pos (X : A → Prop) (b : A) : bits1 h X (pos h b).val = decide (X b) := by
  simp only [bits1]
  congr 1
  apply propext
  constructor
  · rintro ⟨c, hc, hx⟩
    rw [pos_injective h (Fin.ext hc)] at hx; exact hx
  · intro hx; exact ⟨b, rfl, hx⟩

end Proof
