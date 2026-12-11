import Proof.NFA

/-!
# Words over the fixed alphabet: letters, binary counters, letter-set patterns
-/

namespace Red

/-- The fixed alphabet. -/
abbrev Ltr := Fin 8

/-- Letters: counter bits `0`, `1`; content letters `a`, `b`; cell start `#`; row separator `$`;
and two auxiliary letters `?` and `!`. -/
def b0 : Ltr := 0
def b1 : Ltr := 1
def la : Ltr := 2
def lb : Ltr := 3
def hs : Ltr := 4
def dl : Ltr := 5
def qm : Ltr := 6
def ex : Ltr := 7

/-- A counter bit. -/
def bitL (b : Bool) : Ltr := if b then b1 else b0

/-- The `N`-bit counter of `c`, least significant bit first. -/
def ctr (N c : ℕ) : List Ltr := (List.range N).map fun i => bitL (c.testBit i)

theorem length_ctr (N c : ℕ) : (ctr N c).length = N := by simp [ctr]

theorem getElem_ctr {N c j : ℕ} (h : j < (ctr N c).length) :
    (ctr N c)[j] = bitL (c.testBit j) := by simp [ctr]

theorem bitL_inj {b b' : Bool} : bitL b = bitL b' ↔ b = b' := by
  cases b <;> cases b' <;> decide

theorem ctr_zero (N : ℕ) : ctr N 0 = List.replicate N b0 := by
  apply List.ext_getElem (by simp [length_ctr])
  intro j h1 h2
  simp [getElem_ctr, bitL]

theorem ctr_max (N : ℕ) : ctr N (2 ^ N - 1) = List.replicate N b1 := by
  apply List.ext_getElem (by simp [length_ctr])
  intro j h1 h2
  rw [length_ctr] at h1
  simp only [getElem_ctr, List.getElem_replicate]
  rw [Nat.testBit_two_pow_sub_one]
  simp [bitL, h1]

theorem ctr_inj {N c c' : ℕ} (hc : c < 2 ^ N) (hc' : c' < 2 ^ N) (h : ctr N c = ctr N c') :
    c = c' := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < N
  · have := congrArg (fun l => l[j]?) h
    simp only [ctr, List.getElem?_map, List.getElem?_range hj, Option.map_some,
      Option.some.injEq] at this
    exact bitL_inj.1 this
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hc' (Nat.pow_le_pow_right (by omega) (by omega)))]

/-- Bits of a successor: bit `j` flips exactly when all lower bits are set. -/
theorem testBit_succ (c j : ℕ) :
    (c + 1).testBit j = (c.testBit j ^^ decide (∀ i < j, c.testBit i = true)) := by
  induction j generalizing c with
  | zero =>
    have : (∀ i < 0, c.testBit i = true) := fun i hi => absurd hi (Nat.not_lt_zero _)
    rw [decide_eq_true this, Bool.xor_true, Nat.testBit_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one c with h | h
    · have : (c + 1) % 2 = 1 := by omega
      simp [h, this]
    · have : (c + 1) % 2 = 0 := by omega
      simp [h, this]
  | succ j ih =>
    rw [Nat.testBit_add_one, Nat.testBit_add_one]
    have key : ∀ i, c.testBit (i + 1) = (c / 2).testBit i := fun i => Nat.testBit_add_one ..
    rcases Nat.mod_two_eq_zero_or_one c with h | h
    · have e : (c + 1) / 2 = c / 2 := by omega
      rw [e]
      have : ¬ ∀ i < j + 1, c.testBit i = true := by
        intro hall; have := hall 0 (by omega); simp [Nat.testBit_zero, h] at this
      rw [decide_eq_false this, Bool.xor_false]
    · have e : (c + 1) / 2 = c / 2 + 1 := by omega
      rw [e, ih (c / 2)]
      congr 1
      apply decide_eq_decide.2
      constructor
      · intro hall i hi
        rcases i with _ | i
        · simp [Nat.testBit_zero, h]
        · rw [key]; exact hall i (by omega)
      · intro hall i hi; rw [← key]; exact hall (i + 1) (by omega)

/-! ### Letter-set patterns -/

/-- `w` matches the pattern `P` letter by letter. -/
def Mt (w : List Ltr) (P : List (List ℕ)) : Prop := List.Forall₂ (fun a S => a.val ∈ S) w P

theorem mem_chain_iff_mt {P : List (List ℕ)} {w : List Ltr} :
    w ∈ (chain P).lang 8 ↔ Mt w P := by
  induction P generalizing w with
  | nil => rw [mem_chain_nil]; simp [Mt]
  | cons S P ih =>
    rw [mem_chain_cons]
    constructor
    · rintro ⟨a, w', rfl, ha, hw'⟩; exact List.Forall₂.cons ha (ih.1 hw')
    · intro h
      rcases w with _ | ⟨a, w'⟩
      · cases h
      · rcases h with _ | ⟨ha, hw'⟩
        exact ⟨a, w', rfl, ha, ih.2 hw'⟩

theorem mt_nil {w : List Ltr} : Mt w [] ↔ w = [] := by simp [Mt]

theorem mt_cons {w : List Ltr} {S : List ℕ} {P : List (List ℕ)} :
    Mt w (S :: P) ↔ ∃ a w', w = a :: w' ∧ a.val ∈ S ∧ Mt w' P := by
  constructor
  · intro h
    rcases w with _ | ⟨a, w'⟩
    · cases h
    · rcases h with _ | ⟨ha, hw'⟩; exact ⟨a, w', rfl, ha, hw'⟩
  · rintro ⟨a, w', rfl, ha, hw'⟩; exact List.Forall₂.cons ha hw'

theorem Mt.length_eq {w : List Ltr} {P : List (List ℕ)} (h : Mt w P) : w.length = P.length :=
  List.Forall₂.length_eq h

theorem mt_append {w : List Ltr} {P Q : List (List ℕ)} :
    Mt w (P ++ Q) ↔ ∃ w1 w2, w = w1 ++ w2 ∧ Mt w1 P ∧ Mt w2 Q := by
  induction P generalizing w with
  | nil => simp [mt_nil]
  | cons S P ih =>
    rw [List.cons_append, mt_cons]
    constructor
    · rintro ⟨a, w', rfl, ha, hw'⟩
      obtain ⟨w1, w2, rfl, h1, h2⟩ := ih.1 hw'
      exact ⟨a :: w1, w2, rfl, mt_cons.2 ⟨a, w1, rfl, ha, h1⟩, h2⟩
    · rintro ⟨w1, w2, rfl, h1, h2⟩
      obtain ⟨a, w1', rfl, ha, h1'⟩ := mt_cons.1 h1
      exact ⟨a, w1' ++ w2, rfl, ha, ih.2 ⟨w1', w2, rfl, h1', h2⟩⟩

theorem mt_append_of {w1 w2 : List Ltr} {P Q : List (List ℕ)} (h1 : Mt w1 P) (h2 : Mt w2 Q) :
    Mt (w1 ++ w2) (P ++ Q) := mt_append.2 ⟨w1, w2, rfl, h1, h2⟩

/-- Matching a concatenation of patterns where the first one has the length of the first word. -/
theorem mt_append_left {w1 w2 : List Ltr} {P Q : List (List ℕ)} (hl : w1.length = P.length) :
    Mt (w1 ++ w2) (P ++ Q) ↔ Mt w1 P ∧ Mt w2 Q := by
  rw [mt_append]
  constructor
  · rintro ⟨v1, v2, he, h1, h2⟩
    have hl' := h1.length_eq
    obtain ⟨rfl, rfl⟩ := List.append_inj he (by omega)
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨w1, w2, rfl, h1, h2⟩

theorem mt_replicate {w : List Ltr} {n : ℕ} {S : List ℕ} :
    Mt w (List.replicate n S) ↔ w.length = n ∧ ∀ a ∈ w, a.val ∈ S := by
  induction n generalizing w with
  | zero =>
    rw [List.replicate_zero, mt_nil]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.length_eq_zero_iff.1 h
  | succ n ih =>
    rw [List.replicate_succ, mt_cons]
    constructor
    · rintro ⟨a, w', rfl, ha, hw'⟩
      obtain ⟨h1, h2⟩ := ih.1 hw'
      refine ⟨by simp [h1], ?_⟩
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ha
      · exact h2 b hb
    · rintro ⟨h1, h2⟩
      rcases w with _ | ⟨a, w'⟩
      · simp at h1
      · exact ⟨a, w', rfl, h2 a (by simp), ih.2 ⟨by simpa using h1, fun b hb => h2 b (by simp [hb])⟩⟩

/-- The pattern of a fixed word. -/
def wpat (w : List Ltr) : List (List ℕ) := w.map fun a => [a.val]

theorem mt_wpat {v w : List Ltr} : Mt v (wpat w) ↔ v = w := by
  induction w generalizing v with
  | nil => simp [wpat, mt_nil]
  | cons a w ih =>
    simp only [wpat, List.map_cons] at ih ⊢
    rw [mt_cons]
    constructor
    · rintro ⟨b, v', rfl, hb, hv'⟩
      simp only [List.mem_singleton] at hb
      rw [ih.1 hv', Fin.ext hb]
    · rintro rfl
      exact ⟨a, w, rfl, by simp, ih.2 rfl⟩

theorem length_wpat (w : List Ltr) : (wpat w).length = w.length := by simp [wpat]

/-- Letter sets. -/
def bitS : List ℕ := [0, 1]
def contS : List ℕ := [2, 3]
def noDlS : List ℕ := [0, 1, 2, 3, 4, 6, 7]

theorem mem_bitS {a : Ltr} : a.val ∈ bitS ↔ a = b0 ∨ a = b1 := by
  simp only [bitS, List.mem_cons, List.not_mem_nil, or_false, b0, b1]
  constructor
  · rintro (h | h)
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  · rintro (rfl | rfl) <;> simp

theorem mem_noDlS {a : Ltr} : a.val ∈ noDlS ↔ a ≠ dl := by
  have := a.isLt
  simp only [noDlS, List.mem_cons, List.not_mem_nil, or_false, dl, ne_eq]
  constructor
  · intro h h'; subst h'; simp at h
  · intro h
    have : a.val ≠ 5 := fun h' => h (Fin.ext h')
    omega

theorem bitL_mem_bitS (b : Bool) : (bitL b).val ∈ bitS := by
  cases b <;> simp [bitL, bitS, b0, b1]

theorem mt_ctr (N c : ℕ) : Mt (ctr N c) (List.replicate N bitS) := by
  rw [mt_replicate]
  refine ⟨length_ctr N c, ?_⟩
  intro a ha
  simp only [ctr, List.mem_map] at ha
  obtain ⟨i, -, rfl⟩ := ha
  exact bitL_mem_bitS _

end Red
