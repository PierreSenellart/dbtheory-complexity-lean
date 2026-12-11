import Proof.Words

/-!
# Words avoiding the error patterns are good sequences of plays
-/

namespace CRPQMin

open Cslib.Logic.PL Cslib.Complexity GeneralizedGeography

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

attribute [-simp] List.getD_eq_getElem?_getD

variable {n m : ℕ}

/-- The plays of a block. -/
def dec (n : ℕ) (u : List ℕ) : List Bool := (List.range (2 * n)).map fun p => decide (u.getD p 0 = 1)

/-- The block of a play `z` with marker `j`. -/
def enc (z : List Bool) (j : ℕ) : List ℕ := z.map Bool.toNat ++ [j + 2]

theorem length_dec (u : List ℕ) : (dec n u).length = 2 * n := by simp [dec]

theorem getD_dec {u : List ℕ} {p : ℕ} (hp : p < 2 * n) :
    (dec n u).getD p false = decide (u.getD p 0 = 1) := by
  simp [dec, List.getD_eq_getElem?_getD, hp]

theorem xbit_dec {u : List ℕ} {i : ℕ} (hi : i < n) : xbit (dec n u) i = decide (u.getD (2 * i) 0 = 1) :=
  getD_dec (by omega)

theorem ybit_dec {u : List ℕ} {i : ℕ} (hi : i < n) :
    ybit (dec n u) i = decide (u.getD (2 * i + 1) 0 = 1) :=
  getD_dec (by omega)

theorem Valid.bit {u : List ℕ} (hu : Valid n m u) {p : ℕ} (hp : p < 2 * n) :
    u.getD p 0 = 0 ∨ u.getD p 0 = 1 := by
  have := hu.2 p (by omega)
  simp only [anySp, if_pos hp, bitsL, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at this
  exact this

theorem Valid.mark {u : List ℕ} (hu : Valid n m u) : ∃ j < m, u.getD (2 * n) 0 = j + 2 := by
  have := hu.2 (2 * n) (by omega)
  simp only [anySp, if_neg (lt_irrefl _), marksL, List.mem_map, List.mem_range] at this
  obtain ⟨j, hj, h⟩ := this
  exact ⟨j, hj, h.symm⟩

theorem Valid.any {u : List ℕ} (hu : Valid n m u) {p : ℕ} (hp : p < 2 * n + 1) :
    u.getD p 0 ∈ anySp n m p := hu.2 p hp

theorem bit_eq_one_iff {u : List ℕ} (hu : Valid n m u) {p : ℕ} (hp : p < 2 * n) (b : ℕ)
    (hb : b ∈ bitsL) : u.getD p 0 = b ↔ (decide (u.getD p 0 = 1) = decide (b = 1)) := by
  simp only [bitsL, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb
  rcases hu.bit hp with h | h <;> rcases hb with rfl | rfl <;> simp [h]

/-! ### The patterns on blocks -/

section Patterns

variable {u u' : List ℕ}

theorem pm_e0 (hu : Valid n m u) {i : ℕ} (hi : i < n) :
    PMatch (2 * n + 1) (e0Sp n m i) u ↔ u.getD (2 * i) 0 = 1 := by
  constructor
  · intro h
    have := h.2 (2 * i) (by omega)
    simpa [e0Sp] using this
  · intro h
    refine ⟨hu.1, fun p hp => ?_⟩
    unfold e0Sp
    split_ifs with hp'
    · subst hp'; simp [h]
    · exact hu.any hp

theorem pm_e1 (hu : Valid n m u) (hu' : Valid n m u') {i j b : ℕ} (hij : i < j) (hj : j < n) :
    (PMatch (2 * n + 1) (e1Sp1 n m i j b) u ∧ PMatch (2 * n + 1) (e1Sp2 n m i b) u') ↔
      u.getD (2 * i) 0 = b ∧ u.getD (2 * j) 0 = 0 ∧ u'.getD (2 * i) 0 = 1 - b := by
  constructor
  · rintro ⟨h1, h2⟩
    have a1 := h1.2 (2 * i) (by omega)
    have a2 := h1.2 (2 * j) (by omega)
    have a3 := h2.2 (2 * i) (by omega)
    simp only [e1Sp1, e1Sp2, if_pos rfl, if_neg (show 2 * j ≠ 2 * i by omega),
      List.mem_singleton, ↓reduceIte] at a1 a2 a3
    exact ⟨a1, a2, a3⟩
  · rintro ⟨a1, a2, a3⟩
    refine ⟨⟨hu.1, fun p hp => ?_⟩, ⟨hu'.1, fun p hp => ?_⟩⟩
    · unfold e1Sp1
      split_ifs with h1 h2
      · subst h1; simp [a1]
      · subst h2; simp [a2]
      · exact hu.any hp
    · unfold e1Sp2
      split_ifs with h1
      · subst h1; simp [a3]
      · exact hu'.any hp

theorem pm_e3 (hu : Valid n m u) (hu' : Valid n m u') {i j b : ℕ} (hij : i < j) (hj : j < n) :
    (PMatch (2 * n + 1) (e3Sp1 n m i j b) u ∧ PMatch (2 * n + 1) (e3Sp2 n m i b) u') ↔
      u.getD (2 * i + 1) 0 = b ∧ u.getD (2 * j) 0 = 0 ∧ u'.getD (2 * i + 1) 0 = 1 - b := by
  constructor
  · rintro ⟨h1, h2⟩
    have a1 := h1.2 (2 * i + 1) (by omega)
    have a2 := h1.2 (2 * j) (by omega)
    have a3 := h2.2 (2 * i + 1) (by omega)
    simp only [e3Sp1, e3Sp2, if_pos rfl, if_neg (show 2 * j ≠ 2 * i + 1 by omega),
      List.mem_singleton, ↓reduceIte] at a1 a2 a3
    exact ⟨a1, a2, a3⟩
  · rintro ⟨a1, a2, a3⟩
    refine ⟨⟨hu.1, fun p hp => ?_⟩, ⟨hu'.1, fun p hp => ?_⟩⟩
    · unfold e3Sp1
      split_ifs with h1 h2
      · subst h1; simp [a1]
      · subst h2; simp [a2]
      · exact hu.any hp
    · unfold e3Sp2
      split_ifs with h1
      · subst h1; simp [a3]
      · exact hu'.any hp

theorem pm_e2 (hu : Valid n m u) (hu' : Valid n m u') {i b : ℕ} (hi : i < n) :
    (PMatch (2 * n + 1) (e2Sp1 n m i b) u ∧ PMatch (2 * n + 1) (e2Sp2 n m i b) u') ↔
      u.getD (2 * i) 0 = b ∧ (∀ j, i < j → j < n → u.getD (2 * j) 0 = 1) ∧
        u'.getD (2 * i) 0 = b := by
  constructor
  · rintro ⟨h1, h2⟩
    have a1 := h1.2 (2 * i) (by omega)
    have a3 := h2.2 (2 * i) (by omega)
    simp only [e2Sp1, e2Sp2, if_pos rfl, List.mem_singleton, ↓reduceIte] at a1 a3
    refine ⟨a1, fun j hij hj => ?_, a3⟩
    have a2 := h1.2 (2 * j) (by omega)
    simp only [e2Sp1, if_neg (show 2 * j ≠ 2 * i by omega),
      if_pos (show 2 * j < 2 * n ∧ 2 * j % 2 = 0 ∧ 2 * i < 2 * j by omega),
      List.mem_singleton, ↓reduceIte] at a2
    exact a2
  · rintro ⟨a1, a2, a3⟩
    refine ⟨⟨hu.1, fun p hp => ?_⟩, ⟨hu'.1, fun p hp => ?_⟩⟩
    · unfold e2Sp1
      split_ifs with h1 h2
      · subst h1; simp [a1]
      · have := a2 (p / 2) (by omega) (by omega)
        rw [show 2 * (p / 2) = p by omega] at this
        simp [this]
      · exact hu.any hp
    · unfold e2Sp2
      split_ifs with h1
      · subst h1; simp [a3]
      · exact hu'.any hp

theorem pm_e4 (hu : Valid n m u) {j q s : ℕ} (hq : q < 2 * n) :
    PMatch (2 * n + 1) (e4Sp n m j q s) u ↔ u.getD (2 * n) 0 = j + 2 ∧ u.getD q 0 = s := by
  constructor
  · intro h
    have a1 := h.2 (2 * n) (by omega)
    have a2 := h.2 q (by omega)
    simp only [e4Sp, if_pos rfl, if_neg (show q ≠ 2 * n by omega), List.mem_singleton,
      ↓reduceIte] at a1 a2
    exact ⟨a1, a2⟩
  · rintro ⟨a1, a2⟩
    refine ⟨hu.1, fun p hp => ?_⟩
    unfold e4Sp
    split_ifs with h1 h2
    · subst h1; simp [a1]
    · subst h2; simp [a2]
    · exact hu.any hp

theorem pm_last (hu : Valid n m u) :
    PMatch (2 * n + 1) (lastSp n m) u ↔ ∀ i < n, u.getD (2 * i) 0 = 1 := by
  constructor
  · intro h i hi
    have := h.2 (2 * i) (by omega)
    simpa [lastSp, show 2 * i < 2 * n by omega] using this
  · intro h
    refine ⟨hu.1, fun p hp => ?_⟩
    unfold lastSp
    split_ifs with h1
    · have := h (p / 2) (by omega)
      rw [show 2 * (p / 2) = p by omega] at this
      simp [this]
    · exact hu.any hp

end Patterns

/-! ### Membership in the error language -/

theorem mem_midErrs {xs : List ℕ} {ψ : CNF ℕ} {R : RegularExpression ℕ} :
    R ∈ midErrs n m xs ψ ↔
      (∃ i j b, i < j ∧ j < n ∧ b ∈ bitsL ∧
        (R = patRE (2 * (2 * n + 1)) (twoSp n (e1Sp1 n m i j b) (e1Sp2 n m i b)) ∨
          R = patRE (2 * (2 * n + 1)) (twoSp n (e3Sp1 n m i j b) (e3Sp2 n m i b)))) ∨
      (∃ i b, i < n ∧ b ∈ bitsL ∧
        R = patRE (2 * (2 * n + 1)) (twoSp n (e2Sp1 n m i b) (e2Sp2 n m i b))) ∨
      (∃ j < m, ∃ l ∈ ψ.getD j [],
        R = patRE (2 * n + 1) (e4Sp n m j (lastIdx xs l.1) l.2.toNat)) := by
  unfold midErrs
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ((⟨i, hi, j, hj, h⟩ | ⟨i, hi, b, hb, rfl⟩) | ⟨j, hj, l, hl, rfl⟩)
    · split_ifs at h with hij
      · obtain ⟨b, hb, h⟩ := List.mem_flatMap.1 h
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
        exact Or.inl ⟨i, j, b, hij, hj, hb, h⟩
      · simp at h
    · exact Or.inr (Or.inl ⟨i, b, hi, hb, rfl⟩)
    · exact Or.inr (Or.inr ⟨j, hj, l, hl, rfl⟩)
  · rintro (⟨i, j, b, hij, hj, hb, h⟩ | ⟨i, b, hi, hb, rfl⟩ | ⟨j, hj, l, hl, rfl⟩)
    · refine Or.inl (Or.inl ⟨i, by omega, j, hj, ?_⟩)
      rw [if_pos hij]
      exact List.mem_flatMap.2 ⟨b, hb, by rcases h with rfl | rfl <;> simp⟩
    · exact Or.inl (Or.inr ⟨i, hi, b, hb, rfl⟩)
    · exact Or.inr ⟨j, hj, l, hl, rfl⟩

/-- The ways a word made of blocks can match an error pattern. -/
def Bad (n m : ℕ) (xs : List ℕ) (ψ : CNF ℕ) (bs : List (List ℕ)) : Prop :=
  (∃ i < n, PMatch (2 * n + 1) (e0Sp n m i) (bs.getD 0 [])) ∨
  (∃ k, k + 1 < bs.length ∧ ∃ i j b, i < j ∧ j < n ∧ b ∈ bitsL ∧
    ((PMatch (2 * n + 1) (e1Sp1 n m i j b) (bs.getD k []) ∧
      PMatch (2 * n + 1) (e1Sp2 n m i b) (bs.getD (k + 1) [])) ∨
     (PMatch (2 * n + 1) (e3Sp1 n m i j b) (bs.getD k []) ∧
      PMatch (2 * n + 1) (e3Sp2 n m i b) (bs.getD (k + 1) [])))) ∨
  (∃ k, k + 1 < bs.length ∧ ∃ i b, i < n ∧ b ∈ bitsL ∧
    PMatch (2 * n + 1) (e2Sp1 n m i b) (bs.getD k []) ∧
      PMatch (2 * n + 1) (e2Sp2 n m i b) (bs.getD (k + 1) [])) ∨
  (∃ k < bs.length, ∃ j < m, ∃ l ∈ ψ.getD j [],
    PMatch (2 * n + 1) (e4Sp n m j (lastIdx xs l.1) l.2.toNat) (bs.getD k []))

theorem mem_ErrRE {xs : List ℕ} {ψ : CNF ℕ} {bs : List (List ℕ)} (hbs : ∀ u ∈ bs, Valid n m u)
    (hne : bs ≠ []) : bs.flatten ∈ (ErrRE n m xs ψ).matches' ↔ Bad n m xs ψ bs := by
  unfold ErrRE Bad
  rw [mem_sumRE]
  simp only [List.mem_append, List.mem_map]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩, hw⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
      exact Or.inl ⟨i, List.mem_range.1 hi, (mem_start hbs hne _).1 hw⟩
    · rcases mem_midErrs.1 hr with ⟨i, j, b, hij, hj, hb, rfl | rfl⟩ | ⟨i, b, hi, hb, rfl⟩ |
          ⟨j, hj, l, hl, rfl⟩
      · obtain ⟨k, hk, h1, h2⟩ := (mem_mid_two hbs _ _).1 hw
        exact Or.inr (Or.inl ⟨k, hk, i, j, b, hij, hj, hb, Or.inl ⟨h1, h2⟩⟩)
      · obtain ⟨k, hk, h1, h2⟩ := (mem_mid_two hbs _ _).1 hw
        exact Or.inr (Or.inl ⟨k, hk, i, j, b, hij, hj, hb, Or.inr ⟨h1, h2⟩⟩)
      · obtain ⟨k, hk, h1, h2⟩ := (mem_mid_two hbs _ _).1 hw
        exact Or.inr (Or.inr (Or.inl ⟨k, hk, i, b, hi, hb, h1, h2⟩))
      · obtain ⟨k, hk, h⟩ := (mem_mid_one hbs _).1 hw
        exact Or.inr (Or.inr (Or.inr ⟨k, hk, j, hj, l, hl, h⟩))
  · rintro (⟨i, hi, h⟩ | ⟨k, hk, i, j, b, hij, hj, hb, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
        ⟨k, hk, i, b, hi, hb, h1, h2⟩ | ⟨k, hk, j, hj, l, hl, h⟩)
    · exact ⟨_, Or.inl ⟨_, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, rfl⟩,
        (mem_start hbs hne _).2 h⟩
    · exact ⟨_, Or.inr ⟨_, mem_midErrs.2 (Or.inl ⟨i, j, b, hij, hj, hb, Or.inl rfl⟩), rfl⟩,
        (mem_mid_two hbs _ _).2 ⟨k, hk, h1, h2⟩⟩
    · exact ⟨_, Or.inr ⟨_, mem_midErrs.2 (Or.inl ⟨i, j, b, hij, hj, hb, Or.inr rfl⟩), rfl⟩,
        (mem_mid_two hbs _ _).2 ⟨k, hk, h1, h2⟩⟩
    · exact ⟨_, Or.inr ⟨_, mem_midErrs.2 (Or.inr (Or.inl ⟨i, b, hi, hb, rfl⟩)), rfl⟩,
        (mem_mid_two hbs _ _).2 ⟨k, hk, h1, h2⟩⟩
    · exact ⟨_, Or.inr ⟨_, mem_midErrs.2 (Or.inr (Or.inr ⟨j, hj, l, hl, rfl⟩)), rfl⟩,
        (mem_mid_one hbs _).2 ⟨k, hk, h⟩⟩

/-! ### Block conditions as conditions on plays -/

section Conditions

variable {u u' : List ℕ}

theorem noE0_iff (hu : Valid n m u) :
    (∀ i < n, ¬ PMatch (2 * n + 1) (e0Sp n m i) u) ↔ ∀ i < n, xbit (dec n u) i = false := by
  refine forall₂_congr fun i hi => ?_
  rw [pm_e0 hu hi, xbit_dec hi]
  simp

theorem last_iff (hu : Valid n m u) :
    PMatch (2 * n + 1) (lastSp n m) u ↔ ∀ i < n, xbit (dec n u) i = true := by
  rw [pm_last hu]
  refine forall₂_congr fun i hi => ?_
  rw [xbit_dec hi]
  simp

theorem step_iff (hu : Valid n m u) (hu' : Valid n m u') :
    ((∀ i j b, i < j → j < n → b ∈ bitsL →
      ¬ ((PMatch (2 * n + 1) (e1Sp1 n m i j b) u ∧ PMatch (2 * n + 1) (e1Sp2 n m i b) u') ∨
        (PMatch (2 * n + 1) (e3Sp1 n m i j b) u ∧ PMatch (2 * n + 1) (e3Sp2 n m i b) u'))) ∧
     (∀ i b, i < n → b ∈ bitsL →
      ¬ (PMatch (2 * n + 1) (e2Sp1 n m i b) u ∧ PMatch (2 * n + 1) (e2Sp2 n m i b) u'))) ↔
    Step n (dec n u) (dec n u') := by
  have hb : ∀ p < 2 * n, u.getD p 0 = 0 ∨ u.getD p 0 = 1 := fun p hp => hu.bit hp
  have hb' : ∀ p < 2 * n, u'.getD p 0 = 0 ∨ u'.getD p 0 = 1 := fun p hp => hu'.bit hp
  simp only [Step, xbit_dec, ybit_dec]
  constructor
  · rintro ⟨h13, h2⟩ i hi
    constructor
    · rw [xbit_dec hi, xbit_dec hi]
      split_ifs with hc
      · -- carry: the bit flips
        have hc' : ∀ j, i < j → j < n → u.getD (2 * j) 0 = 1 := fun j hij hj => by
          have := hc j hij hj; rw [xbit_dec hj] at this; simpa using this
        rcases hb (2 * i) (by omega) with h0 | h0
        · have := fun h => h2 i 0 hi (by simp [bitsL]) ((pm_e2 hu hu' hi).2 ⟨h0, hc', h⟩)
          rcases hb' (2 * i) (by omega) with h1 | h1
          · exact absurd h1 this
          · simp [h0, h1]
        · have := fun h => h2 i 1 hi (by simp [bitsL]) ((pm_e2 hu hu' hi).2 ⟨h0, hc', h⟩)
          rcases hb' (2 * i) (by omega) with h1 | h1
          · simp [h0, h1]
          · exact absurd h1 this
      · -- no carry: the bit stays
        push_neg at hc
        obtain ⟨j, hij, hj, hjb⟩ := hc
        rw [xbit_dec hj] at hjb
        have hj0 : u.getD (2 * j) 0 = 0 := by
          rcases hb (2 * j) (by omega) with h | h
          · exact h
          · simp [h] at hjb
        rcases hb (2 * i) (by omega) with h0 | h0
        · have := fun h => h13 i j 0 hij hj (by simp [bitsL])
            (Or.inl ((pm_e1 hu hu' hij hj).2 ⟨h0, hj0, h⟩))
          rcases hb' (2 * i) (by omega) with h1 | h1
          · simp [h0, h1]
          · exact absurd h1 this
        · have := fun h => h13 i j 1 hij hj (by simp [bitsL])
            (Or.inl ((pm_e1 hu hu' hij hj).2 ⟨h0, hj0, h⟩))
          rcases hb' (2 * i) (by omega) with h1 | h1
          · exact absurd h1 this
          · simp [h0, h1]
    · rintro ⟨j, hij, hj, hjb⟩
      rw [xbit_dec hj] at hjb
      have hj0 : u.getD (2 * j) 0 = 0 := by
        rcases hb (2 * j) (by omega) with h | h
        · exact h
        · simp [h] at hjb
      rw [ybit_dec hi, ybit_dec hi]
      rcases hb (2 * i + 1) (by omega) with h0 | h0
      · have := fun h => h13 i j 0 hij hj (by simp [bitsL])
          (Or.inr ((pm_e3 hu hu' hij hj).2 ⟨h0, hj0, h⟩))
        rcases hb' (2 * i + 1) (by omega) with h1 | h1
        · simp [h0, h1]
        · exact absurd h1 this
      · have := fun h => h13 i j 1 hij hj (by simp [bitsL])
          (Or.inr ((pm_e3 hu hu' hij hj).2 ⟨h0, hj0, h⟩))
        rcases hb' (2 * i + 1) (by omega) with h1 | h1
        · exact absurd h1 this
        · simp [h0, h1]
  · intro hS
    refine ⟨fun i j b hij hj hbb h => ?_, fun i b hi hbb h => ?_⟩
    · have hjx : ∃ j', i < j' ∧ j' < n ∧ xbit (dec n u) j' = false := by
        refine ⟨j, hij, hj, ?_⟩
        rcases h with h | h
        · rw [xbit_dec hj, ((pm_e1 hu hu' hij hj).1 h).2.1]; simp
        · rw [xbit_dec hj, ((pm_e3 hu hu' hij hj).1 h).2.1]; simp
      obtain ⟨hx, hy⟩ := hS i (by omega)
      simp only [bitsL, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hbb
      rcases h with h | h
      · obtain ⟨a1, -, a3⟩ := (pm_e1 hu hu' hij hj).1 h
        have hnc : ¬ ∀ j', i < j' → j' < n → xbit (dec n u) j' = true := by
          obtain ⟨j', h1, h2, h3⟩ := hjx
          intro H; have := H j' h1 h2; rw [h3] at this; exact absurd this (by simp)
        rw [if_neg hnc, xbit_dec (by omega), xbit_dec (by omega), a1, a3] at hx
        rcases hbb with rfl | rfl <;> simp at hx
      · obtain ⟨a1, -, a3⟩ := (pm_e3 hu hu' hij hj).1 h
        have := hy hjx
        rw [ybit_dec (by omega), ybit_dec (by omega), a1, a3] at this
        rcases hbb with rfl | rfl <;> simp at this
    · obtain ⟨a1, a2, a3⟩ := (pm_e2 hu hu' hi).1 h
      obtain ⟨hx, -⟩ := hS i hi
      have hc : ∀ j', i < j' → j' < n → xbit (dec n u) j' = true := fun j' h1 h2 => by
        rw [xbit_dec h2, a2 j' h1 h2]; simp
      rw [if_pos hc, xbit_dec hi, xbit_dec hi, a1, a3] at hx
      simp at hx

/-- Clause `j` is false in the play `z`. -/
def ClauseFalse (xs : List ℕ) (ψ : CNF ℕ) (z : List Bool) (j : ℕ) : Prop :=
  ∀ l ∈ ψ.getD j [], z.getD (lastIdx xs l.1) false ≠ l.2

theorem lastIdx_lt {xs : List ℕ} {v : ℕ} (hv : v ∈ xs) : lastIdx xs v < xs.length := by
  unfold lastIdx
  have := List.idxOf_lt_length_of_mem (List.mem_reverse.2 hv)
  rw [List.length_reverse] at this
  omega

theorem noE4_iff {xs : List ℕ} {ψ : CNF ℕ} (hxs : xs.length = 2 * n)
    (hvars : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ xs) (hu : Valid n m u) {j0 : ℕ}
    (hj0 : u.getD (2 * n) 0 = j0 + 2) :
    (∀ j < m, ∀ l ∈ ψ.getD j [],
      ¬ PMatch (2 * n + 1) (e4Sp n m j (lastIdx xs l.1) l.2.toNat) u) ↔
    ClauseFalse xs ψ (dec n u) j0 := by
  have hq : ∀ j, ∀ l ∈ ψ.getD j [], lastIdx xs l.1 < 2 * n := by
    intro j l hl
    rw [← hxs]
    apply lastIdx_lt
    rcases Nat.lt_or_ge j ψ.length with hj | hj
    · rw [List.getD_eq_getElem _ _ hj] at hl
      exact hvars _ (List.getElem_mem hj) l hl
    · rw [List.getD_eq_default _ _ hj] at hl; simp at hl
  obtain ⟨j1, hj1, hj1'⟩ := hu.mark
  have hj : j1 = j0 := by omega
  subst hj
  constructor
  · intro h l hl hz
    apply h j1 hj1 l hl
    rw [pm_e4 hu (hq _ l hl), getD_dec (hq _ l hl)] at *
    refine ⟨hj0, ?_⟩
    rcases hu.bit (hq _ l hl) with h0 | h0 <;> cases hb : l.2 <;> simp_all
  · intro h j hj l hl hm
    rw [pm_e4 hu (hq _ l hl)] at hm
    obtain ⟨a1, a2⟩ := hm
    have : j = j1 := by omega
    subst this
    apply h l hl
    rw [getD_dec (hq _ l hl), a2]
    cases l.2 <;> simp

/-- The winning condition of the existential player. -/
def Pψ (xs : List ℕ) (ψ : CNF ℕ) (z : List Bool) : Prop :=
  CNF.eval (fun v => z.getD (lastIdx xs v) false) ψ = true

theorem not_P_iff {xs : List ℕ} {ψ : CNF ℕ} {z : List Bool} :
    ¬ Pψ xs ψ z ↔ ∃ j < ψ.length, ClauseFalse xs ψ z j := by
  simp only [Pψ, CNF.eval, List.all_eq_true, Clause.eval, List.any_eq_true, Literal.eval,
    beq_iff_eq, not_forall, not_exists, not_and, ClauseFalse]
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    exact ⟨j, hj, fun l hl => by rw [List.getD_eq_getElem _ _ hj] at hl; exact h l hl⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨_, List.getElem_mem hj, fun l hl => h l (by rw [List.getD_eq_getElem _ _ hj]; exact hl)⟩

theorem valid_enc {z : List Bool} (hz : z.length = 2 * n) {j : ℕ} (hj : j < m) :
    Valid n m (enc z j) := by
  refine ⟨by simp [enc, hz], fun p hp => ?_⟩
  unfold anySp enc
  split_ifs with h
  · rw [getD_append_left (by simp [hz]; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, bitsL]
    rw [List.getElem?_eq_getElem (by omega)]
    cases z[p] <;> simp
  · rw [getD_append_right (by simp [hz]; omega)]
    simp only [List.length_map, hz, show p - 2 * n = 0 by omega, List.getD_cons_zero, marksL,
      List.mem_map, List.mem_range]
    exact ⟨j, hj, rfl⟩

theorem dec_enc {z : List Bool} (hz : z.length = 2 * n) (j : ℕ) : dec n (enc z j) = z := by
  apply List.ext_getElem
  · simp [length_dec, hz]
  · intro p h1 h2
    rw [length_dec] at h1
    rw [← List.getD_eq_getElem (d := false), getD_dec h1, enc,
      getD_append_left (by simp; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_getElem h2]
    cases z[p] <;> simp

theorem mark_enc {z : List Bool} (hz : z.length = 2 * n) (j : ℕ) :
    (enc z j).getD (2 * n) 0 = j + 2 := by
  rw [enc, getD_append_right (by simp [hz])]
  simp [hz, List.getD_eq_getElem?_getD]

end Conditions

/-! ### The main correspondence -/

theorem exists_word_iff {xs : List ℕ} {ψ : CNF ℕ} (hxs : xs.length = 2 * n)
    (hvars : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ xs) :
    (∃ w, w ∈ (L1RE n ψ.length).matches' ∧ w ∉ (ErrRE n ψ.length xs ψ).matches') ↔
      ∃ zs, GoodZ n (Pψ xs ψ) zs := by
  set m := ψ.length with hm
  constructor
  · rintro ⟨w, hw1, hw2⟩
    obtain ⟨bs0, u, hbs0, hu, rfl⟩ := mem_L1RE.1 hw1
    set bs := bs0 ++ [u] with hbs_def
    have hbs : ∀ b ∈ bs, Valid n m b := by
      intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · exact hbs0 b hb
      · rw [List.mem_singleton.1 hb]; exact lastSp_valid hu
    have hne : bs ≠ [] := by simp [hbs_def]
    rw [mem_ErrRE hbs hne] at hw2
    unfold Bad at hw2
    push_neg at hw2
    obtain ⟨h0, h13, h2, h4⟩ := hw2
    have hget : ∀ k < bs.length, Valid n m (bs.getD k []) := fun k hk => by
      rw [List.getD_eq_getElem _ _ hk]; exact hbs _ (List.getElem_mem hk)
    have hmap : ∀ k < bs.length, (bs.map (dec n)).getD k [] = dec n (bs.getD k []) := by
      intro k hk
      rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ hk,
        List.getElem_map]
    have hlen0 : 0 < bs.length := List.length_pos_iff.2 hne
    refine ⟨bs.map (dec n), by simpa using hne, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
      refine ⟨length_dec b, ?_⟩
      rw [not_P_iff]
      obtain ⟨j0, hj0, hj0'⟩ := (hbs b hb).mark
      refine ⟨j0, hj0, (noE4_iff hxs hvars (hbs b hb) hj0').1 ?_⟩
      intro j hj l hl hp
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
      exact h4 k hk j hj l hl (by rw [List.getD_eq_getElem _ _ hk]; exact hp)
    · rw [hmap 0 hlen0]
      exact (noE0_iff (hget 0 hlen0)).1 h0
    · rw [List.length_map, hmap _ (by omega)]
      have : bs.getD (bs.length - 1) [] = u := by
        rw [hbs_def, List.getD_eq_getElem _ _ (by simp)]; simp
      rw [this]
      exact (last_iff (lastSp_valid hu)).1 hu
    · intro k hk
      rw [List.length_map] at hk
      rw [hmap k (by omega), hmap (k + 1) hk]
      refine (step_iff (hget k (by omega)) (hget (k + 1) hk)).1 ⟨?_, ?_⟩
      · intro i j b hij hj hb h
        rcases h with h | h
        · exact (h13 k hk i j b hij hj hb).1 h.1 h.2
        · exact (h13 k hk i j b hij hj hb).2 h.1 h.2
      · intro i b hi hb h
        exact h2 k hk i b hi hb h.1 h.2
  · rintro ⟨zs, hG⟩
    obtain ⟨hne, hzs, hfirst, hlast, hstep⟩ := hG
    have hmark : ∀ z ∈ zs, ∃ j < m, ClauseFalse xs ψ z j := fun z hz => not_P_iff.1 (hzs z hz).2
    choose! J hJ hJ' using hmark
    set bs := zs.map fun z => enc z (J z) with hbs_def
    have hbs : ∀ b ∈ bs, Valid n m b := by
      intro b hb
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hb
      exact valid_enc (hzs z hz).1 (hJ z hz)
    have hne' : bs ≠ [] := by simpa [hbs_def] using hne
    have hlen : bs.length = zs.length := by simp [hbs_def]
    have hzk : ∀ k < zs.length, (zs.getD k []).length = 2 * n := fun k hk => by
      rw [List.getD_eq_getElem _ _ hk]; exact (hzs _ (List.getElem_mem hk)).1
    have hJk : ∀ k < zs.length, J (zs.getD k []) < m := fun k hk => by
      rw [List.getD_eq_getElem _ _ hk]; exact hJ _ (List.getElem_mem hk)
    have hbk : ∀ k < zs.length, bs.getD k [] = enc (zs.getD k []) (J (zs.getD k [])) := by
      intro k hk
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hk]
      simp [hbs_def]
    have hvk : ∀ k < zs.length, Valid n m (bs.getD k []) := fun k hk => by
      rw [hbk k hk]; exact valid_enc (hzk k hk) (hJk k hk)
    have hdk : ∀ k < zs.length, dec n (bs.getD k []) = zs.getD k [] := fun k hk => by
      rw [hbk k hk, dec_enc (hzk k hk)]
    have hlen0 : 0 < zs.length := List.length_pos_iff.2 hne
    refine ⟨bs.flatten, ?_, ?_⟩
    · rw [mem_L1RE]
      refine ⟨bs.dropLast, bs.getLast hne', fun b hb => hbs b (List.mem_of_mem_dropLast hb),
        ?_, by rw [List.dropLast_append_getLast]⟩
      have hl : bs.getLast hne' = bs.getD (zs.length - 1) [] := by
        rw [List.getLast_eq_getElem, List.getD_eq_getElem _ _ (by omega)]
        simp [hlen]
      rw [hl, last_iff (hvk _ (by omega)), hdk _ (by omega)]
      exact hlast
    · rw [mem_ErrRE hbs hne']
      unfold Bad
      push_neg
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [noE0_iff (hvk 0 hlen0), hdk 0 hlen0]; exact hfirst
      · intro k hk i j b hij hj hb
        rw [hlen] at hk
        have := (step_iff (hvk k (by omega)) (hvk (k + 1) hk)).2
          (by rw [hdk k (by omega), hdk (k + 1) hk]; exact hstep k hk)
        exact ⟨fun h1 h2 => this.1 i j b hij hj hb (Or.inl ⟨h1, h2⟩),
          fun h1 h2 => this.1 i j b hij hj hb (Or.inr ⟨h1, h2⟩)⟩
      · intro k hk i b hi hb h1 h2
        rw [hlen] at hk
        have := (step_iff (hvk k (by omega)) (hvk (k + 1) hk)).2
          (by rw [hdk k (by omega), hdk (k + 1) hk]; exact hstep k hk)
        exact this.2 i b hi hb ⟨h1, h2⟩
      · intro k hk j hj l hl h
        rw [hlen] at hk
        have hm' := mark_enc (hzk k hk) (J (zs.getD k []))
        rw [← hbk k hk] at hm'
        have := (noE4_iff hxs hvars (hvk k hk) hm').2
          (by rw [hdk k hk]; exact hJ' _ (by rw [List.getD_eq_getElem _ _ hk];
                                              exact List.getElem_mem hk))
        exact this j hj l hl h

end CRPQMin
