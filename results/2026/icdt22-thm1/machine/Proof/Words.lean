import Proof.Automata
import Proof.QBF

/-!
# Words of blocks and the format automaton

A block `b = [b₀, …, b_{2n-1}]` is written as the letters `2j + bⱼ` (the bit `bⱼ` at position `j`)
followed by the separator `4n`. The alphabet of these words is `{0, …, 4n}`.
-/

namespace Proof

open CDFA

/-- The letters of the bits `r` placed from position `j` on. -/
def lettersFrom : ℕ → List Bool → List ℕ
  | _, [] => []
  | j, c :: r => (2 * j + c.toNat) :: lettersFrom (j + 1) r

/-- A block followed by the separator. -/
def blockWord (n : ℕ) (b : List Bool) : List ℕ := lettersFrom 0 b ++ [4 * n]

/-- A list of blocks. -/
def word (n : ℕ) (L : List (List Bool)) : List ℕ := L.flatMap (blockWord n)

@[simp] theorem letter_div (j : ℕ) (c : Bool) : (2 * j + c.toNat) / 2 = j := by
  cases c <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

@[simp] theorem letter_mod (j : ℕ) (c : Bool) : (2 * j + c.toNat) % 2 = c.toNat := by
  cases c <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

@[simp] theorem letter_decide (j : ℕ) (c : Bool) : decide ((2 * j + c.toNat) % 2 = 1) = c := by
  rw [letter_mod]
  cases c <;> simp

theorem lettersFrom_append : ∀ (j : ℕ) (r₁ r₂ : List Bool),
    lettersFrom j (r₁ ++ r₂) = lettersFrom j r₁ ++ lettersFrom (j + r₁.length) r₂ := by
  intro j r₁
  induction r₁ generalizing j with
  | nil => intro r₂; simp [lettersFrom]
  | cons c r ih =>
    intro r₂
    simp only [List.cons_append, lettersFrom, ih, List.length_cons]
    rw [show j + 1 + r.length = j + (r.length + 1) by omega]

theorem lt_of_mem_lettersFrom : ∀ (j : ℕ) (r : List Bool), ∀ a ∈ lettersFrom j r,
    a < 2 * (j + r.length) := by
  intro j r
  induction r generalizing j with
  | nil => intro a h; simp [lettersFrom] at h
  | cons c r ih =>
    intro a h
    simp only [lettersFrom, List.mem_cons] at h
    rcases h with rfl | h
    · cases c <;> simp <;> omega
    · have := ih (j + 1) a h
      simp only [List.length_cons]
      omega

theorem lt_of_mem_word (n : ℕ) (L : List (List Bool)) (hL : ∀ b ∈ L, b.length = 2 * n) :
    ∀ a ∈ word n L, a < 4 * n + 1 := by
  intro a ha
  simp only [word, List.mem_flatMap, blockWord, List.mem_append, List.mem_singleton] at ha
  obtain ⟨b, hb, ha | rfl⟩ := ha
  · have := lt_of_mem_lettersFrom 0 b a ha
    rw [hL b hb] at this
    omega
  · omega

theorem word_cons (n : ℕ) (b : List Bool) (L : List (List Bool)) :
    word n (b :: L) = blockWord n b ++ word n L := by
  simp [word]

theorem word_nil (n : ℕ) : word n [] = [] := rfl

/-! ## Runs -/

theorem runFrom_nil (B : CDFA) (m : ℕ) : B.runFrom m [] = m := rfl

theorem runFrom_cons (B : CDFA) (m a : ℕ) (u : List ℕ) :
    B.runFrom m (a :: u) = B.runFrom (B.next m a) u := rfl

theorem runFrom_append (B : CDFA) (m : ℕ) (u v : List ℕ) :
    B.runFrom m (u ++ v) = B.runFrom (B.runFrom m u) v := by
  simp [runFrom, List.foldl_append]

theorem runFrom_absorb (B : CDFA) (d : ℕ) (h : ∀ a, B.next d a = d) :
    ∀ u, B.runFrom d u = d := by
  intro u
  induction u with
  | nil => rfl
  | cons a u ih => rw [runFrom_cons, h, ih]

theorem runFrom_frame (B : CDFA) (m : ℕ) : ∀ (r : List Bool) (j : ℕ),
    (∀ t < r.length, ∀ c : Bool, B.next m (2 * (j + t) + c.toNat) = m) →
    B.runFrom m (lettersFrom j r) = m := by
  intro r
  induction r with
  | nil => intro j _; rfl
  | cons c r ih =>
    intro j h
    simp only [lettersFrom, runFrom_cons]
    have h0 := h 0 (by simp) c
    simp only [add_zero] at h0
    rw [h0]
    exact ih (j + 1) fun t ht c' => by
      have := h (t + 1) (by simpa using ht) c'
      rwa [show j + (t + 1) = j + 1 + t by ring] at this

theorem runFrom_word_cons (B : CDFA) (n m : ℕ) (b : List Bool) (L : List (List Bool)) :
    B.runFrom m (word n (b :: L)) = B.runFrom (B.runFrom m (blockWord n b)) (word n L) := by
  rw [word_cons, runFrom_append]

theorem split_block (b : List Bool) (p : ℕ) (hp : p < b.length) :
    b = b.take p ++ b.getD p false :: b.drop (p + 1) := by
  rw [List.getD_eq_getElem _ _ hp]
  simp

/-! ## The format automaton -/

/-- The format automaton: the word is a nonempty list of blocks of length `2n`. State `p ≤ 2n`
counts the positions read in the current block, `2n + 1` follows a separator, and `2n + 2` is
the sink. -/
def fmt (n : ℕ) : CDFA where
  size := 2 * n + 3
  init := 0
  next m a :=
    if 2 * n + 2 ≤ m then 2 * n + 2
    else if a < 4 * n then
      (if a / 2 = (if m = 2 * n + 1 then 0 else m) then (if m = 2 * n + 1 then 0 else m) + 1
        else 2 * n + 2)
    else (if (if m = 2 * n + 1 then 0 else m) = 2 * n then 2 * n + 1 else 2 * n + 2)
  acc m := decide (m = 2 * n + 1)

theorem fmt_valid (n : ℕ) : (fmt n).Valid (4 * n + 1) := by
  refine ⟨by simp [fmt], fun m hm a ha => ?_⟩
  simp only [fmt] at hm ⊢
  split_ifs <;> omega

theorem fmt_letters (n : ℕ) : ∀ (r : List Bool) (p : ℕ), p + r.length ≤ 2 * n →
    (fmt n).runFrom p (lettersFrom p r) = p + r.length := by
  intro r
  induction r with
  | nil => intro p _; rfl
  | cons c r ih =>
    intro p hp
    simp only [List.length_cons] at hp
    simp only [lettersFrom, runFrom_cons]
    have : (fmt n).next p (2 * p + c.toNat) = p + 1 := by
      have h1 : 2 * p + c.toNat < 4 * n := by cases c <;> simp <;> omega
      simp only [fmt, letter_div]
      split_ifs <;> omega
    rw [this, ih (p + 1) (by omega)]
    simp only [List.length_cons]
    omega

theorem fmt_next_sep (n a : ℕ) : (fmt n).next (2 * n + 1) a = (fmt n).next 0 a := by
  simp only [fmt]
  split_ifs <;> omega

theorem fmt_block (n : ℕ) (b : List Bool) (hb : b.length = 2 * n) (m : ℕ)
    (hm : m = 0 ∨ m = 2 * n + 1) : (fmt n).runFrom m (blockWord n b) = 2 * n + 1 := by
  have h0 : (fmt n).runFrom 0 (blockWord n b) = 2 * n + 1 := by
    rw [blockWord, runFrom_append]
    have := fmt_letters n b 0 (by omega)
    rw [this, zero_add, hb, runFrom_cons, runFrom_nil]
    simp [fmt]
  rcases hm with rfl | rfl
  · exact h0
  · cases hbw : blockWord n b with
    | nil => simp [blockWord] at hbw
    | cons a u =>
      rw [hbw] at h0
      rw [runFrom_cons, fmt_next_sep, ← runFrom_cons, h0]

theorem fmt_word (n : ℕ) : ∀ (L : List (List Bool)) (m : ℕ), (∀ b ∈ L, b.length = 2 * n) →
    (m = 0 ∨ m = 2 * n + 1) → L ≠ [] → (fmt n).runFrom m (word n L) = 2 * n + 1 := by
  intro L
  induction L with
  | nil => intro _ _ _ h; exact absurd rfl h
  | cons b L ih =>
    intro m hL hm _
    rw [runFrom_word_cons, fmt_block n b (hL b (by simp)) m hm]
    cases L with
    | nil => rfl
    | cons b' L' => exact ih _ (fun x hx => hL x (by simp [hx])) (Or.inr rfl) (by simp)

theorem fmt_dead (n : ℕ) (u : List ℕ) : (fmt n).runFrom (2 * n + 2) u = 2 * n + 2 :=
  runFrom_absorb _ _ (fun a => by simp [fmt]) u

theorem fmt_parse_aux (n : ℕ) : ∀ (u : List ℕ) (m : ℕ), (∀ a ∈ u, a < 4 * n + 1) →
    m ≤ 2 * n + 1 → (fmt n).runFrom m u = 2 * n + 1 →
    (m = 2 * n + 1 ∧ u = []) ∨
      ∃ r L, (if m = 2 * n + 1 then 0 else m) + r.length = 2 * n ∧
        (∀ b ∈ L, b.length = 2 * n) ∧
        u = lettersFrom (if m = 2 * n + 1 then 0 else m) r ++ 4 * n :: word n L := by
  intro u
  induction u with
  | nil => intro m _ _ h; exact Or.inl ⟨h, rfl⟩
  | cons a u ih =>
    intro m hu hm hrun
    right
    have hu' : ∀ x ∈ u, x < 4 * n + 1 := fun x hx => hu x (by simp [hx])
    have ha := hu a (by simp)
    set p := if m = 2 * n + 1 then 0 else m with hp
    have hp2 : p ≤ 2 * n := by rw [hp]; split_ifs <;> omega
    have hpc : (m = 2 * n + 1 ∧ p = 0) ∨ (m ≠ 2 * n + 1 ∧ p = m) := by
      rw [hp]; split_ifs with h
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr ⟨h, rfl⟩
    rw [runFrom_cons] at hrun
    by_cases hlt : a < 4 * n
    · by_cases hpos : a / 2 = p
      · have hnext : (fmt n).next m a = p + 1 := by
          simp only [fmt]
          split_ifs <;> omega
        rw [hnext] at hrun
        have hp1 : p + 1 ≤ 2 * n := by omega
        rcases ih (p + 1) hu' (by omega) hrun with ⟨h, -⟩ | ⟨r, L, hr, hL, hu⟩
        · omega
        · rw [if_neg (by omega)] at hr hu
          refine ⟨decide (a % 2 = 1) :: r, L, by simp; omega, hL, ?_⟩
          rw [hu, lettersFrom]
          congr 1
          have : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
          rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h] <;> omega
      · have hnext : (fmt n).next m a = 2 * n + 2 := by
          simp only [fmt]
          split_ifs <;> omega
        rw [hnext, fmt_dead] at hrun
        omega
    · have ha' : a = 4 * n := by omega
      subst ha'
      by_cases hpn : p = 2 * n
      · have hnext : (fmt n).next m (4 * n) = 2 * n + 1 := by
          simp only [fmt]
          split_ifs <;> omega
        rw [hnext] at hrun
        rcases ih (2 * n + 1) hu' le_rfl hrun with ⟨-, rfl⟩ | ⟨r, L, hr, hL, hu⟩
        · exact ⟨[], [], by simp [hpn], by simp, by simp [lettersFrom, word]⟩
        · rw [if_pos rfl] at hr hu
          refine ⟨[], r :: L, by simp [hpn], ?_, ?_⟩
          · intro b hb
            rcases List.mem_cons.1 hb with rfl | hb
            · omega
            · exact hL b hb
          · rw [hu, word_cons, blockWord]
            simp [lettersFrom]
      · have hnext : (fmt n).next m (4 * n) = 2 * n + 2 := by
          simp only [fmt]
          split_ifs <;> omega
        rw [hnext, fmt_dead] at hrun
        omega

theorem fmt_parse (n : ℕ) (u : List ℕ) (hu : ∀ a ∈ u, a < 4 * n + 1)
    (h : (fmt n).acc ((fmt n).run u) = true) :
    ∃ L, L ≠ [] ∧ (∀ b ∈ L, b.length = 2 * n) ∧ u = word n L := by
  have h' : (fmt n).runFrom 0 u = 2 * n + 1 := by simpa [fmt, run] using h
  rcases fmt_parse_aux n u 0 hu (by omega) h' with ⟨h, -⟩ | ⟨r, L, hr, hL, rfl⟩
  · omega
  · rw [if_neg (by omega)] at hr ⊢
    refine ⟨r :: L, by simp, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · omega
      · exact hL b hb
    · rw [word_cons, blockWord]
      simp

theorem fmt_accepts (n : ℕ) (L : List (List Bool)) (hL : ∀ b ∈ L, b.length = 2 * n)
    (hne : L ≠ []) : (fmt n).acc ((fmt n).run (word n L)) = true := by
  simp only [run]
  rw [show (fmt n).init = 0 from rfl, fmt_word n L 0 hL (Or.inl rfl) hne]
  simp [fmt]

end Proof
