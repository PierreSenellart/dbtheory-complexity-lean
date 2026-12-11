import Proof.Words

/-!
# The clause automata

For a clause `C` of the matrix, the automaton checks that every block satisfies `C`, the value of
a variable being the bit at the position of its last quantification (or `false` when it is not
quantified).
-/

namespace Proof

open CDFA Cslib.Logic.PL

/-- The automaton checking the clause `C` in every block: `0` (not yet satisfied in the current
block), `1` (satisfied), `2` (sink). -/
def clauseDFA (n : ℕ) (vs : List ℕ) (C : Clause ℕ) : CDFA where
  size := 3
  init := if sat0 vs C then 1 else 0
  next m a :=
    if 2 ≤ m then 2
    else if a < 4 * n then
      (if m = 1 ∨ litAt vs C (a / 2) (decide (a % 2 = 1)) = true then 1 else 0)
    else (if m = 1 then (if sat0 vs C then 1 else 0) else 2)
  acc m := decide (m < 2)

theorem clauseDFA_valid (n : ℕ) (vs : List ℕ) (C : Clause ℕ) :
    (clauseDFA n vs C).Valid (4 * n + 1) := by
  refine ⟨by simp only [clauseDFA]; split_ifs <;> omega, fun m hm a ha => ?_⟩
  simp only [clauseDFA] at hm ⊢
  split_ifs <;> omega

theorem clause_letters (n : ℕ) (vs : List ℕ) (C : Clause ℕ) : ∀ (r : List Bool) (j m : ℕ),
    m ≤ 1 → j + r.length ≤ 2 * n →
    (clauseDFA n vs C).runFrom m (lettersFrom j r) =
      if (m = 1 ∨ ∃ t < r.length, litAt vs C (j + t) (r.getD t false) = true) then 1 else 0 := by
  intro r
  induction r with
  | nil =>
    intro j m hm _
    simp only [lettersFrom, runFrom_nil, List.length_nil, Nat.not_lt_zero, false_and,
      exists_const, or_false]
    split_ifs <;> omega
  | cons c r ih =>
    intro j m hm hj
    simp only [List.length_cons] at hj
    simp only [lettersFrom, runFrom_cons]
    have hlt : 2 * j + c.toNat < 4 * n := by cases c <;> simp <;> omega
    have hnext : (clauseDFA n vs C).next m (2 * j + c.toNat) =
        if m = 1 ∨ litAt vs C j c = true then 1 else 0 := by
      simp only [clauseDFA, letter_div, letter_decide]
      rw [if_neg (by omega), if_pos hlt]
    rw [hnext, ih (j + 1) _ (by split_ifs <;> omega) (by omega)]
    have hiff : ((if m = 1 ∨ litAt vs C j c = true then 1 else 0) = 1 ∨
        ∃ t < r.length, litAt vs C (j + 1 + t) (r.getD t false) = true) ↔
        (m = 1 ∨ ∃ t < (c :: r).length, litAt vs C (j + t) ((c :: r).getD t false) = true) := by
      constructor
      · rintro (h | ⟨t, ht, h⟩)
        · by_cases h' : m = 1 ∨ litAt vs C j c = true
          · rcases h' with h' | h'
            · exact Or.inl h'
            · exact Or.inr ⟨0, by simp, by simpa using h'⟩
          · rw [if_neg h'] at h; omega
        · exact Or.inr ⟨t + 1, by simp; omega, by
            simpa [show j + (t + 1) = j + 1 + t by ring] using h⟩
      · rintro (h | ⟨t, ht, h⟩)
        · exact Or.inl (by simp [h])
        · cases t with
          | zero => exact Or.inl (by simp at h; simp [h])
          | succ t =>
            exact Or.inr ⟨t, by simp at ht; omega, by
              simpa [show j + (t + 1) = j + 1 + t by ring] using h⟩
    simp only [hiff]

theorem clause_block (n : ℕ) (vs : List ℕ) (C : Clause ℕ) (b : List Bool) (hb : b.length = 2 * n) :
    (clauseDFA n vs C).runFrom (clauseDFA n vs C).init (blockWord n b) =
      if (sat0 vs C = true ∨ ∃ t < 2 * n, litAt vs C t (b.getD t false) = true)
      then (clauseDFA n vs C).init else 2 := by
  have hinit : (clauseDFA n vs C).init ≤ 1 := by simp only [clauseDFA]; split_ifs <;> omega
  have hinit1 : (clauseDFA n vs C).init = 1 ↔ sat0 vs C = true := by
    simp only [clauseDFA]; split_ifs with h <;> simp [h]
  rw [blockWord, runFrom_append, clause_letters n vs C b 0 _ hinit (by omega)]
  simp only [zero_add, hb, runFrom_cons, runFrom_nil, hinit1]
  split_ifs with h1 <;> simp only [clauseDFA] <;> split_ifs <;> simp_all

theorem clause_word (n : ℕ) (vs : List ℕ) (C : Clause ℕ) : ∀ L : List (List Bool),
    (∀ b ∈ L, b.length = 2 * n) →
    ((clauseDFA n vs C).acc ((clauseDFA n vs C).runFrom (clauseDFA n vs C).init (word n L)) = true ↔
      ∀ b ∈ L, sat0 vs C = true ∨ ∃ t < 2 * n, litAt vs C t (b.getD t false) = true) := by
  intro L
  induction L with
  | nil =>
    intro _
    simp only [word_nil, runFrom_nil, List.not_mem_nil, false_implies, implies_true, iff_true]
    simp only [clauseDFA]; split_ifs <;> simp
  | cons b L ih =>
    intro hL
    rw [runFrom_word_cons, clause_block n vs C b (hL b (by simp))]
    split_ifs with h
    · rw [ih (fun x hx => hL x (by simp [hx]))]
      constructor
      · intro h' x hx
        rcases List.mem_cons.1 hx with rfl | hx
        exacts [h, h' x hx]
      · intro h' x hx
        exact h' x (by simp [hx])
    · rw [runFrom_absorb _ 2 (fun a => by simp [clauseDFA])]
      simp only [clauseDFA, Nat.lt_irrefl, decide_false, Bool.false_eq_true, false_iff, not_forall]
      exact ⟨b, by simp, h⟩

theorem clause_accepts_iff (n : ℕ) (vs : List ℕ) (hvs : vs.length = 2 * n) (C : Clause ℕ)
    (L : List (List Bool)) (hL : ∀ b ∈ L, b.length = 2 * n) :
    (clauseDFA n vs C).acc ((clauseDFA n vs C).run (word n L)) = true ↔
      ∀ b ∈ L, C.eval (upd (fun _ => false) vs b) = true := by
  rw [run, clause_word n vs C L hL]
  refine forall₂_congr fun b hb => ?_
  rw [clause_eval_iff vs b (by rw [hvs, hL b hb]), hvs]

end Proof
