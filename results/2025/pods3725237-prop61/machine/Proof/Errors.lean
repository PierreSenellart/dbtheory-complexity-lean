import Proof.Patterns
import Proof.Inc

/-! # The error automata -/

namespace Proof

open Problem

/-- Address constraints given position by position. -/
def pat (N : ℕ) (f : ℕ → Option Bool) : List (Option Bool) := (List.range N).map f

theorem matches_iff (a : List Bool) (bc : List (Option Bool)) :
    Matches a bc ↔ a.length = bc.length ∧
      ∀ (i : ℕ) (b : Bool), bc[i]? = some (some b) → a[i]? = some b := by
  induction bc generalizing a with
  | nil => cases a <;> simp [Matches]
  | cons o bc ih =>
    cases a with
    | nil => simp [Matches]
    | cons x a =>
      simp only [Matches, List.forall₂_cons, List.length_cons, add_left_inj] at ih ⊢
      rw [ih]
      constructor
      · rintro ⟨ho, hl, h⟩
        refine ⟨hl, fun i b hb => ?_⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hb ⊢
          subst hb; rcases ho with h | h <;> simp_all
        | succ i => simpa using h i b (by simpa using hb)
      · rintro ⟨hl, h⟩
        refine ⟨?_, hl, fun i b hb => by simpa using h (i + 1) b (by simpa using hb)⟩
        cases o with
        | none => exact Or.inl rfl
        | some b => right; have := h 0 b (by simp); simp at this; rw [this]

theorem matches_pat (a : List Bool) (N : ℕ) (f : ℕ → Option Bool) :
    Matches a (pat N f) ↔ a.length = N ∧ ∀ i < N, ∀ b, f i = some b → a[i]? = some b := by
  rw [matches_iff]
  simp only [pat, List.length_map, List.length_range, List.getElem?_map, List.getElem?_range]
  constructor
  · rintro ⟨hl, h⟩
    exact ⟨hl, fun i hi b hb => h i b (by simp [hi, hb])⟩
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun i b hb => ?_⟩
    by_cases hi : i < N
    · rw [List.getElem?_range hi] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      exact h i hi b hb
    · rw [List.getElem?_eq_none (by simp; omega)] at hb
      simp at hb

/-- Any address. -/
def anyA (N : ℕ) : List (Option Bool) := pat N fun _ => none

theorem matches_anyA (a : List Bool) (N : ℕ) : Matches a (anyA N) ↔ a.length = N := by
  rw [anyA, matches_pat]; simp

/-- Bit `j` is `b`. -/
def bitj (N j : ℕ) (b : Bool) : List (Option Bool) := pat N fun i => if i = j then some b else none

theorem matches_bitj (a : List Bool) (N j : ℕ) (b : Bool) (hj : j < N) :
    Matches a (bitj N j b) ↔ a.length = N ∧ a[j]? = some b := by
  rw [bitj, matches_pat]
  constructor
  · rintro ⟨hl, h⟩; exact ⟨hl, h j hj b (by simp)⟩
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun i _ b' hb' => ?_⟩
    split at hb'
    · subst i; cases hb'; exact h
    · cases hb'

/-- Bits below `i` are `1` and bit `i` is `b`. -/
def inc1 (N i : ℕ) (b : Bool) : List (Option Bool) :=
  pat N fun l => if l < i then some true else if l = i then some b else none

theorem matches_inc1 (a : List Bool) (N i : ℕ) (b : Bool) (hi : i < N) :
    Matches a (inc1 N i b) ↔ a.length = N ∧ (∀ l < i, a[l]? = some true) ∧ a[i]? = some b := by
  rw [inc1, matches_pat]
  constructor
  · rintro ⟨hl, h⟩
    exact ⟨hl, fun l hl' => h l (by omega) true (by simp [hl']), h i hi b (by simp)⟩
  · rintro ⟨hl, h1, h2⟩
    refine ⟨hl, fun l _ b' hb' => ?_⟩
    split at hb'
    · cases hb'; exact h1 l (by assumption)
    · split at hb'
      · subst l; cases hb'; exact h2
      · cases hb'

/-- Bit `l` is `0` and bit `i` is `b`. -/
def inc2 (N i l : ℕ) (b : Bool) : List (Option Bool) :=
  pat N fun m => if m = l then some false else if m = i then some b else none

theorem matches_inc2 (a : List Bool) (N i l : ℕ) (b : Bool) (hl : l < i) (hi : i < N) :
    Matches a (inc2 N i l b) ↔ a.length = N ∧ a[l]? = some false ∧ a[i]? = some b := by
  rw [inc2, matches_pat]
  constructor
  · rintro ⟨hlen, h⟩
    exact ⟨hlen, h l (by omega) false (by simp), h i hi b (by simp; omega)⟩
  · rintro ⟨hlen, h1, h2⟩
    refine ⟨hlen, fun m _ b' hb' => ?_⟩
    split at hb'
    · subst m; cases hb'; exact h1
    · split at hb'
      · subst m; cases hb'; exact h2
      · cases hb'

/-- A fixed address. -/
def fixedA (N M : ℕ) : List (Option Bool) := pat N fun i => some (M.testBit i)

theorem matches_fixedA (a : List Bool) (N M : ℕ) : Matches a (fixedA N M) ↔ a = addrBits N M := by
  rw [fixedA, matches_pat]
  constructor
  · rintro ⟨hl, h⟩
    apply List.ext_getElem?
    intro i
    by_cases hi : i < N
    · rw [h i hi _ rfl]; simp [addrBits, hi]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  · rintro rfl
    refine ⟨by simp, fun i hi b hb => ?_⟩
    cases hb; simp [addrBits, hi]

theorem addrBits_zero (N : ℕ) : addrBits N 0 = List.replicate N false := by
  apply List.ext_getElem?; intro i
  by_cases hi : i < N <;> simp [addrBits, List.getElem?_replicate, hi]

theorem addrBits_ones (N : ℕ) : addrBits N (2 ^ N - 1) = List.replicate N true := by
  have h := eq_addrBits_of_length (N := N) (l := List.replicate N true) (by simp)
  rw [bval_replicate_true] at h
  exact h.symm

namespace Sys

variable (S : Sys)

/-- All tiles. -/
noncomputable def allT : List S.T := (Finset.univ : Finset S.T).toList

theorem mem_allT (t : S.T) : t ∈ S.allT := by simp [allT]

/-- The codes of a list of tiles. -/
def codes (ts : List S.T) : List (List Bool) := ts.map S.code

theorem mem_cellNFA_codes (ts : List S.T) (bc : List (Option Bool)) (w : List (Fin 5)) :
    w ∈ (cellNFA (S.codes ts) bc).lang 5 ↔ ∃ t ∈ ts, ∃ a, Matches a bc ∧ w = S.cellW t a :=
  S.mem_cellNFA_tiles ts bc w

/-! ## Increment errors -/

/-- The automaton of `F1`. -/
noncomputable def F1NFA (N : ℕ) : NFAData :=
  union ((List.range N).flatMap fun i =>
    ([false, true].map fun b =>
      concat (cellNFA (S.codes S.allT) (inc1 N i b)) (cellNFA (S.codes S.allT) (bitj N i b))) ++
    ((List.range i).flatMap fun l => [false, true].map fun b =>
      concat (cellNFA (S.codes S.allT) (inc2 N i l b)) (cellNFA (S.codes S.allT) (bitj N i (!b)))))

theorem mem_concat_cells (cs1 cs2 : List S.T) (bc1 bc2 : List (Option Bool)) (x : List (Fin 5)) :
    x ∈ (concat (cellNFA (S.codes cs1) bc1) (cellNFA (S.codes cs2) bc2)).lang 5 ↔
      ∃ t1 ∈ cs1, ∃ a1, Matches a1 bc1 ∧ ∃ t2 ∈ cs2, ∃ a2, Matches a2 bc2 ∧
        x = S.cellW t1 a1 ++ S.cellW t2 a2 := by
  rw [mem_concat_lang _ _ (nil_not_mem_cellNFA _ _)]
  simp only [mem_cellNFA_codes]
  constructor
  · rintro ⟨u, v, rfl, ⟨t1, h1, a1, ha1, rfl⟩, ⟨t2, h2, a2, ha2, rfl⟩⟩
    exact ⟨t1, h1, a1, ha1, t2, h2, a2, ha2, rfl⟩
  · rintro ⟨t1, h1, a1, ha1, t2, h2, a2, ha2, rfl⟩
    exact ⟨_, _, rfl, ⟨t1, h1, a1, ha1, rfl⟩, ⟨t2, h2, a2, ha2, rfl⟩⟩

theorem mem_F1NFA (N : ℕ) (x : List (Fin 5)) : x ∈ (S.F1NFA N).lang 5 ↔ x ∈ S.F1 N := by
  rw [F1NFA, mem_union_lang]
  simp only [List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨A, ⟨i, hi, (⟨b, hb, rfl⟩ | ⟨l, hl, b, hb, rfl⟩)⟩, hx⟩
    · obtain ⟨t1, -, a1, ha1, t2, -, a2, ha2, rfl⟩ := (S.mem_concat_cells _ _ _ _ x).1 hx
      rw [matches_inc1 _ _ _ _ hi] at ha1
      rw [matches_bitj _ _ _ _ hi] at ha2
      refine ⟨t1, a1, t2, a2, ha1.1, ha2.1, ?_, rfl⟩
      rw [inc_error_iff N a1 a2 ha1.1 ha2.1]
      exact ⟨i, hi, b, Or.inl ⟨ha1.2.1, ha1.2.2, ha2.2⟩⟩
    · obtain ⟨t1, -, a1, ha1, t2, -, a2, ha2, rfl⟩ := (S.mem_concat_cells _ _ _ _ x).1 hx
      rw [matches_inc2 _ _ _ _ _ hl hi] at ha1
      rw [matches_bitj _ _ _ _ hi] at ha2
      refine ⟨t1, a1, t2, a2, ha1.1, ha2.1, ?_, rfl⟩
      rw [inc_error_iff N a1 a2 ha1.1 ha2.1]
      exact ⟨i, hi, b, Or.inr ⟨l, hl, ha1.2.1, ha1.2.2, ha2.2⟩⟩
  · rintro ⟨t1, a1, t2, a2, h1, h2, hne, rfl⟩
    obtain ⟨i, hi, b, hc⟩ := (inc_error_iff N a1 a2 h1 h2).1 hne
    rcases hc with ⟨hall, ha1, ha2⟩ | ⟨l, hl, hl', ha1, ha2⟩
    · refine ⟨_, ⟨i, hi, Or.inl ⟨b, by cases b <;> simp, rfl⟩⟩, ?_⟩
      refine (S.mem_concat_cells _ _ _ _ _).2 ⟨t1, S.mem_allT t1, a1, ?_, t2, S.mem_allT t2, a2, ?_, rfl⟩
      · exact (matches_inc1 _ _ _ _ hi).2 ⟨h1, hall, ha1⟩
      · exact (matches_bitj _ _ _ _ hi).2 ⟨h2, ha2⟩
    · refine ⟨_, ⟨i, hi, Or.inr ⟨l, hl, b, by cases b <;> simp, rfl⟩⟩, ?_⟩
      refine (S.mem_concat_cells _ _ _ _ _).2 ⟨t1, S.mem_allT t1, a1, ?_, t2, S.mem_allT t2, a2, ?_, rfl⟩
      · exact (matches_inc2 _ _ _ _ _ hl hi).2 ⟨h1, hl', ha1⟩
      · exact (matches_bitj _ _ _ _ hi).2 ⟨h2, ha2⟩

/-! ## The other local errors -/

/-- The tiles other than the wall. -/
noncomputable def nonwallT : List S.T := S.allT.filter (· ≠ S.wall)

/-- The automaton of `F2`. -/
noncomputable def F2NFA (N : ℕ) : NFAData :=
  cellNFA (S.codes S.nonwallT) (pat N fun _ => some true)

theorem mem_F2NFA (N : ℕ) (x : List (Fin 5)) : x ∈ (S.F2NFA N).lang 5 ↔ x ∈ S.F2 N := by
  rw [F2NFA, mem_cellNFA_codes]
  have hm : ∀ a, Matches a (pat N fun _ => some true) ↔ a = List.replicate N true := by
    intro a
    rw [matches_pat]
    constructor
    · rintro ⟨hl, h⟩
      apply List.ext_getElem?; intro i
      by_cases hi : i < N
      · rw [h i hi true rfl]; simp [hi]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    · rintro rfl; refine ⟨by simp, fun i hi b hb => ?_⟩; cases hb; simp [hi]
  simp only [hm, nonwallT, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ⟨-, ht⟩, a, rfl, rfl⟩; exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ⟨S.mem_allT t, ht⟩, _, rfl, rfl⟩

/-- Pairs of tiles that cannot be neighbours. -/
noncomputable def badPairs : List (S.T × S.T) :=
  (S.allT.flatMap fun t1 => S.allT.map fun t2 => (t1, t2)).filter fun p => S.okPair p.1 p.2 = false

/-- The automaton of `F3`. -/
noncomputable def F3NFA (N : ℕ) : NFAData :=
  union ((S.badPairs.map fun p => (S.code p.1, S.code p.2)).map fun p =>
    concat (cellNFA [p.1] (anyA N)) (cellNFA [p.2] (anyA N)))

theorem mem_F3NFA (N : ℕ) (x : List (Fin 5)) : x ∈ (S.F3NFA N).lang 5 ↔ x ∈ S.F3 N := by
  rw [F3NFA, mem_union_lang]
  simp only [List.map_map, List.mem_map, Function.comp]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hx⟩
    have := (S.mem_concat_cells [p.1] [p.2] (anyA N) (anyA N) x).1 (by simpa [codes] using hx)
    obtain ⟨t1, h1, a1, ha1, t2, h2, a2, ha2, rfl⟩ := this
    simp only [List.mem_singleton] at h1 h2
    subst h1 h2
    simp only [badPairs, List.mem_filter] at hp
    exact ⟨_, a1, _, a2, (matches_anyA _ _).1 ha1, (matches_anyA _ _).1 ha2, by simpa using hp.2,
      rfl⟩
  · rintro ⟨t1, a1, t2, a2, h1, h2, hne, rfl⟩
    refine ⟨_, ⟨(t1, t2), ?_, rfl⟩, ?_⟩
    · simp only [badPairs, List.mem_filter, List.mem_flatMap, List.mem_map]
      exact ⟨⟨t1, S.mem_allT t1, t2, S.mem_allT t2, rfl⟩, by simpa using hne⟩
    · have := (S.mem_concat_cells [t1] [t2] (anyA N) (anyA N) _).2
        ⟨t1, by simp, a1, (matches_anyA _ _).2 h1, t2, by simp, a2, (matches_anyA _ _).2 h2, rfl⟩
      simpa [codes] using this

/-- Tiles that are wrong in themselves. -/
noncomputable def badCells : List S.T := S.allT.filter fun t => S.okCell t = false

/-- The automaton of `F4`. -/
noncomputable def F4NFA (N : ℕ) : NFAData := cellNFA (S.codes S.badCells) (anyA N)

theorem mem_F4NFA (N : ℕ) (x : List (Fin 5)) : x ∈ (S.F4NFA N).lang 5 ↔ x ∈ S.F4 N := by
  rw [F4NFA, mem_cellNFA_codes]
  simp only [badCells, List.mem_filter, matches_anyA]
  constructor
  · rintro ⟨t, ⟨-, ht⟩, a, ha, rfl⟩; exact ⟨t, a, ha, by simpa using ht, rfl⟩
  · rintro ⟨t, a, ha, ht, rfl⟩; exact ⟨t, ⟨S.mem_allT t, by simpa using ht⟩, a, ha, rfl⟩

/-- The automaton of all local errors. -/
noncomputable def FNFA (N : ℕ) : NFAData :=
  union [S.F1NFA N, S.F2NFA N, S.F3NFA N, S.F4NFA N]

theorem mem_FNFA (N : ℕ) (x : List (Fin 5)) :
    x ∈ (S.FNFA N).lang 5 ↔ x ∈ S.F1 N ∨ x ∈ S.F2 N ∨ x ∈ S.F3 N ∨ x ∈ S.F4 N := by
  rw [FNFA, mem_union_lang]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rw [← S.mem_F1NFA, ← S.mem_F2NFA, ← S.mem_F3NFA, ← S.mem_F4NFA]
  constructor
  · rintro ⟨A, (rfl | rfl | rfl | rfl), h⟩ <;> simp [h]
  · rintro (h | h | h | h) <;> exact ⟨_, by simp, h⟩

end Sys

end Proof
