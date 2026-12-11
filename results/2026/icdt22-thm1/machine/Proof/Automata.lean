import Problem

/-!
# Complete deterministic automata and the view automata built from them

A `CDFA` is a complete deterministic automaton over the letters `0, …, K-1`, given by its
transition function on the states `0, …, size-1`. From such an automaton `B` we build the
`Problem.Automaton` `view K B` over the alphabet `{0, …, K+1}`, where `K` plays the role of the
symbol `start` and `K+1` that of `end`; it accepts `start · (Σ* \ L(B)) · end`.
-/

namespace Proof

open Problem

/-- A complete deterministic automaton with states `0, …, size - 1`. -/
structure CDFA where
  size : ℕ
  init : ℕ
  next : ℕ → ℕ → ℕ
  acc : ℕ → Bool

namespace CDFA

/-- The state reached after reading `u` from state `m`. -/
def runFrom (B : CDFA) (m : ℕ) (u : List ℕ) : ℕ := u.foldl B.next m

/-- The state reached after reading `u`. -/
def run (B : CDFA) (u : List ℕ) : ℕ := B.runFrom B.init u

/-- The states are in range. -/
def Valid (K : ℕ) (B : CDFA) : Prop :=
  B.init < B.size ∧ ∀ m < B.size, ∀ a < K, B.next m a < B.size

/-- The transitions of the view automaton. -/
def viewTrans (K : ℕ) (B : CDFA) : List (ℕ × ℕ × ℕ) :=
  (0, K, B.init + 2) ::
    (((List.range B.size).flatMap fun m => (List.range K).map fun a => (m + 2, a, B.next m a + 2)) ++
      ((List.range B.size).filter fun m => !B.acc m).map fun m => (m + 2, K + 1, 1))

/-- The view automaton: it accepts `K · u · (K+1)` for the words `u` over `0, …, K-1` that `B`
rejects. -/
def view (K : ℕ) (B : CDFA) : Automaton :=
  ⟨B.size + 2, (viewTrans K B).toFinset, {0}, {1}⟩

/-- The partial transition function of the view automaton. -/
def vstep (K : ℕ) (B : CDFA) : ℕ → ℕ → Option ℕ
  | 0, a => if a = K then some (B.init + 2) else none
  | 1, _ => none
  | m + 2, a =>
    if m < B.size then
      (if a < K then some (B.next m a + 2)
        else if a = K + 1 ∧ B.acc m = false then some 1 else none)
    else none

theorem mem_viewTrans (K : ℕ) (B : CDFA) (q a p : ℕ) :
    (q, a, p) ∈ viewTrans K B ↔ vstep K B q a = some p := by
  simp only [viewTrans, List.mem_cons, Prod.mk.injEq, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_map, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨m, hm, a', ha', h⟩ | ⟨m, ⟨hm, hacc⟩, h⟩)
    · simp [vstep]
    · obtain ⟨rfl, rfl, rfl⟩ := h
      simp [vstep, hm, ha']
    · obtain ⟨rfl, rfl, rfl⟩ := h
      simp [vstep, hm, hacc]
  · intro h
    match q, h with
    | 0, h =>
      simp only [vstep] at h
      split_ifs at h with h1
      cases h
      exact Or.inl ⟨rfl, h1, rfl⟩
    | 1, h => simp [vstep] at h
    | m + 2, h =>
      simp only [vstep] at h
      split_ifs at h with h1 h2 h3
      · cases h
        exact Or.inr (Or.inl ⟨m, h1, a, h2, rfl, rfl, rfl⟩)
      · cases h
        exact Or.inr (Or.inr ⟨m, ⟨h1, h3.2⟩, rfl, h3.1.symm, rfl⟩)

/-! ## Deterministic automata given by a partial function -/

/-- Fold a partial transition function. -/
def pfold (d : ℕ → ℕ → Option ℕ) (o : Option ℕ) (w : List ℕ) : Option ℕ :=
  w.foldl (fun o a => o.bind fun q => d q a) o

theorem pfold_none (d : ℕ → ℕ → Option ℕ) (w : List ℕ) : pfold d none w = none := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

theorem pfold_cons (d : ℕ → ℕ → Option ℕ) (q a : ℕ) (w : List ℕ) :
    pfold d (some q) (a :: w) = pfold d (d q a) w := rfl

theorem reach_eq_of_trans (A : Automaton) (d : ℕ → ℕ → Option ℕ) (i : ℕ)
    (hi : A.initial = {i}) (hd : ∀ q a p, (q, a, p) ∈ A.trans ↔ d q a = some p) (w : List ℕ) :
    A.reach w = {p | pfold d (some i) w = some p} := by
  have key : ∀ (o : Option ℕ) (w : List ℕ),
      w.foldl A.step {p | o = some p} = {p | pfold d o w = some p} := by
    intro o w
    induction w generalizing o with
    | nil => rfl
    | cons a w ih =>
      simp only [List.foldl_cons]
      have : A.step {p | o = some p} a = {p | (o.bind fun q => d q a) = some p} := by
        ext p
        simp only [Automaton.step, Set.mem_ofPred_eq, hd]
        constructor
        · rintro ⟨q, rfl, h⟩
          simpa using h
        · intro h
          cases o with
          | none => simp at h
          | some q => exact ⟨q, rfl, by simpa using h⟩
      rw [this, ih]
      rfl
  have h0 : {q | q ∈ A.initial} = {p | some i = some p} := by
    ext p
    simp [hi, eq_comm]
  rw [Automaton.reach, h0, key]

theorem accepts_iff_of_trans (A : Automaton) (d : ℕ → ℕ → Option ℕ) (i f : ℕ)
    (hi : A.initial = {i}) (hf : A.final = {f})
    (hd : ∀ q a p, (q, a, p) ∈ A.trans ↔ d q a = some p) (w : List ℕ) :
    A.Accepts w ↔ pfold d (some i) w = some f := by
  simp [Automaton.Accepts, reach_eq_of_trans A d i hi hd, hf]

/-! ## Language of the view automaton -/

theorem view_mem_trans (K : ℕ) (B : CDFA) (q a p : ℕ) :
    (q, a, p) ∈ (view K B).trans ↔ vstep K B q a = some p := by
  simp [view, mem_viewTrans]

theorem pfold_one (K : ℕ) (B : CDFA) (w : List ℕ) :
    pfold (vstep K B) (some 1) w = some 1 ↔ w = [] := by
  cases w with
  | nil => simp [pfold]
  | cons a w =>
    simp only [pfold_cons, vstep, reduceCtorEq, iff_false]
    rw [pfold_none]
    simp

theorem pfold_mid (K : ℕ) (B : CDFA) (hB : B.Valid K) :
    ∀ (w : List ℕ) (m : ℕ), m < B.size →
      (pfold (vstep K B) (some (m + 2)) w = some 1 ↔
        ∃ u, (∀ a ∈ u, a < K) ∧ w = u ++ [K + 1] ∧ B.acc (B.runFrom m u) = false) := by
  intro w
  induction w with
  | nil =>
    intro m _
    simp [pfold]
  | cons a w ih =>
    intro m hm
    rw [pfold_cons]
    by_cases ha : a < K
    · have : vstep K B (m + 2) a = some (B.next m a + 2) := by simp [vstep, hm, ha]
      rw [this, ih _ (hB.2 m hm a ha)]
      constructor
      · rintro ⟨u, hu, rfl, hacc⟩
        refine ⟨a :: u, fun x hx => ?_, rfl, hacc⟩
        rcases List.mem_cons.1 hx with rfl | hx
        exacts [ha, hu x hx]
      · rintro ⟨u, hu, hw, hacc⟩
        cases u with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hw
          omega
        | cons b u =>
          simp only [List.cons_append, List.cons.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          exact ⟨u, fun x hx => hu x (List.mem_cons_of_mem _ hx), rfl, hacc⟩
    · by_cases hend : a = K + 1 ∧ B.acc m = false
      · have : vstep K B (m + 2) a = some 1 := by simp [vstep, hm, ha, hend]
        rw [this, pfold_one]
        constructor
        · rintro rfl
          exact ⟨[], by simp, by simp [hend.1], hend.2⟩
        · rintro ⟨u, hu, hw, -⟩
          cases u with
          | nil => exact (by simpa using hw : a = K + 1 ∧ w = []).2
          | cons b u =>
            simp only [List.cons_append, List.cons.injEq] at hw
            exact absurd (hw.1 ▸ hu b (by simp)) ha
      · have : vstep K B (m + 2) a = none := by
          simp only [vstep, hm, ha]
          simp [hend]
        rw [this, pfold_none]
        simp only [reduceCtorEq, false_iff, not_exists, not_and]
        intro u hu hw hacc
        cases u with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hw
          exact hend ⟨hw.1, by simpa [runFrom] using hacc⟩
        | cons b u =>
          simp only [List.cons_append, List.cons.injEq] at hw
          exact ha (hw.1 ▸ hu b (by simp))

theorem view_accepts_iff (K : ℕ) (B : CDFA) (hB : B.Valid K) (v : List ℕ) :
    (view K B).Accepts v ↔
      ∃ u, (∀ a ∈ u, a < K) ∧ v = K :: (u ++ [K + 1]) ∧ B.acc (B.run u) = false := by
  rw [accepts_iff_of_trans (view K B) (vstep K B) 0 1 rfl rfl (view_mem_trans K B)]
  cases v with
  | nil => simp [pfold]
  | cons a w =>
    rw [pfold_cons]
    by_cases ha : a = K
    · rw [ha]
      have : vstep K B 0 K = some (B.init + 2) := by simp [vstep]
      rw [this, pfold_mid K B hB w B.init hB.1]
      simp [run]
    · have : vstep K B 0 a = none := by simp [vstep, ha]
      rw [this, pfold_none]
      simp [ha]

theorem view_deterministic (K : ℕ) (B : CDFA) : (view K B).Deterministic := by
  refine ⟨by simp [view], fun q a p p' h h' => ?_⟩
  rw [view_mem_trans] at h h'
  rw [h] at h'
  exact Option.some_injective _ h'

theorem view_wellFormed (K : ℕ) (B : CDFA) (hB : B.Valid K) : (view K B).WellFormed (K + 2) := by
  refine ⟨fun t ht => ?_, by simp [view], by simp [view]⟩
  obtain ⟨q, a, p⟩ := t
  rw [view_mem_trans] at ht
  simp only [view]
  match q, ht with
  | 0, h =>
    simp only [vstep] at h
    split_ifs at h with h1
    cases h
    exact ⟨by omega, by omega, by have := hB.1; omega⟩
  | 1, h => simp [vstep] at h
  | m + 2, h =>
    simp only [vstep] at h
    split_ifs at h with h1 h2 h3
    · cases h
      exact ⟨by omega, by omega, by have := hB.2 m h1 a h2; omega⟩
    · cases h
      exact ⟨by omega, by omega, by omega⟩

/-- The automaton with one state that rejects everything: its view accepts `start · Σ* · end`. -/
def triv : CDFA := ⟨1, 0, fun _ _ => 0, fun _ => false⟩

theorem triv_valid (K : ℕ) : triv.Valid K := ⟨by simp [triv], fun _ _ _ _ => by simp [triv]⟩

theorem query_accepts_iff (K : ℕ) (v : List ℕ) :
    (view K triv).Accepts v ↔ ∃ u, (∀ a ∈ u, a < K) ∧ v = K :: (u ++ [K + 1]) := by
  rw [view_accepts_iff K triv (triv_valid K)]
  simp [triv]

end CDFA

end Proof
