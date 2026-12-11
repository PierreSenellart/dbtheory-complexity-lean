import Proof.Construction

/-!
# Positional matching of chains over letters

`MatchSteps f p P₀ steps q`: the letters `f p, …, f (q - 1)` form a word of the chain over
letters with first loop `P₀` and steps `steps`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PartB

open Turing Chains Ltr

variable {k : ℕ} {Q : Type}

/-- Positional semantics of chains over letters. -/
def MatchSteps (f : ℕ → Ltr k Q) : ℕ → Pred k Q → List (Pred k Q × Pred k Q) → ℕ → Prop
  | p, P₀, [], q => p ≤ q ∧ ∀ i, p ≤ i → i < q → P₀ (f i)
  | p, P₀, (C, S) :: rest, q =>
      ∃ j, p ≤ j ∧ (∀ i, p ≤ i → i < j → P₀ (f i)) ∧ C (f j) ∧ MatchSteps f (j + 1) S rest q

/-- Fixed classes at consecutive positions. -/
def MatchF (f : ℕ → Ltr k Q) (p : ℕ) (ps : List (Pred k Q)) : Prop :=
  ∀ i (h : i < ps.length), ps[i] (f (p + i))

/-- The letter at a position, with a default. -/
def at' (w : List (Ltr k Q)) (i : ℕ) : Ltr k Q := (w[i]?).getD .start

theorem at'_eq {w : List (Ltr k Q)} {i : ℕ} (h : i < w.length) : at' w i = w[i] := by
  simp [at', List.getElem?_eq_getElem h]

theorem MatchSteps.le {f : ℕ → Ltr k Q} {p : ℕ} {P₀ : Pred k Q}
    {steps : List (Pred k Q × Pred k Q)} {q : ℕ} (h : MatchSteps f p P₀ steps q) : p ≤ q := by
  induction steps generalizing p P₀ with
  | nil => exact h.1
  | cons st rest ih =>
    obtain ⟨C, S⟩ := st
    obtain ⟨j, hj, -, -, h3⟩ := h
    have := ih h3
    omega

theorem take_drop_split (w : List (Ltr k Q)) {p j m : ℕ} (hpj : p ≤ j) (hjm : j < p + m)
    (hm : p + m ≤ w.length) :
    (w.drop p).take m = (w.drop p).take (j - p) ++ w[j]'(by omega) :: (w.drop (j + 1)).take (p + m - (j + 1)) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.length_take, List.length_drop] at h1
    simp only [List.getElem_take, List.getElem_drop]
    by_cases hi : i < j - p
    · rw [List.getElem_append_left (by simp; omega)]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_take, List.length_drop]
      rcases Nat.eq_or_lt_of_le (not_lt.mp hi) with hi' | hi'
      · have : i - min (j - p) (w.length - p) = 0 := by omega
        simp only [this, List.getElem_cons_zero]
        congr 1; omega
      · have : i - min (j - p) (w.length - p) = (i - (j - p) - 1) + 1 := by omega
        simp only [this, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
        congr 1; omega

theorem slang_factor_iff (w : List (Ltr k Q)) (P₀ : Pred k Q)
    (steps : List (Pred k Q × Pred k Q)) (p m : ℕ) (hpm : p + m ≤ w.length) :
    SLang P₀ steps ((w.drop p).take m) ↔ MatchSteps (at' w) p P₀ steps (p + m) := by
  induction steps generalizing p m P₀ with
  | nil =>
    simp only [SLang, MatchSteps]
    constructor
    · intro h
      refine ⟨by omega, fun i hi1 hi2 => ?_⟩
      have := h (((w.drop p).take m)[i - p]'(by simp; omega)) (List.getElem_mem _)
      simp only [List.getElem_take, List.getElem_drop] at this
      rw [at'_eq (by omega)]
      simp only [show p + (i - p) = i by omega] at this
      exact this
    · rintro ⟨-, h⟩ a ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      simp only [List.length_take, List.length_drop] at hi
      have := h (p + i) (by omega) (by omega)
      simp only [List.getElem_take, List.getElem_drop]
      rwa [at'_eq (by omega)] at this
  | cons st rest ih =>
    obtain ⟨C, S⟩ := st
    simp only [SLang, MatchSteps]
    constructor
    · rintro ⟨u₁, a, u₂, he, h1, h2, h3⟩
      have hlen : u₁.length + 1 + u₂.length = m := by
        have := congrArg List.length he
        simp at this; omega
      obtain ⟨j, hjdef⟩ : ∃ j, j = p + u₁.length := ⟨_, rfl⟩
      have hj : j < p + m := by omega
      have hsplit := take_drop_split w (j := j) (by omega) hj hpm
      rw [he] at hsplit
      have hlen1 : ((w.drop p).take (j - p)).length = u₁.length := by simp; omega
      obtain ⟨e1, e2⟩ := List.append_inj hsplit hlen1.symm
      simp only [List.cons.injEq] at e2
      obtain ⟨ea, eu₂⟩ := e2
      rw [e1] at h1; rw [ea] at h2; rw [eu₂] at h3
      refine ⟨j, by omega, fun i hi1 hi2 => ?_, ?_, ?_⟩
      · have := h1 (((w.drop p).take (j - p))[i - p]'(by simp; omega)) (List.getElem_mem _)
        simp only [List.getElem_take, List.getElem_drop] at this
        rw [at'_eq (by omega)]
        simp only [show p + (i - p) = i by omega] at this
        exact this
      · rwa [at'_eq (by omega)]
      · have := (ih S (j + 1) (p + m - (j + 1)) (by omega)).mp h3
        rwa [show j + 1 + (p + m - (j + 1)) = p + m by omega] at this
    · rintro ⟨j, hj, h1, h2, h3⟩
      have hjq := h3.le
      refine ⟨(w.drop p).take (j - p), w[j]'(by omega), (w.drop (j + 1)).take (p + m - (j + 1)),
        take_drop_split w hj (by omega) hpm, ?_, ?_, ?_⟩
      · intro b hb
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
        simp only [List.length_take, List.length_drop] at hi
        have := h1 (p + i) (by omega) (by omega)
        simp only [List.getElem_take, List.getElem_drop]
        rwa [at'_eq (by omega)] at this
      · rwa [at'_eq (by omega)] at h2
      · rw [ih S (j + 1) (p + m - (j + 1)) (by omega)]
        rwa [show j + 1 + (p + m - (j + 1)) = p + m by omega]

/-! ## Lemmas on `MatchSteps` -/

theorem matchSteps_fixedS_append (f : ℕ → Ltr k Q) (p : ℕ) (ps : List (Pred k Q))
    (rest : List (Pred k Q × Pred k Q)) (q : ℕ) :
    MatchSteps f p pFalse (fixedS ps ++ rest) q ↔
      MatchF f p ps ∧ MatchSteps f (p + ps.length) pFalse rest q := by
  induction ps generalizing p with
  | nil => simp [MatchF, fixedS]
  | cons P ps ih =>
    simp only [fixedS, List.map_cons, List.cons_append, MatchSteps] at ih ⊢
    constructor
    · rintro ⟨j, hj, h1, h2, h3⟩
      have hjp : j = p := by
        by_contra hc
        exact h1 p le_rfl (by omega)
      subst hjp
      rw [ih] at h3
      refine ⟨fun i hi => ?_, by simpa [Nat.add_assoc, Nat.add_comm 1] using h3.2⟩
      rcases i with _ | i
      · simpa using h2
      · have := h3.1 i (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1] using this
    · rintro ⟨h1, h2⟩
      refine ⟨p, le_rfl, fun i hi1 hi2 => by omega, ?_, ?_⟩
      · have := h1 0 (by simp)
        simpa only [List.getElem_cons_zero, Nat.add_zero] using this
      rw [ih]
      refine ⟨fun i hi => ?_, by simpa [Nat.add_assoc, Nat.add_comm 1] using h2⟩
      have := h1 (i + 1) (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm 1] using this

theorem matchSteps_fixedS (f : ℕ → Ltr k Q) (p : ℕ) (ps : List (Pred k Q)) (q : ℕ) :
    MatchSteps f p pFalse (fixedS ps) q ↔ MatchF f p ps ∧ q = p + ps.length := by
  have := matchSteps_fixedS_append f p ps [] q
  simp only [List.append_nil] at this
  rw [this]
  simp only [MatchSteps, pFalse]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    by_contra hc
    exact h3 (p + ps.length) le_rfl (by omega)
  · rintro ⟨h1, rfl⟩
    exact ⟨h1, le_rfl, fun i h1 h2 => by omega⟩

theorem matchF_append (f : ℕ → Ltr k Q) (p : ℕ) (ps₁ ps₂ : List (Pred k Q)) :
    MatchF f p (ps₁ ++ ps₂) ↔ MatchF f p ps₁ ∧ MatchF f (p + ps₁.length) ps₂ := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by simp; omega)
      rwa [List.getElem_append_left hi] at this
    · have := h (ps₁.length + i) (by simp; omega)
      have e : (ps₁ ++ ps₂)[ps₁.length + i]'(by simp; omega) = ps₂[i] := by simp
      rw [e] at this
      rwa [Nat.add_assoc]
  · rintro ⟨h1, h2⟩ i hi
    by_cases hi' : i < ps₁.length
    · rw [List.getElem_append_left hi']
      exact h1 i hi'
    · rw [List.getElem_append_right (by omega)]
      have := h2 (i - ps₁.length) (by simp at hi; omega)
      rwa [show p + ps₁.length + (i - ps₁.length) = p + i by omega] at this

theorem matchF_replicate (f : ℕ → Ltr k Q) (p n : ℕ) (P : Pred k Q) :
    MatchF f p (List.replicate n P) ↔ ∀ i < n, P (f (p + i)) := by
  constructor
  · intro h i hi
    have := h i (by simpa using hi)
    simpa using this
  · intro h i hi
    simp only [List.getElem_replicate]
    exact h i (by simpa using hi)

theorem matchF_singleton (f : ℕ → Ltr k Q) (p : ℕ) (P : Pred k Q) :
    MatchF f p [P] ↔ P (f p) := by
  constructor
  · intro h; simpa using h 0 (by simp)
  · intro h i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi
    subst hi
    simpa using h

theorem matchF_cons (f : ℕ → Ltr k Q) (p : ℕ) (P : Pred k Q) (ps : List (Pred k Q)) :
    MatchF f p (P :: ps) ↔ P (f p) ∧ MatchF f (p + 1) ps := by
  rw [show P :: ps = [P] ++ ps from rfl, matchF_append, matchF_singleton]
  simp

theorem matchSteps_cons_pFalse (f : ℕ → Ltr k Q) (p : ℕ) (C S : Pred k Q)
    (rest : List (Pred k Q × Pred k Q)) (q : ℕ) :
    MatchSteps f p pFalse ((C, S) :: rest) q ↔ C (f p) ∧ MatchSteps f (p + 1) S rest q := by
  simp only [MatchSteps, pFalse]
  constructor
  · rintro ⟨j, hj, h1, h2, h3⟩
    have : j = p := by
      by_contra hc
      exact h1 p le_rfl (by omega)
    subst this
    exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩
    exact ⟨p, le_rfl, fun i h1 h2 => by omega, h2, h3⟩

theorem matchSteps_append_pFalse_left (f : ℕ → Ltr k Q) (p : ℕ) (C : Pred k Q)
    (rest : List (Pred k Q × Pred k Q)) (q : ℕ) :
    MatchSteps f p pFalse ((C, pFalse) :: rest) q ↔ C (f p) ∧ MatchSteps f (p + 1) pFalse rest q :=
  matchSteps_cons_pFalse f p C pFalse rest q

end PartB
