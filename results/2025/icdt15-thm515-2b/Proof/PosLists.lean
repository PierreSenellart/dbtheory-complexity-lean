import Proof.Positions

/-!
# Lists of numbers following a token, compared position by position
-/

namespace Spec

open Problem

variable (w : List Sym)

/-- The number of number tokens in the run of number tokens just before `u`. -/
def ixRun (u : ℕ) : ℕ :=
  ((tokPos w).filter fun r => decide (r < u ∧
    ∀ r' ∈ tokPos w, r ≤ r' → r' < u → w[r']? = some .endNum)).length

/-- The token at `p` is a list head: a relation symbol or a marker. -/
def IsHead (p : ℕ) : Prop := w[p]? = some .endRel ∨ IsMarkL w p

theorem tokAtP_of_isHead {p : ℕ} (h : IsHead w p) : tokAtP w p = true := by
  rcases h with h | h | h | h <;> exact tokAtP_of_letter w h rfl

theorem not_num_of_isHead {p : ℕ} (h : IsHead w p) : w[p]? ≠ some .endNum := by
  rcases h with h | h | h | h <;> rw [h] <;> simp

theorem ixAfter_eq_ixRun {p u : ℕ} (hp : IsHead w p) (hu : NumAfter w p u) :
    ixAfter w p u = ixRun w u := by
  unfold ixAfter ixRun sfx
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro r hr
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [mem_tokPos] at hr
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun r' hr' hrr hr'u => hu.2.2 r' (by omega) hr'u ((mem_tokPos w r').mp hr')⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_contra hpr
    exact not_num_of_isHead w hp (h2 p ((mem_tokPos w p).mpr (tokAtP_of_isHead w hp))
      (not_lt.mp hpr) hu.1)

theorem numAfter_tok {p u : ℕ} (hu : NumAfter w p u) : tokAtP w u = true :=
  tokAtP_of_letter w hu.2.1 rfl

theorem filter_length_lt {l : List ℕ} {P Q : ℕ → Bool} (hPQ : ∀ x ∈ l, P x = true → Q x = true)
    {x : ℕ} (hx : x ∈ l) (hQ : Q x = true) (hP : P x = false) :
    (l.filter P).length < (l.filter Q).length := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    have hPQ' : ∀ y ∈ l, P y = true → Q y = true := fun y hy => hPQ y (List.mem_cons_of_mem _ hy)
    have hmono := List.countP_mono_left hPQ'
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at hmono
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [hQ, hP, ite_true, Bool.false_eq_true, ite_false, List.length_cons]
      omega
    · have := ih hPQ' hx
      have ha := hPQ a List.mem_cons_self
      cases hPa : P a <;> cases hQa : Q a <;> simp_all

theorem ixAfter_lt {p u u' : ℕ} (hu : NumAfter w p u) (huu : u < u') :
    ixAfter w p u < ixAfter w p u' := by
  unfold ixAfter
  refine filter_length_lt (fun r _ h => ?_) ((mem_sfx w p u).mpr ⟨hu.1, numAfter_tok w hu⟩)
    (by simpa using huu) (by simp)
  simp only [decide_eq_true_eq] at h ⊢
  omega

theorem numAfter_inj {p u u' : ℕ} (hu : NumAfter w p u) (hu' : NumAfter w p u')
    (h : ixAfter w p u = ixAfter w p u') : u = u' := by
  rcases lt_trichotomy u u' with huu | rfl | huu
  · exact absurd h (ixAfter_lt w hu huu).ne
  · rfl
  · exact absurd h (ixAfter_lt w hu' huu).ne'

theorem lt_length_numsAfter (p j : ℕ) :
    j < (numsAfter w p).length ↔ ∃ u, NumAfter w p u ∧ ixAfter w p u = j := by
  constructor
  · intro hj
    obtain ⟨u, h1, h2, _⟩ := (numsAfter_getElem? w p j _).mp (List.getElem?_eq_getElem hj)
    exact ⟨u, h1, h2⟩
  · rintro ⟨u, h1, h2⟩
    have := (numsAfter_getElem? w p j (runVal w u)).mpr ⟨u, h1, h2, rfl⟩
    exact (List.getElem?_eq_some_iff.mp this).1

theorem numsAfter_getElem?_of {p u : ℕ} (hu : NumAfter w p u) :
    (numsAfter w p)[ixAfter w p u]? = some (runVal w u) :=
  (numsAfter_getElem? w p _ _).mpr ⟨u, hu, rfl, rfl⟩

/-- The lists following `p` and `p'` have the same length. -/
def LenEq (p p' : ℕ) : Prop :=
  (∀ u, NumAfter w p u → ∃ u', NumAfter w p' u' ∧ ixAfter w p' u' = ixAfter w p u) ∧
  (∀ u', NumAfter w p' u' → ∃ u, NumAfter w p u ∧ ixAfter w p u = ixAfter w p' u')

/-- The lists following `p` and `p'` are equal. -/
def ListEq (p p' : ℕ) : Prop :=
  (∀ u, NumAfter w p u → ∃ u', NumAfter w p' u' ∧ ixAfter w p' u' = ixAfter w p u ∧
    runVal w u' = runVal w u) ∧
  (∀ u', NumAfter w p' u' → ∃ u, NumAfter w p u ∧ ixAfter w p u = ixAfter w p' u')

theorem length_eq_iff (p p' : ℕ) :
    (numsAfter w p).length = (numsAfter w p').length ↔ LenEq w p p' := by
  constructor
  · intro h
    constructor
    · intro u hu
      have := (lt_length_numsAfter w p _).mpr ⟨u, hu, rfl⟩
      rw [h] at this
      exact (lt_length_numsAfter w p' _).mp this
    · intro u' hu'
      have := (lt_length_numsAfter w p' _).mpr ⟨u', hu', rfl⟩
      rw [← h] at this
      exact (lt_length_numsAfter w p _).mp this
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      obtain ⟨u, hu, hj⟩ := (lt_length_numsAfter w p _).mp hlt
      obtain ⟨u', hu', hj'⟩ := h1 u hu
      have := (lt_length_numsAfter w p' _).mpr ⟨u', hu', hj'.trans hj⟩
      omega
    · by_contra hlt
      push Not at hlt
      obtain ⟨u', hu', hj⟩ := (lt_length_numsAfter w p' _).mp hlt
      obtain ⟨u, hu, hj'⟩ := h2 u' hu'
      have := (lt_length_numsAfter w p _).mpr ⟨u, hu, hj'.trans hj⟩
      omega

theorem numsAfter_eq_iff (p p' : ℕ) : numsAfter w p = numsAfter w p' ↔ ListEq w p p' := by
  constructor
  · intro h
    constructor
    · intro u hu
      have := numsAfter_getElem?_of w hu
      rw [h, numsAfter_getElem?] at this
      obtain ⟨u', h1, h2, h3⟩ := this
      exact ⟨u', h1, h2, h3⟩
    · intro u' hu'
      have := numsAfter_getElem?_of w hu'
      rw [← h, numsAfter_getElem?] at this
      obtain ⟨u, h1, h2, _⟩ := this
      exact ⟨u, h1, h2⟩
  · rintro ⟨h1, h2⟩
    apply List.ext_getElem?
    intro j
    cases hj : (numsAfter w p)[j]? with
    | some v =>
      obtain ⟨u, hu, rfl, rfl⟩ := (numsAfter_getElem? w p j v).mp hj
      obtain ⟨u', hu', hix, hv⟩ := h1 u hu
      rw [← hix, ← hv, numsAfter_getElem?_of w hu']
    | none =>
      cases hj' : (numsAfter w p')[j]? with
      | none => rfl
      | some v' =>
        obtain ⟨u', hu', rfl, _⟩ := (numsAfter_getElem? w p' j v').mp hj'
        obtain ⟨u, hu, hix⟩ := h2 u' hu'
        rw [← hix, numsAfter_getElem?_of w hu] at hj
        exact absurd hj (by simp)

theorem mem_numsAfter (p v : ℕ) : v ∈ numsAfter w p ↔ ∃ u, NumAfter w p u ∧ runVal w u = v := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨u, h1, _, h3⟩ := (numsAfter_getElem? w p j v).mp hj
    exact ⟨u, h1, h3⟩
  · rintro ⟨u, h1, h3⟩
    exact ⟨_, (numsAfter_getElem? w p _ v).mpr ⟨u, h1, rfl, h3⟩⟩

theorem nodup_numsAfter_iff (p : ℕ) : (numsAfter w p).Nodup ↔
    ∀ u u', NumAfter w p u → NumAfter w p u' → runVal w u = runVal w u' → u = u' := by
  rw [List.nodup_iff_getElem?_ne_getElem?]
  constructor
  · intro h u u' hu hu' hv
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hix := ixAfter_lt w hu hlt
      have hlen := (lt_length_numsAfter w p _).mpr ⟨u', hu', rfl⟩
      apply h _ _ hix hlen
      rw [numsAfter_getElem?_of w hu, numsAfter_getElem?_of w hu', hv]
    · have hix := ixAfter_lt w hu' hlt
      have hlen := (lt_length_numsAfter w p _).mpr ⟨u, hu, rfl⟩
      apply h _ _ hix hlen
      rw [numsAfter_getElem?_of w hu, numsAfter_getElem?_of w hu', hv]
  · intro h i j hij hj heq
    obtain ⟨u', hu', rfl⟩ := (lt_length_numsAfter w p j).mp hj
    obtain ⟨u, hu, hix⟩ := (lt_length_numsAfter w p i).mp (hij.trans hj)
    rw [← hix, numsAfter_getElem?_of w hu, numsAfter_getElem?_of w hu'] at heq
    have := h u u' hu hu' (Option.some.inj heq)
    subst this
    omega

theorem getD_numsAfter {p u : ℕ} (hu : NumAfter w p u) :
    (numsAfter w p).getD (ixAfter w p u) 0 = runVal w u := by
  rw [List.getD_eq_getElem?_getD, numsAfter_getElem?_of w hu, Option.getD_some]

end Spec
