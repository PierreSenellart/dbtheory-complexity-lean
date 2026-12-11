import Mathlib

/-!
# Order isomorphisms between initial segments, as checkable relations

For two finite strictly increasing lists `xs`, `ys`, a relation `R` satisfying first-order
conditions (`IsoOK`) relates `xs[i]` and `ys[j]` exactly when `i = j`.
-/

namespace Mem

variable {W : Type} [LinearOrder W]

/-- The conditions on `R` between the members of `X` and of `Y`. -/
def IsoOK (X Y : W → Prop) (R : W → W → Prop) : Prop :=
  (∀ x x' y y', X x → X x' → Y y → Y y' → R x y → R x' y' → (x < x' ↔ y < y')) ∧
  (∀ x y, X x → Y y → R x y → ∀ x', X x' → x' < x → ∃ y', Y y' ∧ R x' y') ∧
  (∀ x y, X x → Y y → R x y → ∀ y', Y y' → y' < y → ∃ x', X x' ∧ R x' y') ∧
  ((∀ x, X x → ∃ y, Y y ∧ R x y) ∨ (∀ y, Y y → ∃ x, X x ∧ R x y))

theorem sorted_lt_iff {xs : List W} (hs : xs.Pairwise (· < ·)) {i j : ℕ} (hi : i < xs.length)
    (hj : j < xs.length) : xs[i] < xs[j] ↔ i < j := by
  have key : ∀ i j (hi : i < xs.length) (hj : j < xs.length), i < j → xs[i] < xs[j] := by
    intro i j hi hj hij
    exact List.pairwise_iff_getElem.mp hs i j hi hj hij
  constructor
  · intro h
    rcases lt_trichotomy i j with h' | rfl | h'
    · exact h'
    · exact absurd h (lt_irrefl _)
    · exact absurd (key j i hj hi h') (not_lt.mpr h.le)
  · exact key i j hi hj

theorem sorted_eq_iff {xs : List W} (hs : xs.Pairwise (· < ·)) {i j : ℕ} (hi : i < xs.length)
    (hj : j < xs.length) : xs[i] = xs[j] ↔ i = j := by
  constructor
  · intro h
    rcases lt_trichotomy i j with h' | h' | h'
    · exact absurd h (ne_of_lt ((sorted_lt_iff hs hi hj).mpr h'))
    · exact h'
    · exact absurd h (ne_of_gt ((sorted_lt_iff hs hj hi).mpr h'))
  · rintro rfl; rfl

/-- The relation of equal indices satisfies the conditions. -/
theorem isoOK_idx {xs ys : List W} (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·)) :
    IsoOK (· ∈ xs) (· ∈ ys) (fun x y => ∃ (i : ℕ) (hi : i < xs.length) (hi' : i < ys.length),
      xs[i] = x ∧ ys[i] = y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x x' y y' - - - - ⟨i, hi, hi', rfl, rfl⟩ ⟨i', hj, hj', rfl, rfl⟩
    rw [sorted_lt_iff hx, sorted_lt_iff hy]
  · rintro x y - - ⟨i, hi, hi', rfl, rfl⟩ x' hx' hlt
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx'
    have : j < i := (sorted_lt_iff hx hj hi).mp hlt
    exact ⟨ys[j], List.getElem_mem _, j, hj, by omega, rfl, rfl⟩
  · rintro x y - - ⟨i, hi, hi', rfl, rfl⟩ y' hy' hlt
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy'
    have : j < i := (sorted_lt_iff hy hj hi').mp hlt
    exact ⟨xs[j], List.getElem_mem _, j, by omega, hj, rfl, rfl⟩
  · rcases le_total xs.length ys.length with h | h
    · left
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ⟨ys[i], List.getElem_mem _, i, hi, by omega, rfl, rfl⟩
    · right
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      exact ⟨xs[i], List.getElem_mem _, i, by omega, hi, rfl, rfl⟩

/-- **Uniqueness**: a relation satisfying the conditions relates equal indices. -/
theorem isoOK_iff {xs ys : List W} (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    {R : W → W → Prop} (hR : IsoOK (· ∈ xs) (· ∈ ys) R) (i j : ℕ) (hi : i < xs.length)
    (hj : j < ys.length) : R xs[i] ys[j] ↔ i = j := by
  obtain ⟨hord, hdx, hdy, hmax⟩ := hR
  -- every related pair has equal indices
  have heq : ∀ i j (hi : i < xs.length) (hj : j < ys.length), R xs[i] ys[j] → i = j := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro j hi hj hr
      -- the elements below are related to elements below, injectively
      have hlow : ∀ i' (hi' : i' < i), ∃ j', ∃ hj' : j' < ys.length, j' < j ∧
          R (xs[i']'(by omega)) ys[j'] := by
        intro i' hi'
        obtain ⟨y', hy', hr'⟩ := hdx _ _ (List.getElem_mem _) (List.getElem_mem _) hr xs[i']
          (List.getElem_mem _) ((sorted_lt_iff hx (by omega) hi).mpr hi')
        obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hy'
        refine ⟨j', hj', ?_, hr'⟩
        have := (hord _ _ _ _ (List.getElem_mem _) (List.getElem_mem _) (List.getElem_mem _)
          (List.getElem_mem _) hr' hr).mp ((sorted_lt_iff hx (by omega) hi).mpr hi')
        exact (sorted_lt_iff hy hj' hj).mp this
      have hlow' : ∀ j' (hj' : j' < j), ∃ i', ∃ hi' : i' < xs.length, i' < i ∧
          R xs[i'] (ys[j']'(by omega)) := by
        intro j' hj'
        obtain ⟨x', hx', hr'⟩ := hdy _ _ (List.getElem_mem _) (List.getElem_mem _) hr ys[j']
          (List.getElem_mem _) ((sorted_lt_iff hy (by omega) hj).mpr hj')
        obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hx'
        refine ⟨i', hi', ?_, hr'⟩
        have := (hord _ _ _ _ (List.getElem_mem _) (List.getElem_mem _) (List.getElem_mem _)
          (List.getElem_mem _) hr' hr).mpr ((sorted_lt_iff hy (by omega) hj).mpr hj')
        exact (sorted_lt_iff hx hi' hi).mp this
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · -- `i < j`: the element of index `i` of `ys` is related to some `x'` below `xs[i]`
        obtain ⟨i', hi', hlt, hr'⟩ := hlow' i h
        have := ih i' hlt i hi' (by omega) hr'
        omega
      · obtain ⟨j', hj', hlt, hr'⟩ := hlow j h
        have := ih j h j' (by omega) hj' hr'
        omega
  constructor
  · exact heq i j hi hj
  · rintro rfl
    -- the index `i` is related to something, which must be of index `i`
    rcases hmax with hm | hm
    · obtain ⟨y, hy', hr⟩ := hm xs[i] (List.getElem_mem _)
      obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hy'
      have := heq i j' hi hj' hr
      subst this; exact hr
    · obtain ⟨x, hx', hr⟩ := hm ys[i] (List.getElem_mem _)
      obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hx'
      have := heq i' i hi' hj hr
      subst this; exact hr

end Mem
