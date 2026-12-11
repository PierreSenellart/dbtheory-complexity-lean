import Mathlib

/-!
# Sorted enumerations of finite chains

For an asymmetric relation `R`, a list `l` is a *chain* of the predicate `C` when it
is sorted by `R` and its members are exactly the elements satisfying `C`. Finite
strict total orders have chains, chains are unique, and along a chain `R` is the
order of the indices.
-/

namespace AMProof

variable {α : Type*} {R : α → α → Prop}

/-- `l` enumerates `C` in increasing `R`-order. -/
def IsChain (R : α → α → Prop) (C : α → Prop) (l : List α) : Prop :=
  l.Pairwise R ∧ ∀ x, x ∈ l ↔ C x

section Index

variable (hasym : ∀ a b, R a b → ¬ R b a)
include hasym

theorem chain_nodup {l : List α} (h : l.Pairwise R) : l.Nodup := by
  have : Std.Irrefl R := ⟨fun a ha => hasym a a ha ha⟩
  exact h.nodup

theorem chain_rel_iff {l : List α} (h : l.Pairwise R) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) : R l[i] l[j] ↔ i < j := by
  constructor
  · intro hr
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hij
    · exact absurd hr (fun h => hasym _ _ h h)
    · exact absurd (List.pairwise_iff_getElem.mp h j i hj hi hij) (hasym _ _ hr)
  · exact fun hij => List.pairwise_iff_getElem.mp h i j hi hj hij

theorem chain_getElem_inj {l : List α} (h : l.Pairwise R) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) : l[i] = l[j] ↔ i = j :=
  (chain_nodup hasym h).getElem_inj_iff

theorem chain_unique {C : α → Prop} {l l' : List α} (h : IsChain R C l) (h' : IsChain R C l') :
    l = l' := by
  have hp : l.Perm l' := (List.perm_ext_iff_of_nodup (chain_nodup hasym h.1)
    (chain_nodup hasym h'.1)).mpr fun x => (h.2 x).trans (h'.2 x).symm
  have : Std.Antisymm R := ⟨fun a b hab hba => absurd hba (hasym _ _ hab)⟩
  exact hp.eq_of_pairwise' h.1 h'.1

end Index

/-- Finite strict total orders have chains. -/
theorem exists_chain [DecidableEq α] (R : α → α → Prop) [DecidableRel R] :
    ∀ (S : Finset α), (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x y → R y z → R x z) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → R x y ∨ R y x) →
      ∃ l : List α, l.Pairwise R ∧ ∀ x, x ∈ l ↔ x ∈ S := by
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ _ => ⟨[], List.Pairwise.nil, by simp⟩
  | @insert a S ha ih =>
    intro htrans htot
    obtain ⟨l, hl, hmem⟩ := ih (fun x hx y hy z hz => htrans x (by simp [hx]) y (by simp [hy]) z
      (by simp [hz])) (fun x hx y hy => htot x (by simp [hx]) y (by simp [hy]))
    refine ⟨l.filter (fun x => R x a) ++ a :: l.filter (fun x => ¬ R x a), ?_, ?_⟩
    · rw [List.pairwise_append, List.pairwise_cons]
      refine ⟨hl.sublist List.filter_sublist, ⟨fun y hy => ?_, hl.sublist List.filter_sublist⟩,
        fun x hx y hy => ?_⟩
      · simp only [List.mem_filter, decide_eq_true_eq] at hy
        have hyS := (hmem y).mp hy.1
        have hya : y ≠ a := fun h => ha (h ▸ hyS)
        rcases htot a (by simp) y (by simp [hyS]) (Ne.symm hya) with h | h
        · exact h
        · exact absurd h hy.2
      · simp only [List.mem_filter, decide_eq_true_eq, List.mem_cons] at hx hy
        rcases hy with rfl | hy
        · exact hx.2
        · have hyS := (hmem y).mp hy.1
          have hxS := (hmem x).mp hx.1
          have hya : y ≠ a := fun h => ha (h ▸ hyS)
          have hay : R a y := by
            rcases htot a (by simp) y (by simp [hyS]) (Ne.symm hya) with h | h
            · exact h
            · exact absurd h hy.2
          exact htrans x (by simp [hxS]) a (by simp) y (by simp [hyS]) hx.2 hay
    · intro x
      simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, List.mem_cons,
        Finset.mem_insert, hmem]
      by_cases hxa : x = a
      · simp [hxa]
      · constructor
        · rintro (⟨h, -⟩ | h | ⟨h, -⟩)
          · exact Or.inr h
          · exact absurd h hxa
          · exact Or.inr h
        · rintro (h | h)
          · exact absurd h hxa
          · by_cases hr : R x a
            · exact Or.inl ⟨h, hr⟩
            · exact Or.inr (Or.inr ⟨h, hr⟩)

/-- Finite strict total orders on a predicate have chains. -/
theorem exists_isChain [Finite α] (R : α → α → Prop) (C : α → Prop)
    (htrans : ∀ x y z, C x → C y → C z → R x y → R y z → R x z)
    (htot : ∀ x y, C x → C y → x ≠ y → R x y ∨ R y x) : ∃ l, IsChain R C l := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨l, hl, hmem⟩ := exists_chain R (Finset.univ.filter C)
    (fun x hx y hy z hz => htrans x y z (by simpa using hx) (by simpa using hy) (by simpa using hz))
    (fun x hx y hy => htot x y (by simpa using hx) (by simpa using hy))
  exact ⟨l, hl, fun x => by simpa using hmem x⟩

end AMProof
