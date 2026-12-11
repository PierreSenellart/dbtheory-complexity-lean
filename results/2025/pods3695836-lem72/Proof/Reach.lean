import Mathlib

/-!
# Reachability as a bipartite matching

For a directed graph `E` on `A` with source set `S` and target set `T`, the bipartite graph
`Mr` has left side `{σ} ∪ A` (`σ = none`) and right side `A ∪ {τ}` (`τ = none`), with edges
`(σ, y)` for `y ∈ S`, `(x, τ)` for `x ∈ T`, `(x, y)` for `E x y`, and `(x, x)`. It has a matching
saturating the left side iff some target is reachable from some source (the standard
reduction from reachability to bipartite perfect matching).
-/

namespace Proof

variable {A : Type} (E : A → A → Prop) (S T : A → Prop)

/-- The bipartite graph of the reduction. -/
def Mr : Option A → Option A → Prop
  | none, some y => S y
  | some x, none => T x
  | some x, some y => E x y ∨ x = y
  | none, none => False

/-- Paths of length exactly `n` from a source. -/
def PathN : ℕ → A → Prop
  | 0, u => S u
  | n + 1, w => ∃ u, PathN n u ∧ E u w

variable {E S T}

theorem pathN_of_rtg {s u : A} (hs : S s) (h : Relation.ReflTransGen E s u) :
    ∃ n, PathN E S n u := by
  induction h with
  | refl => exact ⟨0, hs⟩
  | tail _ hbc ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, hn, hbc⟩

theorem rtg_of_pathN : ∀ {n : ℕ} {u : A}, PathN E S n u →
    ∃ s, S s ∧ Relation.ReflTransGen E s u
  | 0, u, h => ⟨u, h, Relation.ReflTransGen.refl⟩
  | n + 1, _, ⟨u, hu, he⟩ => by
    obtain ⟨s, hs, hp⟩ := rtg_of_pathN hu
    exact ⟨s, hs, hp.tail he⟩

/-- The invariant of the path construction. -/
def Good [DecidableEq A] (n : ℕ) (u : A) : Prop :=
  ∃ (D : Finset A) (g : A → A) (s0 : A), S s0 ∧ u ∉ D ∧ (∀ x ∈ D, E x (g x)) ∧
    Set.InjOn g D ∧ s0 ∉ D.image g ∧ insert s0 (D.image g) = insert u D ∧
    ∀ x ∈ D, ∃ m < n, PathN E S m x

theorem good_of_min [DecidableEq A] :
    ∀ (n : ℕ) (u : A), PathN E S n u → (∀ m < n, ¬PathN E S m u) → Good (E := E) (S := S) n u
  | 0, u, hu, _ => ⟨∅, id, u, hu, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | n + 1, w, ⟨u, hu, huw⟩, hmin => by
    have humin : ∀ m < n, ¬PathN E S m u := fun m hm hmu =>
      hmin (m + 1) (by omega) ⟨u, hmu, huw⟩
    obtain ⟨D, g, s0, hs0, huD, hE, hinj, hs0g, heq, hdist⟩ := good_of_min n u hu humin
    have hwu : w ≠ u := by
      rintro rfl
      exact hmin n (by omega) hu
    have hwD : w ∉ D := by
      intro hw
      obtain ⟨m, hm, hmw⟩ := hdist w hw
      exact hmin m (by omega) hmw
    have hwD' : w ∉ insert u D := by
      rw [Finset.mem_insert]; push Not; exact ⟨hwu, hwD⟩
    have hgD : ∀ x ∈ D, g x ∈ insert u D := by
      intro x hx
      rw [← heq]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem g hx)
    have himg : (insert u D).image (Function.update g u w) = insert w (D.image g) := by
      rw [Finset.image_insert, Function.update_self]
      congr 1
      refine Finset.image_congr fun x hx => ?_
      have : x ≠ u := fun h => huD (by rw [← h]; exact hx)
      simp [Function.update_of_ne this]
    refine ⟨insert u D, Function.update g u w, s0, hs0, hwD', ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [Function.update_self]; exact huw
      · have : x ≠ u := fun h => huD (by rw [← h]; exact hx)
        rw [Function.update_of_ne this]; exact hE x hx
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      have upd : ∀ z ∈ D, Function.update g u w z = g z := fun z hz =>
        Function.update_of_ne (fun h => huD (by rw [← h]; exact hz)) _ _
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · rw [Function.update_self, upd y hy] at hxy
        exact absurd (hxy ▸ hgD y hy) hwD'
      · rw [Function.update_self, upd x hx] at hxy
        exact absurd (hxy ▸ hgD x hx) hwD'
      · rw [upd x hx, upd y hy] at hxy
        exact hinj hx hy hxy
    · rw [himg, Finset.mem_insert]
      push Not
      refine ⟨?_, hs0g⟩
      rintro rfl
      apply hwD'
      rw [← heq]
      exact Finset.mem_insert_self _ _
    · rw [himg, Finset.insert_comm, heq]
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨n, by omega, hu⟩
      · obtain ⟨m, hm, h⟩ := hdist x hx
        exact ⟨m, by omega, h⟩

theorem matching_of_reach [Finite A]
    (h : ∃ s t, S s ∧ T t ∧ Relation.ReflTransGen E s t) :
    ∃ f : Option A → Option A, Function.Injective f ∧ ∀ x, Mr E S T x (f x) := by
  classical
  obtain ⟨s, t, hs, ht, hst⟩ := h
  have hex : ∃ n, PathN E S n t := pathN_of_rtg hs hst
  let n := Nat.find hex
  obtain ⟨D, g, s0, hs0, htD, hE, hinj, hs0g, heq, -⟩ :=
    good_of_min (E := E) (S := S) n t (Nat.find_spec hex) fun m hm => Nat.find_min hex hm
  let f : Option A → Option A := fun
    | none => some s0
    | some x => if x ∈ D then some (g x) else if x = t then none else some x
  have hfD : ∀ x ∈ D, g x ∈ insert t D := by
    intro x hx
    rw [← heq]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem g hx)
  have hs0D : s0 ∈ insert t D := by
    rw [← heq]; exact Finset.mem_insert_self _ _
  refine ⟨f, ?_, ?_⟩
  · intro a b hab
    rcases a with _ | x <;> rcases b with _ | y
    · rfl
    · exfalso
      by_cases hy : y ∈ D
      · simp only [f, hy, ↓reduceIte] at hab
        exact hs0g (Option.some_injective _ hab ▸ Finset.mem_image_of_mem g hy)
      · by_cases hyt : y = t
        · subst hyt; simp [f, hy] at hab
        · simp only [f, hy, hyt, ↓reduceIte] at hab
          obtain rfl := Option.some_injective _ hab
          simp [hy, hyt] at hs0D
    · exfalso
      by_cases hx : x ∈ D
      · simp only [f, hx, ↓reduceIte] at hab
        exact hs0g (Option.some_injective _ hab ▸ Finset.mem_image_of_mem g hx)
      · by_cases hxt : x = t
        · subst hxt; simp [f, hx] at hab
        · simp only [f, hx, hxt, ↓reduceIte] at hab
          obtain rfl := Option.some_injective _ hab
          simp [hx, hxt] at hs0D
    · have hf1 : ∀ z ∈ D, f (some z) = some (g z) := fun z hz => by simp [f, hz]
      have hf2 : f (some t) = none := by simp [f, htD]
      have hf3 : ∀ z, z ∉ D → z ≠ t → f (some z) = some z := fun z hz hzt => by
        simp [f, hz, hzt]
      have hcases : ∀ z, z ∈ D ∨ z = t ∨ (z ∉ D ∧ z ≠ t) := by
        intro z
        by_cases hz : z ∈ D
        · exact Or.inl hz
        · by_cases hzt : z = t
          · exact Or.inr (Or.inl hzt)
          · exact Or.inr (Or.inr ⟨hz, hzt⟩)
      rcases hcases x with hx | rfl | ⟨hx, hxt⟩ <;> rcases hcases y with hy | rfl | ⟨hy, hyt⟩
      · rw [hf1 x hx, hf1 y hy] at hab
        exact congrArg some (hinj hx hy (Option.some_injective _ hab))
      · rw [hf1 x hx, hf2] at hab; exact absurd hab (by simp)
      · rw [hf1 x hx, hf3 y hy hyt] at hab
        have h1 := hfD x hx
        rw [Option.some_injective _ hab] at h1
        simp [hy, hyt] at h1
      · rw [hf2, hf1 y hy] at hab; exact absurd hab (by simp)
      · rfl
      · rw [hf2, hf3 y hy hyt] at hab; exact absurd hab (by simp)
      · rw [hf3 x hx hxt, hf1 y hy] at hab
        have h1 := hfD y hy
        rw [← Option.some_injective _ hab] at h1
        simp [hx, hxt] at h1
      · rw [hf3 x hx hxt, hf2] at hab; exact absurd hab (by simp)
      · rw [hf3 x hx hxt, hf3 y hy hyt] at hab
        exact hab
  · intro x
    rcases x with _ | x
    · exact hs0
    · simp only [f]
      split_ifs with hx hxt
      · exact Or.inl (hE x hx)
      · subst hxt; exact ht
      · exact Or.inr rfl

theorem reach_of_matching [Finite A]
    (h : ∃ f : Option A → Option A, Function.Injective f ∧ ∀ x, Mr E S T x (f x)) :
    ∃ s t, S s ∧ T t ∧ Relation.ReflTransGen E s t := by
  classical
  obtain ⟨f, hf, hM⟩ := h
  by_contra hno
  push Not at hno
  have := Fintype.ofFinite A
  let Z : Finset A := Finset.univ.filter fun x => ∃ s, S s ∧ Relation.ReflTransGen E s x
  have hmaps : ∀ a ∈ insert none (Z.image some), f a ∈ Z.image some := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · have h0 := hM none
      rcases hfn : f none with _ | y
      · rw [hfn] at h0; exact h0.elim
      · rw [hfn] at h0
        exact Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, h0, Relation.ReflTransGen.refl⟩)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨s, hs, hsx⟩ := (Finset.mem_filter.mp hx).2
      have h0 := hM (some x)
      rcases hfx : f (some x) with _ | y
      · rw [hfx] at h0
        exact absurd hsx (hno s x hs h0)
      · rw [hfx] at h0
        rcases h0 with h0 | rfl
        · exact Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, hsx.tail h0⟩)
        · exact Finset.mem_image_of_mem _ hx
  have hle := Finset.card_le_card_of_injOn f hmaps hf.injOn
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _
    (Option.some_injective _)] at hle
  omega

theorem reach_iff_matching [Finite A] :
    (∃ s t, S s ∧ T t ∧ Relation.ReflTransGen E s t) ↔
      ∃ f : Option A → Option A, Function.Injective f ∧ ∀ x, Mr E S T x (f x) :=
  ⟨matching_of_reach, reach_of_matching⟩

end Proof
