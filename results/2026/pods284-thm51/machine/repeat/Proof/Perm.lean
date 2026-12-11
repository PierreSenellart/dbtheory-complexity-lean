import Mathlib
import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic

/-!
# Covering edge sets and the permanent

The edges of a `0/1` table `A` with `n` rows are the pairs `(i, j)` with `i, j < n` and entry
`(i, j)` true; an edge `(i, j)` touches the vertices `i` (a row) and `n + j` (a column). The edge
sets of size `n` touching all `2n` vertices are the perfect matchings, counted by the permanent.
-/

open Finset

namespace Problem

/-- Entry `(i, j)` of a table, `false` when missing. -/
def entry (A : List (List Bool)) (i j : ℕ) : Bool := (A.getD i []).getD j false

/-- The edges of the bipartite graph of a table. -/
def edges (A : List (List Bool)) : Finset (ℕ × ℕ) :=
  ((range A.length) ×ˢ (range A.length)).filter fun e => entry A e.1 e.2

/-- The vertices touched by a set of edges. -/
def vset (n : ℕ) (S : Finset (ℕ × ℕ)) : Finset ℕ := S.biUnion fun e => {e.1, n + e.2}

/-- The number of edge sets of size `k` touching all vertices. -/
def coverCount (A : List (List Bool)) (k : ℕ) : ℕ :=
  (((edges A).powersetCard k).filter fun S => vset A.length S = range (2 * A.length)).card

theorem mem_edges {A : List (List Bool)} {e : ℕ × ℕ} :
    e ∈ edges A ↔ e.1 < A.length ∧ e.2 < A.length ∧ entry A e.1 e.2 = true := by
  unfold edges
  simp [and_assoc]

theorem vset_subset {A : List (List Bool)} {S : Finset (ℕ × ℕ)} (hS : S ⊆ edges A) :
    vset A.length S ⊆ range (2 * A.length) := by
  intro w hw
  unfold vset at hw
  rw [mem_biUnion] at hw
  obtain ⟨e, he, hw⟩ := hw
  have := mem_edges.1 (hS he)
  simp only [mem_insert, mem_singleton] at hw
  rw [mem_range]
  omega

theorem coverCount_eq_perm (A : List (List Bool)) :
    coverCount A A.length = Cslib.Complexity.ZeroOnePermanent A := by
  classical
  rw [Cslib.Complexity.zeroOnePermanent_eq_card, coverCount]
  set n := A.length with hn
  have hentry : ∀ (i : Fin n) (j : ℕ), entry A i j = A[i].getD j false := by
    intro i j
    unfold entry
    rw [List.getD_eq_getElem _ _ i.2]
    rfl
  symm
  apply card_bij (fun σ _ => univ.image fun i : Fin n => ((i : ℕ), (σ i : ℕ)))
  · intro σ hσ
    rw [mem_filter] at hσ
    rw [mem_filter, mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e he
      rw [mem_image] at he
      obtain ⟨i, _, rfl⟩ := he
      rw [mem_edges]
      exact ⟨i.2, (σ i).2, by rw [hentry]; exact hσ.2 i⟩
    · rw [card_image_of_injective _ (fun a b h => Fin.ext (Prod.mk.inj h).1), card_univ,
        Fintype.card_fin]
    · apply le_antisymm (vset_subset ?_)
      · intro w hw
        rw [mem_range] at hw
        unfold vset
        rw [mem_biUnion]
        by_cases hw' : w < n
        · refine ⟨((w : ℕ), (σ ⟨w, hw'⟩ : ℕ)), mem_image.2 ⟨⟨w, hw'⟩, mem_univ _, rfl⟩, ?_⟩
          simp
        · refine ⟨(((σ.symm ⟨w - n, by omega⟩ : Fin n) : ℕ), (w - n)),
            mem_image.2 ⟨σ.symm ⟨w - n, by omega⟩, mem_univ _, by simp⟩, ?_⟩
          simp only [mem_insert, mem_singleton]
          right; omega
      · intro e he
        rw [mem_image] at he
        obtain ⟨i, _, rfl⟩ := he
        rw [mem_edges]
        exact ⟨i.2, (σ i).2, by rw [hentry]; exact hσ.2 i⟩
  · intro σ _ τ _ h
    ext i
    have : ((i : ℕ), (σ i : ℕ)) ∈ univ.image fun i : Fin n => ((i : ℕ), (τ i : ℕ)) := by
      rw [← h]; exact mem_image.2 ⟨i, mem_univ _, rfl⟩
    rw [mem_image] at this
    obtain ⟨i', _, hi'⟩ := this
    have h1 : i' = i := Fin.ext (Prod.mk.inj hi').1
    subst h1
    exact (Prod.mk.inj hi').2.symm
  · intro S hS
    rw [mem_filter, mem_powersetCard] at hS
    obtain ⟨⟨hSE, hcard⟩, hcov⟩ := hS
    have hrow : ∀ i : Fin n, ∃ e ∈ S, e.1 = i := by
      intro i
      have : (i : ℕ) ∈ vset n S := by rw [hcov, mem_range]; omega
      unfold vset at this
      rw [mem_biUnion] at this
      obtain ⟨e, he, hi⟩ := this
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with hi | hi
      · exact ⟨e, he, hi.symm⟩
      · omega
    choose g hgS hg1 using hrow
    have hg2 : ∀ i, (g i).2 < n := fun i => (mem_edges.1 (hSE (hgS i))).2.1
    let f : Fin n → Fin n := fun i => ⟨(g i).2, hg2 i⟩
    have hgeq : ∀ i, g i = ((i : ℕ), (f i : ℕ)) := by
      intro i; ext
      · exact hg1 i
      · rfl
    have hT : (univ.image fun i : Fin n => ((i : ℕ), (f i : ℕ))) = S := by
      apply eq_of_subset_of_card_le
      · intro e he
        rw [mem_image] at he
        obtain ⟨i, _, rfl⟩ := he
        rw [← hgeq]; exact hgS i
      · rw [hcard, card_image_of_injective _ (fun a b h => Fin.ext (Prod.mk.inj h).1),
          card_univ, Fintype.card_fin]
    have hsurj : Function.Surjective f := by
      intro j
      have : n + (j : ℕ) ∈ vset n S := by rw [hcov, mem_range]; omega
      unfold vset at this
      rw [mem_biUnion] at this
      obtain ⟨e, he, hj⟩ := this
      have he1 := (mem_edges.1 (hSE he)).1
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with hj | hj
      · omega
      · rw [← hT, mem_image] at he
        obtain ⟨i, _, rfl⟩ := he
        exact ⟨i, Fin.ext (by simp at hj; omega)⟩
    have hbij : Function.Bijective f :=
      ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
    refine ⟨Equiv.ofBijective f hbij, ?_, ?_⟩
    · rw [mem_filter]
      refine ⟨mem_univ _, fun i => ?_⟩
      have := (mem_edges.1 (hSE (hgS i))).2.2
      rw [hgeq, hentry] at this
      exact this
    · exact hT

end Problem
