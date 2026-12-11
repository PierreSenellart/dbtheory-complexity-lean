import Proof.Counts
import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic

/-!
# Perfect matchings as the extremal edge sets

For a set `C` of edges of the bipartite graph of an `n × n` table, the number of covered vertices
is at most `|C| + n`, with equality exactly for perfect matchings. These are counted by the
permanent.
-/

namespace Proof

open Problem

variable {A : List (List Bool)}

theorem edge_lt {C : Finset (ℕ × ℕ)} (hC : C ⊆ edgesF A) {e : ℕ × ℕ} (he : e ∈ C) :
    e.1 < A.length ∧ e.2 < A.length := by
  have := mem_edgesF.1 (hC he); exact ⟨this.1, this.2.1⟩

theorem card_fst_le_n {C : Finset (ℕ × ℕ)} (hC : C ⊆ edgesF A) :
    (C.image Prod.fst).card ≤ A.length := by
  calc (C.image Prod.fst).card ≤ (Finset.range A.length).card := Finset.card_le_card (by
        intro v hv; simp only [Finset.mem_image] at hv; obtain ⟨e, he, rfl⟩ := hv
        simpa using (edge_lt hC he).1)
    _ = A.length := by simp

theorem card_snd_le_n {C : Finset (ℕ × ℕ)} (hC : C ⊆ edgesF A) :
    (C.image Prod.snd).card ≤ A.length := by
  calc (C.image Prod.snd).card ≤ (Finset.range A.length).card := Finset.card_le_card (by
        intro v hv; simp only [Finset.mem_image] at hv; obtain ⟨e, he, rfl⟩ := hv
        simpa using (edge_lt hC he).2)
    _ = A.length := by simp

theorem ucov_le {C : Finset (ℕ × ℕ)} (hC : C ⊆ edgesF A) : ucov C ≤ C.card + A.length := by
  unfold ucov
  have := Finset.card_image_le (s := C) (f := Prod.fst)
  have := card_snd_le_n hC
  omega

theorem eq_of_ucov_eq {C : Finset (ℕ × ℕ)} (hC : C ⊆ edgesF A) (h : ucov C = C.card + A.length) :
    (C.image Prod.fst).card = A.length ∧ (C.image Prod.snd).card = A.length ∧
      C.card = A.length := by
  unfold ucov at h
  have := Finset.card_image_le (s := C) (f := Prod.fst)
  have := Finset.card_image_le (s := C) (f := Prod.snd)
  have := card_snd_le_n hC
  have := card_fst_le_n hC
  omega

/-- The edge set of a permutation. -/
def graphOf {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (ℕ × ℕ) :=
  Finset.univ.image fun i : Fin n => ((i : ℕ), ((σ i : Fin n) : ℕ))

theorem card_graphOf {n : ℕ} (σ : Equiv.Perm (Fin n)) : (graphOf σ).card = n := by
  unfold graphOf
  rw [Finset.card_image_of_injective _ (fun i j h => by
    simp only [Prod.mk.injEq] at h; exact Fin.ext h.1)]
  simp

theorem image_fst_graphOf {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (graphOf σ).image Prod.fst = Finset.range n := by
  ext v; simp only [graphOf, Finset.image_image, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_range, Function.comp_def]
  constructor
  · rintro ⟨i, rfl⟩; exact i.2
  · intro hv; exact ⟨⟨v, hv⟩, rfl⟩

theorem image_snd_graphOf {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (graphOf σ).image Prod.snd = Finset.range n := by
  ext v; simp only [graphOf, Finset.image_image, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_range, Function.comp_def]
  constructor
  · rintro ⟨i, rfl⟩; exact (σ i).2
  · intro hv; exact ⟨σ.symm ⟨v, hv⟩, by simp⟩

theorem ucov_graphOf {n : ℕ} (σ : Equiv.Perm (Fin n)) : ucov (graphOf σ) = 2 * n := by
  unfold ucov; rw [image_fst_graphOf, image_snd_graphOf]; simp; ring

theorem getD_eq_getElem (i : Fin A.length) (j : ℕ) :
    (A.getD i []).getD j false = A[i].getD j false := by
  simp [List.getD_eq_getElem?_getD]

theorem graphOf_subset {σ : Equiv.Perm (Fin A.length)}
    (hσ : ∀ i : Fin A.length, A[i].getD (σ i) false = true) : graphOf σ ⊆ edgesF A := by
  intro e he
  simp only [graphOf, Finset.mem_image, Finset.mem_univ, true_and] at he
  obtain ⟨i, rfl⟩ := he
  rw [mem_edgesF]
  exact ⟨i.2, (σ i).2, by rw [getD_eq_getElem i]; exact hσ i⟩

/-- The permanent counts the edge sets with `ucov C = |C| + n`. -/
theorem zeroOnePermanent_eq_card :
    Cslib.Complexity.ZeroOnePermanent A =
      ((edgesF A).powerset.filter fun C => ucov C = C.card + A.length).card := by
  classical
  unfold Cslib.Complexity.ZeroOnePermanent
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  simp only [Cslib.Complexity.boolTableMatrix, Matrix.transpose_apply, Matrix.of_apply]
  have hprod : ∀ σ : Equiv.Perm (Fin A.length),
      (∏ i : Fin A.length, (A[i].getD (σ i) false).toNat) =
        if ∀ i : Fin A.length, A[i].getD (σ i) false = true then 1 else 0 := by
    intro σ
    split_ifs with h
    · exact Finset.prod_eq_one fun i _ => by rw [h i]; rfl
    · push_neg at h
      obtain ⟨i, hi⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Bool.eq_false_iff.mpr hi]; rfl)
  simp only [hprod, Finset.sum_boole, Nat.cast_id]
  refine Finset.card_nbij (fun σ => graphOf σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ
    simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq]
    refine ⟨graphOf_subset hσ, ?_⟩
    rw [ucov_graphOf, card_graphOf]; ring
  · intro σ _ τ _ h
    change graphOf σ = graphOf τ at h
    ext i
    have hi : ((i : ℕ), ((σ i : Fin _) : ℕ)) ∈ graphOf τ := by
      rw [← h]; simp only [graphOf, Finset.mem_image, Finset.mem_univ, true_and]; exact ⟨i, rfl⟩
    simp only [graphOf, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at hi
    obtain ⟨j, hj1, hj2⟩ := hi
    have : j = i := Fin.ext hj1
    subst this
    exact hj2.symm
  · intro C hC
    simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq] at hC
    obtain ⟨hCE, hu⟩ := hC
    obtain ⟨h1, h2, h3⟩ := eq_of_ucov_eq hCE hu
    have hfst : C.image Prod.fst = Finset.range A.length :=
      Finset.eq_of_subset_of_card_le (fun v hv => by
        simp only [Finset.mem_image] at hv; obtain ⟨e, he, rfl⟩ := hv
        simpa using (edge_lt hCE he).1) (by simp [h1])
    have hinj2 : Set.InjOn Prod.snd (C : Set (ℕ × ℕ)) :=
      Finset.card_image_iff.mp (h2.trans h3.symm)
    have hex : ∀ i : Fin A.length, ∃ j : Fin A.length, ((i : ℕ), (j : ℕ)) ∈ C := by
      intro i
      have : (i : ℕ) ∈ C.image Prod.fst := by rw [hfst]; simp
      simp only [Finset.mem_image] at this
      obtain ⟨e, he, hei⟩ := this
      exact ⟨⟨e.2, (edge_lt hCE he).2⟩, by rw [← hei]; exact he⟩
    choose f hf using hex
    have finj : Function.Injective f := by
      intro i i' h
      have := hinj2 (hf i) (hf i') (by simp [h])
      simp only [Prod.mk.injEq] at this
      exact Fin.ext this.1
    let σ : Equiv.Perm (Fin A.length) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp finj)
    have hsub : graphOf σ ⊆ C := by
      intro e he
      simp only [graphOf, Finset.mem_image, Finset.mem_univ, true_and] at he
      obtain ⟨i, rfl⟩ := he
      exact hf i
    have hgeq : graphOf σ = C :=
      Finset.eq_of_subset_of_card_le hsub (by rw [card_graphOf, h3])
    refine ⟨σ, ?_, hgeq⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    intro i
    have := mem_edgesF.1 (hCE (hf i))
    rw [← getD_eq_getElem]
    exact this.2.2

end Proof
