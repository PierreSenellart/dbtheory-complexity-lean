import Proof.Blocks
import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic

/-! Covers of the clauses by blocks, and perfect matchings. -/

namespace Thm16

open Cslib.Complexity

section

variable (A : List (List Bool))

/-- A set of blocks meets every clause. -/
def Sat (P : Finset ℕ) : Prop := ∀ v < 2 * A.length, ∃ b ∈ P, inC A v b = true

instance : DecidablePred (Sat A) := fun P => by unfold Sat; infer_instance

/-- The number of clauses containing a block. -/
def deg (b : ℕ) : ℕ := ((Finset.range (2 * A.length)).filter fun v => inC A v b = true).card

theorem deg_le_two {b : ℕ} (hb : b < nb A.length) : deg A b ≤ 2 := by
  unfold deg
  by_cases h : ∃ v v', v < 2 * A.length ∧ v' < 2 * A.length ∧ inC A v b = true ∧
      inC A v' b = true ∧ v ≠ v'
  · obtain ⟨v, v', hv, hv', h1, h2, hne⟩ := h
    obtain ⟨i, j, hi, hj, he, rfl⟩ := inC_two A hv hv' hb h1 h2 hne
    calc _ ≤ ({i, A.length + j} : Finset ℕ).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_range] at hx
          simpa using (inC_slot A hx.1 hi hj he).1 hx.2
      _ ≤ 2 := Finset.card_le_two
  · push Not at h
    have : ((Finset.range (2 * A.length)).filter fun v => inC A v b = true).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha a' ha'
      simp only [Finset.mem_filter, Finset.mem_range] at ha ha'
      by_contra hne
      exact hne (h a a' ha.1 ha'.1 ha.2 ha'.2)
    omega

theorem double_count (P : Finset ℕ) :
    ∑ v ∈ Finset.range (2 * A.length), (P.filter fun b => inC A v b = true).card =
      ∑ b ∈ P, deg A b := by
  unfold deg
  simp only [Finset.card_filter]
  exact Finset.sum_comm

theorem sum_ge (P : Finset ℕ) (hP : Sat A P) :
    2 * A.length ≤ ∑ v ∈ Finset.range (2 * A.length), (P.filter fun b => inC A v b = true).card := by
  calc 2 * A.length = ∑ _v ∈ Finset.range (2 * A.length), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun v hv => by
        obtain ⟨b, hb, h⟩ := hP v (by simpa using hv)
        exact Finset.card_pos.2 ⟨b, Finset.mem_filter.2 ⟨hb, h⟩⟩

theorem sum_deg_le (P : Finset ℕ) (hP : P ⊆ Finset.range (nb A.length)) :
    ∑ b ∈ P, deg A b ≤ 2 * P.card := by
  calc _ ≤ ∑ _b ∈ P, 2 := Finset.sum_le_sum fun b hb => deg_le_two A (by simpa using hP hb)
    _ = 2 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- A cover has at least `n` blocks. -/
theorem card_ge (P : Finset ℕ) (hP : P ⊆ Finset.range (nb A.length)) (hs : Sat A P) :
    A.length ≤ P.card := by
  have := sum_ge A P hs
  rw [double_count] at this
  have := sum_deg_le A P hP
  omega

/-- In a cover with `n` blocks, every block is in two clauses and every clause has one block. -/
theorem tight (P : Finset ℕ) (hP : P ⊆ Finset.range (nb A.length)) (hs : Sat A P)
    (hc : P.card = A.length) :
    (∀ b ∈ P, deg A b = 2) ∧
      ∀ v < 2 * A.length, (P.filter fun b => inC A v b = true).card = 1 := by
  have h1 := sum_ge A P hs
  have h2 := sum_deg_le A P hP
  rw [double_count] at h1
  constructor
  · have heq : ∑ b ∈ P, deg A b = ∑ _b ∈ P, 2 := by
      rw [Finset.sum_const, smul_eq_mul]; omega
    intro b hb
    exact (Finset.sum_eq_sum_iff_of_le fun b hb => deg_le_two A (by simpa using hP hb)).1 heq b hb
  · have heq : ∑ v ∈ Finset.range (2 * A.length), (P.filter fun b => inC A v b = true).card =
        ∑ _v ∈ Finset.range (2 * A.length), 1 := by
      rw [double_count]; simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      omega
    intro v hv
    exact ((Finset.sum_eq_sum_iff_of_le fun v hv => by
      obtain ⟨b, hb, h⟩ := hs v (by simpa using hv)
      exact Finset.card_pos.2 ⟨b, Finset.mem_filter.2 ⟨hb, h⟩⟩).1 heq.symm v
        (by simpa using hv)).symm

theorem edge_getD {i j : ℕ} (hi : i < A.length) : edge A i j = A[i].getD j false := by
  simp [edge, List.getD_eq_getElem?_getD, hi]

/-- The cover of a perfect matching. -/
def coverOf (σ : Equiv.Perm (Fin A.length)) : Finset ℕ :=
  Finset.univ.image fun i : Fin A.length => slotB A.length i (σ i)

theorem coverOf_card (σ : Equiv.Perm (Fin A.length)) : (coverOf A σ).card = A.length := by
  unfold coverOf
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i i' h
  exact Fin.ext (slotB_inj (σ i).2 (σ i').2 h).1

theorem coverOf_sub (σ : Equiv.Perm (Fin A.length)) :
    coverOf A σ ⊆ Finset.range (nb A.length) := by
  intro b hb
  simp only [coverOf, Finset.mem_image, Finset.mem_univ, true_and] at hb
  obtain ⟨i, rfl⟩ := hb
  simpa using (slotB_lt i.2 (σ i).2).2

theorem coverOf_sat (σ : Equiv.Perm (Fin A.length))
    (hσ : ∀ i : Fin A.length, edge A i (σ i) = true) : Sat A (coverOf A σ) := by
  intro v hv
  by_cases hvn : v < A.length
  · refine ⟨slotB A.length v (σ ⟨v, hvn⟩), Finset.mem_image.2 ⟨⟨v, hvn⟩, by simp, rfl⟩, ?_⟩
    exact (inC_slot A hv hvn (σ ⟨v, hvn⟩).2 (hσ ⟨v, hvn⟩)).2 (Or.inl rfl)
  · let j : Fin A.length := ⟨v - A.length, by omega⟩
    let i := σ.symm j
    refine ⟨slotB A.length i (σ i), Finset.mem_image.2 ⟨i, by simp, rfl⟩, ?_⟩
    refine (inC_slot A hv i.2 (σ i).2 (hσ _)).2 (Or.inr ?_)
    simp only [i, Equiv.apply_symm_apply, j]
    omega

/-- The covers with `n` blocks are the covers of the perfect matchings. -/
theorem card_tight_covers :
    ((Finset.range (nb A.length)).powerset.filter fun P => Sat A P ∧ P.card = A.length).card =
      ZeroOnePermanent A := by
  classical
  rw [zeroOnePermanent_eq_card]
  symm
  apply Finset.card_bij (fun σ _ => coverOf A σ)
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hσ' : ∀ i : Fin A.length, edge A i (σ i) = true := fun i => by
      rw [edge_getD A i.2]; simpa [Fin.getElem_fin] using hσ i
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨coverOf_sub A σ, coverOf_sat A σ hσ', coverOf_card A σ⟩
  · intro σ _ τ _ h
    ext i
    have : slotB A.length i (σ i) ∈ coverOf A τ := h ▸ Finset.mem_image.2 ⟨i, by simp, rfl⟩
    obtain ⟨i', _, h'⟩ := Finset.mem_image.1 this
    obtain ⟨h1, h2⟩ := slotB_inj (τ i').2 (σ i).2 h'
    have : i' = i := Fin.ext h1
    subst this
    first | exact h2.symm | exact Fin.ext h2.symm
  · intro P hP
    simp only [Finset.mem_filter, Finset.mem_powerset] at hP
    obtain ⟨hsub, hs, hc⟩ := hP
    obtain ⟨hdeg, hone⟩ := tight A P hsub hs hc
    -- every block of `P` is the slot of an edge
    have hslot : ∀ b ∈ P, ∃ i j, i < A.length ∧ j < A.length ∧ edge A i j = true ∧
        b = slotB A.length i j := by
      intro b hb
      have hbD : b < nb A.length := by simpa using hsub hb
      have h2 := hdeg b hb
      unfold deg at h2
      have h2' : 1 < ((Finset.range (2 * A.length)).filter fun v => inC A v b = true).card := by
        omega
      obtain ⟨v, hv1, v', hv2, hne⟩ := Finset.one_lt_card.1 h2'
      simp only [Finset.mem_filter, Finset.mem_range] at hv1 hv2
      exact inC_two A hv1.1 hv2.1 hbD hv1.2 hv2.2 hne
    have hex : ∀ i : Fin A.length, ∃ j : Fin A.length, slotB A.length i j ∈ P ∧
        edge A i j = true := by
      intro i
      obtain ⟨b, hb, hin⟩ := hs i (by omega)
      obtain ⟨i', j, hi', hj, he, rfl⟩ := hslot b hb
      rcases (inC_slot A (by omega) hi' hj he).1 hin with h | h
      · subst h; exact ⟨⟨j, hj⟩, hb, he⟩
      · omega
    choose f hf using hex
    have hinj : Function.Injective f := by
      intro i i' h
      have h1 := (hf i).1
      have h2 := (hf i').1
      rw [h] at h1
      have hv : A.length + f i' < 2 * A.length := by omega
      have hc1 := (inC_slot A hv i.2 (f i').2 (h ▸ (hf i).2)).2 (Or.inr rfl)
      have hc2 := (inC_slot A hv i'.2 (f i').2 (hf i').2).2 (Or.inr rfl)
      have := Finset.card_le_one.1 (le_of_eq (hone _ hv)) _
        (Finset.mem_filter.2 ⟨h1, hc1⟩) _ (Finset.mem_filter.2 ⟨h2, hc2⟩)
      exact Fin.ext (slotB_inj (f i').2 (f i').2 this).1
    let σ : Equiv.Perm (Fin A.length) :=
      Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
    refine ⟨σ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      have := (hf i).2
      rw [edge_getD A i.2] at this
      simpa [σ, Fin.getElem_fin] using this
    · apply Finset.eq_of_subset_of_card_le
      · intro b hb
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hb
        exact (hf i).1
      · rw [hc, coverOf_card]

end

end Thm16
