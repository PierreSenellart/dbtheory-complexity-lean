import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# The combinatorial core of the hardness proof

After the paper's construction, a valid repair is described by the set `U₁` of vertices
whose `R`-fact is added and the set `U₂` of arcs whose `T`-fact is added; its repair cost
is `|U₁| + |U₂|` and its bag-set value the number `N(U₁, U₂)` of incident pairs
`(x, (u, v)) ∈ U₁ × U₂` with `x ∈ {u, v}`. With budget `k²` and target `2k(k - 1)`, this
is possible exactly when the graph has a clique of size `k` (the analogue, for the
incidence graph, of the paper's "`|R| · |T| ≥ k²` and `|R| + |T| ≤ 2k`" argument).
-/

noncomputable section

namespace ProofComb

open scoped Classical

/-- The arithmetic of the (2) ⇒ (1) direction. -/
theorem arith (k s m e N : ℕ) (hk : 2 ≤ k) (h1 : s + m ≤ k*k) (h2 : 2*(k*k-k) ≤ N)
    (h3 : N ≤ s*m) (h4 : N ≤ m + e) (h5 : e ≤ m) (h6 : e ≤ s*s - s) : k ≤ s ∧ s*s - s ≤ e := by
  have hkk : k ≤ k * k := Nat.le_mul_self k
  have hss : s ≤ s * s := Nat.le_mul_self s
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 2 := ⟨k - 2, by omega⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp at h3
    have e2 : (K+2)*(K+2) - (K+2) = K*K + 3*K + 2 := by ring_nf; omega
    omega
  by_cases hks : K + 2 ≤ s
  · refine ⟨hks, ?_⟩
    have : m ≤ (K+2)*(K+2) - (K+2) := by
      have : (K+2) ≤ s := hks
      omega
    have : 2 * m ≤ N := by omega
    have hm : m = (K+2)*(K+2) - (K+2) := by omega
    have hs' : s = K + 2 := by omega
    subst hs'
    omega
  · exfalso
    push Not at hks
    obtain ⟨S, rfl⟩ : ∃ S, s = S + 1 := ⟨s - 1, by omega⟩
    have hS : S ≤ K := by omega
    have e1 : (S+1)*(S+1) - (S+1) = S*S + S := by ring_nf; omega
    have e2 : (K+2)*(K+2) - (K+2) = K*K + 3*K + 2 := by ring_nf; omega
    rw [e1] at h6
    rw [e2] at h2
    have : S * S ≤ K * K := Nat.mul_le_mul hS hS
    nlinarith

variable {V : Type} [Fintype V]

/-- The incident pairs of `U₁ × U₂`. -/
def NSet (U1 : Finset V) (U2 : Finset (V × V)) : Finset (V × (V × V)) :=
  (U1 ×ˢ U2).filter (fun x => x.1 = x.2.1 ∨ x.1 = x.2.2)

/-- The combinatorial problem: arcs `U₂` and vertices `U₁` of total size at most `k²`
with at least `2 (k² - k)` incident pairs. -/
def BipProb (Adj : V → V → Prop) (k : ℕ) : Prop :=
  ∃ (U1 : Finset V) (U2 : Finset (V × V)), (∀ p ∈ U2, Adj p.1 p.2 ∧ p.1 ≠ p.2) ∧
    U1.card + U2.card ≤ k * k ∧ 2 * (k * k - k) ≤ (NSet U1 U2).card

omit [Fintype V] in
theorem nset_le_mul (U1 : Finset V) (U2 : Finset (V × V)) :
    (NSet U1 U2).card ≤ U1.card * U2.card := by
  rw [← Finset.card_product]
  exact Finset.card_filter_le _ _

omit [Fintype V] in
theorem nset_le_add (U1 : Finset V) (U2 : Finset (V × V)) :
    (NSet U1 U2).card ≤
      U2.card + (U2.filter fun p => p.1 ∈ U1 ∧ p.2 ∈ U1).card := by
  set F1 := U2.filter fun p => p.1 ∈ U1
  set F2 := U2.filter fun p => p.2 ∈ U1
  have hsub : NSet U1 U2 ⊆ F1.image (fun p => (p.1, p)) ∪ F2.image (fun p => (p.2, p)) := by
    intro x hx
    simp only [NSet, Finset.mem_filter, Finset.mem_product] at hx
    obtain ⟨⟨h1, h2⟩, h3 | h3⟩ := hx
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x.2, ?_, ?_⟩)
      · simp only [F1, Finset.mem_filter]
        exact ⟨h2, h3 ▸ h1⟩
      · rw [← h3]
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x.2, ?_, ?_⟩)
      · simp only [F2, Finset.mem_filter]
        exact ⟨h2, h3 ▸ h1⟩
      · rw [← h3]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (F1.image (fun p => (p.1, p))) (F2.image (fun p => (p.2, p)))
  have h3 : (F1.image (fun p => (p.1, p))).card ≤ F1.card := Finset.card_image_le
  have h4 : (F2.image (fun p => (p.2, p))).card ≤ F2.card := Finset.card_image_le
  have h5 := Finset.card_union_add_card_inter F1 F2
  have h6 : F1 ∪ F2 ⊆ U2 := Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)
  have h7 : F1 ∩ F2 = U2.filter fun p => p.1 ∈ U1 ∧ p.2 ∈ U1 := by
    ext p
    simp [F1, F2]
    tauto
  have h8 := Finset.card_le_card h6
  rw [h7] at h5
  omega

theorem bipProb_iff (Adj : V → V → Prop) (k : ℕ) (hk : k ≤ Fintype.card V) :
    BipProb Adj k ↔ ∃ C : Finset V, (∀ x ∈ C, ∀ y ∈ C, x ≠ y → Adj x y) ∧ k ≤ C.card := by
  constructor
  · rintro ⟨U1, U2, harc, hcost, hval⟩
    by_cases hk2 : k ≤ 1
    · obtain ⟨C, -, hC⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) hk
      refine ⟨C, fun x hx y hy hxy => ?_, hC.ge⟩
      exact absurd (Finset.card_le_one.mp (hC ▸ hk2) x hx y hy) hxy
    push Not at hk2
    set E := U2.filter fun p => p.1 ∈ U1 ∧ p.2 ∈ U1
    have hEsub : E ⊆ U1.offDiag := by
      intro p hp
      simp only [E, Finset.mem_filter] at hp
      exact Finset.mem_offDiag.mpr ⟨hp.2.1, hp.2.2, (harc p hp.1).2⟩
    have hE1 := Finset.card_le_card hEsub
    rw [Finset.offDiag_card] at hE1
    have hE2 : E.card ≤ U2.card := Finset.card_filter_le _ _
    obtain ⟨hks, hE⟩ := arith k U1.card U2.card E.card (NSet U1 U2).card hk2 hcost hval
      (nset_le_mul U1 U2) (nset_le_add U1 U2) hE2 hE1
    have hEq : E = U1.offDiag := by
      refine Finset.eq_of_subset_of_card_le hEsub ?_
      rw [Finset.offDiag_card]
      exact hE
    refine ⟨U1, fun x hx y hy hxy => ?_, hks⟩
    have : (x, y) ∈ E := hEq ▸ Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩
    exact (harc _ (Finset.mem_filter.mp this).1).1
  · rintro ⟨C, hC, hkC⟩
    obtain ⟨U1, hU1C, hU1⟩ := Finset.exists_subset_card_eq hkC
    refine ⟨U1, U1.offDiag, fun p hp => ?_, ?_, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp hp
      exact ⟨hC _ (hU1C h1) _ (hU1C h2) h3, h3⟩
    · rw [Finset.offDiag_card, hU1]
      have := Nat.le_mul_self k
      omega
    · let φ : Bool × (V × V) → V × (V × V) := fun x => (if x.1 then x.2.2 else x.2.1, x.2)
      have hinj : Set.InjOn φ ((Finset.univ : Finset Bool) ×ˢ U1.offDiag : Finset _) := by
        rintro ⟨c, p⟩ hp ⟨c', p'⟩ hp' h
        simp only [φ, Prod.mk.injEq] at h
        obtain ⟨h1, rfl⟩ := h
        have hne := (Finset.mem_offDiag.mp (Finset.mem_product.mp hp).2).2.2
        cases c <;> cases c' <;> simp_all [eq_comm]
      have hsub : ((Finset.univ : Finset Bool) ×ˢ U1.offDiag).image φ ⊆ NSet U1 U1.offDiag := by
        intro x hx
        obtain ⟨⟨c, p⟩, hp, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨-, hp⟩ := Finset.mem_product.mp hp
        obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp hp
        simp only [NSet, Finset.mem_filter, Finset.mem_product, φ]
        cases c <;> simp [h1, h2, hp]
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.offDiag_card, hU1] at this
      simpa using this

end ProofComb

end
