import Proof.Correct
import Proof.PolyTime
import CslibFrontier.Computability.Complexity.Reduction.Guard

/-!
# NP-hardness of `k`-Minimal Sufficient Reason

For `k = 2c + 1`, the constructed instance `(S⁺, S⁻, x̄, {gate})` is a yes-instance exactly when
the graph has a vertex cover of `ℓ` vertices:

* `{gate}` is always a sufficient reason, since every vector with the gate set is classified `1`;
* its only proper subset `∅` is a sufficient reason exactly when every vector is classified `1`,
  which fails exactly when there is a vertex cover of `ℓ` vertices.
-/

open Cslib.Complexity Problem Turing.MultiTapeTM

namespace Proof

variable (c : ℕ) (x : VertexCoverInstance)

theorem classifies_xVec (hc : 1 ≤ c) (hg : guard x = true) : F c x (xVec c x) := by
  rw [xVec_eq]
  refine classifies_of_gate c x hc hg ?_ (Finset.mem_singleton_self _)
  intro i hi
  rw [Finset.mem_singleton.1 hi]
  simp [gate, dim]

theorem classifies_of_getElem (hc : 1 ≤ c) (hg : guard x = true) {y : List Bool}
    (hy : y.length = dim x c) (hgy : y[gate x c]? = some true) : F c x y := by
  rw [eq_ind_supp y, hy]
  refine classifies_of_gate c x hc hg (hy ▸ supp_subset y) ?_
  have hlt : gate x c < y.length := by rw [hy]; simp [gate, dim]
  simp only [supp, Finset.mem_filter, Finset.mem_range, hlt, true_and]
  rw [List.getD_eq_getElem?_getD, hgy]
  rfl

theorem wellFormed (hc : 1 ≤ c) : WellFormed (2 * c + 1) (inst c x) := by
  have hlen : (xVec c x).length = dim x c := by rw [xVec_eq, length_ind]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [inst, hlen, dim]; omega
  · intro v hv
    obtain ⟨E, -, j, -, rfl⟩ := (mem_pos x c).1 hv
    simp only [inst, hlen, length_ind]
  · intro v hv
    obtain ⟨S, -, rfl⟩ := (mem_neg x c).1 hv
    simp only [inst, hlen, length_ind]
  · intro i hi
    simp only [inst, Finset.mem_singleton] at hi
    simp only [inst, hlen, Finset.mem_range, hi, dim]; omega
  · simp only [inst]
    rw [Finset.card_union_of_disjoint (disjoint_pos_neg x c), card_neg x c hc]
    obtain ⟨hE, -, -⟩ := tri_mem x (i := 0) (by omega)
    have hsub : ((Finset.range (c + 1)).image fun j => ind (dim x c)
        (posSet x c {nV x + 3 * 0, nV x + 3 * 0 + 1} j)) ⊆
        (posList c x).toFinset := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
      exact (mem_pos x c).2 ⟨_, hE, j, Finset.mem_range.1 hj, rfl⟩
    have := Finset.card_le_card hsub
    rw [card_copies c x hE] at this
    omega

theorem isYes_iff (hc : 1 ≤ c) (hg : guard x = true) :
    (WellFormed (2 * c + 1) (inst c x) ∧
      IsMinimalSufficientReason (2 * c + 1) (inst c x).pos (inst c x).neg (inst c x).x
        (inst c x).X) ↔ x ∈ VertexCover := by
  have hlen : (xVec c x).length = dim x c := by rw [xVec_eq, length_ind]
  have hfx := classifies_xVec c x hc hg
  have hSR : IsSufficientReason (2 * c + 1) (inst c x).pos (inst c x).neg (inst c x).x
      (inst c x).X := by
    intro y hy hyX
    simp only [inst] at hy hyX ⊢
    have hgy : y[gate x c]? = some true := by
      rw [hyX (gate x c) (by simp [gate]), xVec_eq, getElem?_ind]
      simp [gate, dim]
    exact iff_of_true (classifies_of_getElem c x hc hg (hy.trans hlen) hgy) hfx
  have hempty : IsSufficientReason (2 * c + 1) (inst c x).pos (inst c x).neg (inst c x).x ∅ ↔
      x ∉ VertexCover := by
    constructor
    · intro h hvc
      obtain ⟨Z, hZ, hnf⟩ := exists_not_classifies c x hc hg hvc
      apply hnf
      have := h (ind (dim x c) Z) (by simp [inst, hlen]) (by simp)
      exact this.2 hfx
    · intro hvc y hy _
      refine iff_of_true ?_ hfx
      by_contra hnf
      simp only [inst] at hy
      rw [eq_ind_supp y, hy, hlen] at hnf
      exact hvc (vc_of_not_classifies c x hc hg (hlen ▸ hy ▸ supp_subset y) hnf)
  constructor
  · rintro ⟨-, -, hmin⟩
    by_contra hvc
    exact hmin ⟨∅, by simp [inst], hempty.2 hvc⟩
  · intro hvc
    refine ⟨wellFormed c x hc, hSR, ?_⟩
    rintro ⟨Y, hY, hYSR⟩
    have : Y = ∅ := by
      simp only [inst] at hY
      exact Finset.ssubset_singleton_iff.1 hY
    subst this
    exact hempty.1 hYSR hvc

theorem badInst_not_wellFormed (k : ℕ) : ¬ WellFormed k badInst := by
  rintro ⟨h, -⟩; simp [badInst] at h

theorem reduction (q : Param) :
    PolyTimeReducible encVertexCoverInstance Spec.enc VertexCover {i | IsYes q i} := by
  obtain ⟨k, hodd, hk3⟩ := q
  obtain ⟨c, rfl⟩ := hodd
  have hc : 1 ≤ c := by omega
  refine PolyTimeReducible.of_guard badInst guard_polyTime (inst_polyTime c)
    (fun h => badInst_not_wellFormed _ h.1) fun a => ?_
  by_cases hg : guard a = true
  · simp only [Set.mem_setOf_eq, IsYes, hg, true_and]
    exact (isYes_iff c a hc hg).symm
  · have hg' : guard a = false := by simpa using hg
    simp only [Set.mem_setOf_eq, hg', Bool.false_eq_true, false_and, iff_false]
    intro hvc
    apply hg
    rw [guard_iff, nV, Cslib.Complexity.Graph.length_distinctVertices]
    exact (mem_VertexCover_iff_exists_card_le.1 hvc).1

end Proof
