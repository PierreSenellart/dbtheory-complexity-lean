import Mathlib

/-!
# Trees given by a parent function

A finite graph in which every vertex but a root is joined to its parent, the parent being
of smaller rank, is a tree. In an acyclic graph, every path lies inside the support of any
walk with the same ends.
-/

namespace Proof

open SimpleGraph

/-- The graph joining every vertex to its parent. -/
def parentGraph {W : Type} (par : W → W) : SimpleGraph W :=
  SimpleGraph.fromRel fun u v => par u = v

theorem parentGraph_adj {W : Type} (par : W → W) (u v : W) :
    (parentGraph par).Adj u v ↔ u ≠ v ∧ (par u = v ∨ par v = u) := by
  simp [parentGraph, SimpleGraph.fromRel_adj]

theorem parentGraph_isTree {W : Type} [Finite W] (par : W → W) (rank : W → ℕ) (root : W)
    (hroot : par root = root) (hr : ∀ v, v ≠ root → rank (par v) < rank v) :
    (parentGraph par).IsTree := by
  classical
  have hne : ∀ v, v ≠ root → v ≠ par v := fun v hv h => by
    have := hr v hv; rw [← h] at this; exact lt_irrefl _ this
  have hreach : ∀ v, (parentGraph par).Reachable v root := by
    intro v
    induction h : rank v using Nat.strong_induction_on generalizing v with
    | _ n ih =>
      by_cases hv : v = root
      · subst hv; rfl
      · have hadj : (parentGraph par).Adj v (par v) :=
          (parentGraph_adj par _ _).2 ⟨hne v hv, Or.inl rfl⟩
        exact hadj.reachable.trans (ih _ (h ▸ hr v hv) _ rfl)
  have hconn : (parentGraph par).Connected :=
    { preconnected := fun u v => (hreach u).trans (hreach v).symm
      nonempty := ⟨root⟩ }
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  -- the edges are the pairs `s(v, par v)` for `v ≠ root`
  let f : {v : W // v ≠ root} → (parentGraph par).edgeSet := fun v =>
    ⟨s(v.1, par v.1), by
      rw [SimpleGraph.mem_edgeSet, parentGraph_adj]; exact ⟨hne v.1 v.2, Or.inl rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨v, hv⟩ ⟨w, hw⟩ h
      simp only [f, Subtype.mk.injEq, Sym2.eq_iff] at h
      rcases h with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h1
      · exfalso
        have a := hr v hv
        have b := hr w hw
        rw [h2] at a; rw [← h1] at b
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet, parentGraph_adj] at he
        rcases he with ⟨huv, h | h⟩
        · have hu : u ≠ root := fun hu => by
            subst hu; rw [hroot] at h; exact huv h
          exact ⟨⟨u, hu⟩, Subtype.ext (by subst h; rfl)⟩
        · have hv : v ≠ root := fun hv => by
            subst hv; rw [hroot] at h; exact huv h.symm
          exact ⟨⟨v, hv⟩, Subtype.ext (by subst h; exact Sym2.eq_swap)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  have := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  simp only [Fintype.card_unique]
  have : 0 < Fintype.card W := Fintype.card_pos_iff.2 ⟨root⟩
  omega

/-- In an acyclic graph, a path lies inside the support of any walk with the same ends. -/
theorem IsAcyclic.support_subset {W : Type} {G : SimpleGraph W} (hG : G.IsAcyclic) {u v : W}
    (p : G.Walk u v) (hp : p.IsPath) (w : G.Walk u v) : p.support ⊆ w.support := by
  classical
  have := (hG.subsingleton_path u v).elim ⟨p, hp⟩ ⟨w.bypass, w.bypass_isPath⟩
  have hpq : p = w.bypass := congrArg Subtype.val this
  rw [hpq]
  exact w.support_bypass_subset_support

end Proof
