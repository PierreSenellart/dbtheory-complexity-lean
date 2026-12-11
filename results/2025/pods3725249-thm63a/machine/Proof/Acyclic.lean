import Proof.Defs

/-!
# Acyclicity of `q_G`

A general criterion: if every vertex other than a root has a parent of smaller rank, the
parent edges form a tree; if moreover, for every variable `x`, the vertices containing `x` are
closed under taking parents except at one top vertex, then this tree is a join tree
(`isJoinTree_of_parent`). The join tree of `q_G` is the chain
`E_0(x, y_0) — E_1(x, y_1) — ⋯ — E_{n-1}(x, y_{n-1})` with every loop atom `E_k(y_i, y_i)`
hanging below `E_i(x, y_i)`.
-/

namespace Proof

open Problem SimpleGraph

section Parent

variable {V : Type} [Fintype V] [DecidableEq V] (root : V) (par : V → V) (rk : V → ℕ)

/-- The graph of the parent edges. -/
def parentGraph : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u ≠ root ∧ par u = v) ∨ (v ≠ root ∧ par v = u))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {root par rk}

omit [Fintype V] [DecidableEq V] in
theorem parentGraph_adj_par (hpar : ∀ v, v ≠ root → rk (par v) < rk v) {v : V}
    (hv : v ≠ root) : (parentGraph root par).Adj v (par v) := by
  refine ⟨fun h => ?_, Or.inl ⟨hv, rfl⟩⟩
  have := hpar v hv
  rw [← h] at this
  exact lt_irrefl _ this

omit [Fintype V] in
theorem parentGraph_reachable (hpar : ∀ v, v ≠ root → rk (par v) < rk v) (v : V) :
    (parentGraph root par).Reachable v root := by
  induction h : rk v using Nat.strong_induction_on generalizing v with
  | _ m ih =>
    by_cases hv : v = root
    · subst hv; rfl
    · exact (parentGraph_adj_par hpar hv).reachable.trans
        (ih _ (h ▸ hpar v hv) _ rfl)

theorem parentGraph_isTree (hpar : ∀ v, v ≠ root → rk (par v) < rk v) :
    (parentGraph root par).IsTree := by
  classical
  have hconn : (parentGraph root par).Connected :=
    { preconnected := fun u v => (parentGraph_reachable hpar u).trans
        (parentGraph_reachable hpar v).symm
      nonempty := ⟨root⟩ }
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  let φ : {v : V // v ≠ root} → (parentGraph root par).edgeSet := fun v =>
    ⟨s(v.1, par v.1), (mem_edgeSet _).2 (parentGraph_adj_par hpar v.2)⟩
  have hφ : Function.Bijective φ := by
    constructor
    · rintro ⟨v, hv⟩ ⟨w, hw⟩ h
      simp only [φ, Subtype.mk.injEq, Sym2.eq_iff] at h
      rcases h with ⟨h, -⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h
      · exfalso
        have a := hpar v hv
        have b := hpar w hw
        rw [h2] at a
        rw [← h1] at b
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rcases (mem_edgeSet _).1 he with ⟨_, ⟨hu, rfl⟩ | ⟨hv, rfl⟩⟩
        · exact ⟨⟨u, hu⟩, rfl⟩
        · exact ⟨⟨v, hv⟩, Subtype.ext Sym2.eq_swap⟩
  rw [← Nat.card_eq_of_bijective φ hφ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨root⟩
  omega

omit [Fintype V] in
/-- A walk up the parent edges inside the vertices containing `x`. -/
theorem exists_walk_up (hpar : ∀ v, v ≠ root → rk (par v) < rk v) (P : V → Prop) (t : V)
    (hP : ∀ v, P v → v ≠ t → v ≠ root ∧ P (par v)) (v : V) (hv : P v) :
    ∃ w : (parentGraph root par).Walk v t, ∀ u ∈ w.support, P u := by
  induction h : rk v using Nat.strong_induction_on generalizing v with
  | _ m ih =>
    by_cases hvt : v = t
    · subst hvt
      exact ⟨Walk.nil, fun u hu => by
        simp only [Walk.support_nil, List.mem_singleton] at hu
        exact hu ▸ hv⟩
    · obtain ⟨hroot, hpv⟩ := hP v hv hvt
      obtain ⟨w, hw⟩ := ih _ (h ▸ hpar v hroot) (par v) hpv rfl
      refine ⟨Walk.cons (parentGraph_adj_par hpar hroot) w, fun u hu => ?_⟩
      rw [Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact hv
      · exact hw u hu

theorem joinTree_prop (hpar : ∀ v, v ≠ root → rk (par v) < rk v) (L : V → Finset ℕ)
    (hL : ∀ x, ∃ t, ∀ v, x ∈ L v → v ≠ t → v ≠ root ∧ x ∈ L (par v))
    (α α' β : V) (p : (parentGraph root par).Walk α α') (hp : p.IsPath)
    (hβ : β ∈ p.support) : L α ∩ L α' ⊆ L β := by
  intro x hx
  rw [Finset.mem_inter] at hx
  obtain ⟨t, ht⟩ := hL x
  obtain ⟨w₁, hw₁⟩ := exists_walk_up hpar (fun v => x ∈ L v) t ht α hx.1
  obtain ⟨w₂, hw₂⟩ := exists_walk_up hpar (fun v => x ∈ L v) t ht α' hx.2
  let w := w₁.append w₂.reverse
  have hw : ∀ u ∈ w.support, x ∈ L u := by
    intro u hu
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hu
    rcases hu with hu | hu
    · exact hw₁ u hu
    · exact hw₂ u hu
  have huniq := ((parentGraph_isTree hpar).isAcyclic.subsingleton_path α α').elim
    ⟨p, hp⟩ ⟨w.bypass, w.bypass_isPath⟩
  have hpw : p = w.bypass := congrArg Subtype.val huniq
  rw [hpw] at hβ
  exact hw β (w.support_bypass_subset_support hβ)

/-- **Join trees from parent functions.** -/
theorem isJoinTree_of_parent (A : Finset Atom) (root : A) (par : A → A) (rk : A → ℕ)
    (hpar : ∀ v, v ≠ root → rk (par v) < rk v)
    (hL : ∀ x, ∃ t, ∀ v : A, x ∈ atomVars v.1 → v ≠ t → v ≠ root ∧ x ∈ atomVars (par v).1) :
    IsJoinTree A (parentGraph root par) :=
  ⟨parentGraph_isTree hpar, fun α α' β p hp hβ =>
    joinTree_prop hpar (fun v => atomVars v.1) hL α α' β p hp hβ⟩

end Parent

end Proof
