import Problem

/-!
# Trees given by a parent function, and join trees built from them

A graph on a finite type whose edges are `{v, parent v}` for `v ≠ root`, where `parent`
decreases a rank, is a tree. If, for every variable `v`, the atoms containing `v` are a
"center" atom and children of it, this tree is a join tree.
-/

namespace Proof

set_option linter.unusedSectionVars false

open SimpleGraph

section ParentTree

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The graph whose edges are `{v, p v}` for `v ≠ r`. -/
def parentGraph (r : V) (p : V → V) (rank : V → ℕ) (hrank : ∀ v, v ≠ r → rank (p v) < rank v) :
    SimpleGraph V where
  Adj u v := (u ≠ r ∧ p u = v) ∨ (v ≠ r ∧ p v = u)
  symm := ⟨fun u v h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨hu, hpu⟩ | ⟨hu, hpu⟩ <;>
    · have := hrank u hu
      rw [hpu] at this
      exact lt_irrefl _ this⟩

variable (r : V) (p : V → V) (rank : V → ℕ) (hrank : ∀ v, v ≠ r → rank (p v) < rank v)

theorem parentGraph_adj_parent {v : V} (hv : v ≠ r) : (parentGraph r p rank hrank).Adj v (p v) :=
  Or.inl ⟨hv, rfl⟩

theorem parentGraph_reachable_root (v : V) : (parentGraph r p rank hrank).Reachable v r := by
  induction h : rank v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    by_cases hv : v = r
    · subst hv; rfl
    · exact (parentGraph_adj_parent r p rank hrank hv).reachable.trans
        (ih _ (h ▸ hrank v hv) _ rfl)

theorem parentGraph_isTree : (parentGraph r p rank hrank).IsTree := by
  classical
  set G := parentGraph r p rank hrank
  have hconn : G.Connected := by
    have : Nonempty V := ⟨r⟩
    exact Connected.mk fun u v =>
      (parentGraph_reachable_root r p rank hrank u).trans
        (parentGraph_reachable_root r p rank hrank v).symm
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  -- edges are in bijection with the non-root vertices
  let φ : {v : V // v ≠ r} → G.edgeSet := fun v =>
    ⟨s(v.1, p v.1), parentGraph_adj_parent r p rank hrank v.2⟩
  have hφ : Function.Bijective φ := by
    constructor
    · rintro ⟨u, hu⟩ ⟨v, hv⟩ h
      have h' := congrArg Subtype.val h
      simp only [φ, Sym2.eq_iff] at h'
      rcases h' with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h1
      · exfalso
        have a := hrank u hu
        have b := hrank v hv
        rw [h2] at a
        rw [← h1] at b
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rcases he with ⟨hu, hpu⟩ | ⟨hv, hpv⟩
        · exact ⟨⟨u, hu⟩, by simp [φ, hpu]⟩
        · exact ⟨⟨v, hv⟩, by simp [φ, hpv, Sym2.eq_swap]⟩
  rw [← Nat.card_eq_of_bijective φ hφ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h1 : Fintype.card {v : V // v ≠ r} = Fintype.card V - Fintype.card {v : V // v = r} :=
    Fintype.card_subtype_compl _
  rw [h1, Fintype.card_subtype_eq]
  have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  omega

end ParentTree

open Problem

/-- **Acyclicity from a parent function.** If the atoms of `q` carry a parent function (into the
atoms of `q`) that decreases a rank away from a root atom, and the atoms containing each
variable `v` are a center atom `center v` (containing `v`) and children of it, then `q` is
acyclic. -/
theorem isAcyclic_of_parent (q : CQ) (root : Atom) (hroot : root ∈ q.atoms)
    (par : Atom → Atom) (rank : Atom → ℕ) (center : ℕ → Atom)
    (hpar : ∀ a ∈ q.atoms, par a ∈ q.atoms)
    (hrank : ∀ a ∈ q.atoms, a ≠ root → rank (par a) < rank a)
    (hcenter : ∀ a ∈ q.atoms, ∀ v ∈ a.vars, a = center v ∨ (a ≠ root ∧ par a = center v))
    (hcv : ∀ a ∈ q.atoms, ∀ v ∈ a.vars, v ∈ (center v).vars) :
    IsAcyclic q := by
  classical
  let r : AtomVertex q := ⟨root, hroot⟩
  let p : AtomVertex q → AtomVertex q := fun a => ⟨par a.1, hpar a.1 a.2⟩
  let rk : AtomVertex q → ℕ := fun a => rank a.1
  have hrk : ∀ v, v ≠ r → rk (p v) < rk v := fun v hv =>
    hrank v.1 v.2 (fun h => hv (Subtype.ext h))
  let T := parentGraph r p rk hrk
  have hT : T.IsTree := parentGraph_isTree r p rk hrk
  refine ⟨T, hT, ?_⟩
  intro α α' β path hpath hβ v hv
  rw [Finset.mem_inter] at hv
  obtain ⟨hvα, hvα'⟩ := hv
  have hcq : center v ∈ q.atoms := by
    rcases hcenter α.1 α.2 v hvα with h | ⟨-, h⟩
    · exact h ▸ α.2
    · exact h ▸ hpar α.1 α.2
  let c : AtomVertex q := ⟨center v, hcq⟩
  have hvc : v ∈ c.1.vars := hcv α.1 α.2 v hvα
  -- a walk from any atom containing `v` to the center, staying among atoms containing `v`
  have toC : ∀ a : AtomVertex q, v ∈ a.1.vars →
      ∃ w : T.Walk a c, ∀ x ∈ w.support, v ∈ x.1.vars := by
    intro a ha
    rcases hcenter a.1 a.2 v ha with h | ⟨hne, h⟩
    · have : a = c := Subtype.ext h
      subst this
      exact ⟨Walk.nil, by simp [ha]⟩
    · have hadj : T.Adj a c := Or.inl ⟨fun e => hne (congrArg Subtype.val e), Subtype.ext h⟩
      refine ⟨Walk.cons hadj Walk.nil, ?_⟩
      intro x hx
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hvc
  obtain ⟨w1, hw1⟩ := toC α hvα
  obtain ⟨w2, hw2⟩ := toC α' hvα'
  let w := w1.append w2.reverse
  have hw : ∀ x ∈ w.support, v ∈ x.1.vars := by
    intro x hx
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hx
    rcases hx with hx | hx
    · exact hw1 x hx
    · exact hw2 x hx
  have huniq := (hT.isAcyclic.subsingleton_path _ _).elim ⟨path, hpath⟩ ⟨w.bypass, w.bypass_isPath⟩
  have hpe : path = w.bypass := congrArg Subtype.val huniq
  rw [hpe] at hβ
  exact hw β (w.support_bypass_subset_support hβ)

end Proof
