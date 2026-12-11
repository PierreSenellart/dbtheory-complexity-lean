import Spec

/-!
# The combinatorial core of Proposition 4.1

The database `Ξ` of the paper, built from a directed graph `Adj` on a type `V`
(every ordered pair `(u, v)` with `u ≠ v` and `Adj u v` is an edge `e`, so an
undirected edge given in both directions simply gets two gadgets):

* for each vertex `u`, the endpoint fact `s_u → t_u`;
* for each edge `e = (u, v)`, the facts `t_u → t_{e,1}`, `t_{e,1} → t_{e,2}`,
  `t_{e,2} → t_{e,3}` and `t_v → t_{e,2}`.

We show that the facts can be cut, leaving no walk of length 2, with at most
`k + 2 m` removals (`m` the number of edges) iff the graph has a vertex cover
of size at most `k`. This is the content of the paper's proof (the graph of
`aa`-matches of `Ξ` is the 5-subdivision of the graph, Proposition 4.2); the
two directions below are the two directions of Proposition 4.2 specialised to
the gadget, phrased directly on cuts.
-/

namespace Proof

/-- The nodes of the gadget database `Ξ`. -/
inductive GN (V : Type) where
  | s (a : V)
  | t (a : V)
  | n1 (a b : V)
  | n2 (a b : V)
  | n3 (a b : V)
  deriving DecidableEq

variable {V : Type} (Adj : V → V → Prop)

/-- An edge of the source graph: an ordered pair of distinct adjacent
vertices. -/
def IsE (a b : V) : Prop := a ≠ b ∧ Adj a b

/-- The facts of the gadget database `Ξ`. -/
inductive GE : GN V → GN V → Prop
  | st (a : V) : GE (.s a) (.t a)
  | t1 (u v : V) : IsE Adj u v → GE (.t u) (.n1 u v)
  | t2 (u v : V) : IsE Adj u v → GE (.t v) (.n2 u v)
  | m12 (u v : V) : IsE Adj u v → GE (.n1 u v) (.n2 u v)
  | m23 (u v : V) : IsE Adj u v → GE (.n2 u v) (.n3 u v)

/-- The set of edges of the source graph. -/
def ESet : Set (V × V) := {p | IsE Adj p.1 p.2}

open Classical in
/-- **Vertex cover to cut.** -/
theorem cut_of_cover [Finite V] (Mk : V → Prop) (C : V → Prop)
    (hC : ∀ x y, x ≠ y → Adj x y → C x ∨ C y) (hcard : {x | C x}.ncard ≤ {x | Mk x}.ncard) :
    Spec.CutWithin (GE Adj) ({x | Mk x}.ncard + 2 * (ESet Adj).ncard) := by
  let F1 : V → GN V × GN V := fun a => (.s a, .t a)
  let c1 : V × V → GN V × GN V := fun p =>
    if C p.1 then (.n1 p.1 p.2, .n2 p.1 p.2) else (.t p.1, .n1 p.1 p.2)
  let c2 : V × V → GN V × GN V := fun p =>
    if C p.1 then (.t p.2, .n2 p.1 p.2) else (.n2 p.1 p.2, .n3 p.1 p.2)
  let X : Set (GN V × GN V) := F1 '' {a | C a} ∪ c1 '' ESet Adj ∪ c2 '' ESet Adj
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · exact (((Set.toFinite _).image _).union ((Set.toFinite _).image _)).union
      ((Set.toFinite _).image _)
  · rintro p ((⟨a, -, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩)
    · exact GE.st a
    · simp only [c1]
      split_ifs
      · exact GE.m12 _ _ he
      · exact GE.t1 _ _ he
    · simp only [c2]
      split_ifs
      · exact GE.t2 _ _ he
      · exact GE.m23 _ _ he
  · intro x y z hxy hyz
    cases hxy with
    | st a =>
      by_cases ha : C a
      · exact Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩))
      · cases hyz with
        | t1 _ v he =>
          refine Or.inr (Or.inl (Or.inr ⟨(a, v), he, ?_⟩))
          simp [c1, ha]
        | t2 u _ he =>
          have hu : C u := (hC u a he.1 he.2).resolve_right ha
          refine Or.inr (Or.inr ⟨(u, a), he, ?_⟩)
          simp [c2, hu]
    | t1 u v he =>
      cases hyz with
      | m12 _ _ _ =>
        by_cases hu : C u
        · refine Or.inr (Or.inl (Or.inr ⟨(u, v), he, ?_⟩))
          simp [c1, hu]
        · refine Or.inl (Or.inl (Or.inr ⟨(u, v), he, ?_⟩))
          simp [c1, hu]
    | t2 u v he =>
      cases hyz with
      | m23 _ _ _ =>
        by_cases hu : C u
        · refine Or.inl (Or.inr ⟨(u, v), he, ?_⟩)
          simp [c2, hu]
        · refine Or.inr (Or.inr ⟨(u, v), he, ?_⟩)
          simp [c2, hu]
    | m12 u v he =>
      cases hyz with
      | m23 _ _ _ =>
        by_cases hu : C u
        · refine Or.inl (Or.inl (Or.inr ⟨(u, v), he, ?_⟩))
          simp [c1, hu]
        · refine Or.inr (Or.inr ⟨(u, v), he, ?_⟩)
          simp [c2, hu]
    | m23 u v he => cases hyz
  · have h1 := Set.ncard_union_le (F1 '' {a | C a} ∪ c1 '' ESet Adj) (c2 '' ESet Adj)
    have h2 := Set.ncard_union_le (F1 '' {a | C a}) (c1 '' ESet Adj)
    have h3 := Set.ncard_image_le (f := F1) (s := {a | C a}) (Set.toFinite _)
    have h4 := Set.ncard_image_le (f := c1) (s := ESet Adj) (Set.toFinite _)
    have h5 := Set.ncard_image_le (f := c2) (s := ESet Adj) (Set.toFinite _)
    change (F1 '' {a | C a} ∪ c1 '' ESet Adj ∪ c2 '' ESet Adj).ncard ≤ _
    omega

open Classical in
/-- **Cut to vertex cover.** -/
theorem cover_of_cut [Finite V] (Mk : V → Prop)
    (h : Spec.CutWithin (GE Adj) ({x | Mk x}.ncard + 2 * (ESet Adj).ncard)) :
    ∃ C : V → Prop, (∀ x y, x ≠ y → Adj x y → C x ∨ C y) ∧
      {x | C x}.ncard ≤ {x | Mk x}.ncard := by
  obtain ⟨X, hfin, -, hcov, hcard⟩ := h
  let Fx : Set V := {a | ((GN.s a, GN.t a) : GN V × GN V) ∈ X}
  let Ebad : Set (V × V) := {p | IsE Adj p.1 p.2 ∧ p.1 ∉ Fx ∧ p.2 ∉ Fx}
  refine ⟨fun a => a ∈ Fx ∪ Prod.fst '' Ebad, ?_, ?_⟩
  · intro x y hxy hadj
    by_cases hx : x ∈ Fx
    · exact Or.inl (Or.inl hx)
    by_cases hy : y ∈ Fx
    · exact Or.inr (Or.inl hy)
    exact Or.inl (Or.inr ⟨(x, y), ⟨⟨hxy, hadj⟩, hx, hy⟩, rfl⟩)
  -- the counting injection
  let φ1 : V × V → GN V × GN V := fun p =>
    if (GN.t p.1, GN.n1 p.1 p.2) ∈ X then (GN.t p.1, GN.n1 p.1 p.2)
    else (GN.n1 p.1 p.2, GN.n2 p.1 p.2)
  let φ2 : V × V → GN V × GN V := fun p =>
    if (GN.t p.2, GN.n2 p.1 p.2) ∈ X then (GN.t p.2, GN.n2 p.1 p.2)
    else (GN.n2 p.1 p.2, GN.n3 p.1 p.2)
  let φ3 : V × V → GN V × GN V := fun p =>
    if (GN.n1 p.1 p.2, GN.n2 p.1 p.2) ∈ X then (GN.n1 p.1 p.2, GN.n2 p.1 p.2)
    else (GN.n2 p.1 p.2, GN.n3 p.1 p.2)
  have hbad1 : ∀ p ∈ Ebad, (GN.t p.1, GN.n1 p.1 p.2) ∈ X := fun p hp =>
    (hcov _ _ _ (GE.st p.1) (GE.t1 _ _ hp.1)).resolve_left hp.2.1
  have hbad2 : ∀ p ∈ Ebad, (GN.t p.2, GN.n2 p.1 p.2) ∈ X := fun p hp =>
    (hcov _ _ _ (GE.st p.2) (GE.t2 _ _ hp.1)).resolve_left hp.2.2
  let ψ : (↥Fx ⊕ (↥(ESet Adj) ⊕ (↥(ESet Adj) ⊕ ↥Ebad))) → ↥X :=
    Sum.elim (fun a => ⟨(GN.s a.1, GN.t a.1), a.2⟩)
      (Sum.elim
        (fun p => ⟨φ1 p.1, by
          simp only [φ1]
          split_ifs with h1
          · exact h1
          · exact (hcov _ _ _ (GE.t1 _ _ p.2) (GE.m12 _ _ p.2)).resolve_left h1⟩)
        (Sum.elim
          (fun p => ⟨φ2 p.1, by
            simp only [φ2]
            split_ifs with h1
            · exact h1
            · exact (hcov _ _ _ (GE.t2 _ _ p.2) (GE.m23 _ _ p.2)).resolve_left h1⟩)
          (fun p => ⟨φ3 p.1, by
            simp only [φ3]
            split_ifs with h1
            · exact h1
            · exact (hcov _ _ _ (GE.m12 _ _ p.2.1) (GE.m23 _ _ p.2.1)).resolve_left h1⟩)))
  have hψ : Function.Injective ψ := by
    rintro (⟨a, ha⟩ | ⟨⟨u, v⟩, he⟩ | ⟨⟨u, v⟩, he⟩ | ⟨⟨u, v⟩, he⟩)
      (⟨a', ha'⟩ | ⟨⟨u', v'⟩, he'⟩ | ⟨⟨u', v'⟩, he'⟩ | ⟨⟨u', v'⟩, he'⟩) hEq <;>
      have hEq' := congrArg Subtype.val hEq <;>
      simp only [ψ, φ1, φ2, φ3, Sum.elim_inl, Sum.elim_inr] at hEq' <;>
      (try split_ifs at hEq') <;>
      simp_all
    all_goals
      obtain ⟨rfl, rfl⟩ := hEq'
      have h1 := hbad1 _ _ he
      have h2 := hbad2 _ _ he
      simp_all
  have : Finite ↥X := hfin.to_subtype
  have hle : Nat.card (↥Fx ⊕ (↥(ESet Adj) ⊕ (↥(ESet Adj) ⊕ ↥Ebad))) ≤ Nat.card ↥X :=
    Nat.card_le_card_of_injective ψ hψ
  rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hle
  have h1 := Set.ncard_union_le Fx (Prod.fst '' Ebad)
  have h2 := Set.ncard_image_le (f := Prod.fst) (s := Ebad) (Set.toFinite _)
  change (Fx ∪ Prod.fst '' Ebad).ncard ≤ _
  omega

/-- **The core equivalence**: the gadget database has a cut of at most
`k + 2m` facts iff the graph has a vertex cover of at most `k` vertices,
`k` being the number of marked vertices. -/
theorem cut_iff_cover [Finite V] (Mk : V → Prop) :
    Spec.CutWithin (GE Adj) ({x | Mk x}.ncard + 2 * (ESet Adj).ncard) ↔
      ∃ C : V → Prop, (∀ x y, x ≠ y → Adj x y → C x ∨ C y) ∧
        {x | C x}.ncard ≤ {x | Mk x}.ncard :=
  ⟨cover_of_cut Adj Mk, fun ⟨C, hC, hcard⟩ => cut_of_cover Adj Mk C hC hcard⟩

end Proof
