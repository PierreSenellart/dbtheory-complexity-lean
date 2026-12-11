import Spec

/-!
# The gadget database of Proposition 7.12 (Fig. 16), abstractly

For a binary relation `E` on a type `A` (a directed graph), we glue one copy of
the completed gadget of Fig. 16 of the full version along every edge `(u, v)`
of `E`: the in-element is `t u`, the out-element is `t v`, and every node `u`
carries the endpoint fact `s u -a-> t u`. The internal elements of the copy for
`(u, v)` are `n k u v`, for the eleven kinds `k`.

The gadget (completed, for the edge `(u, v)`):

```
 s v -a-> t v -b-> 11 -c-> 9 -d-> 10
              6 -a-> 7 -b-> 8 -c-> 9
                           8 -e-> 4 -f-> 5
 s u -a-> t u -b-> 1 -c-> 2 -d-> 3
                   1 -e-> 4
```

Its matches for `abcd | bef` are five hyperedges

* `H1 = {a(s u, t u), b(t u, 1), c(1, 2), d(2, 3)}`
* `H2 = {b(t u, 1), e(1, 4), f(4, 5)}`
* `H3 = {b(7, 8), e(8, 4), f(4, 5)}`
* `H4 = {a(6, 7), b(7, 8), c(8, 9), d(9, 10)}`
* `H5 = {a(s v, t v), b(t v, 11), c(11, 9), d(9, 10)}`

which condense to the odd path
`a(s u,t u) – b(t u,1) – f(4,5) – b(7,8) – d(9,10) – a(s v,t v)`.

Instead of the general condensation machinery of the paper, we prove directly
(the same counting as Proposition 4.2 for `ℓ = 5`) that `E` has a vertex cover
of size `≤ k` iff the resilience of the glued database is `≤ k + 2 |E|`.
-/

namespace Proof

open Problem (Letter)

/-- The eleven internal elements of a copy of the gadget. -/
inductive IK
  | n1 | n2 | n3 | n4 | n5 | n6 | n7 | n8 | n9 | n10 | n11
  deriving DecidableEq

open IK in
instance : Finite IK :=
  Finite.of_surjective (![n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11] : Fin 11 → IK) (by
    intro k
    cases k
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩,
      ⟨8, rfl⟩, ⟨9, rfl⟩, ⟨10, rfl⟩])

/-- Nodes of the glued database. -/
inductive Node (A : Type)
  | s : A → Node A
  | t : A → Node A
  | n : IK → A → A → Node A

open IK Node

/-- Facts over gadget nodes. -/
abbrev GF (A : Type) := Node A × Letter × Node A

variable {A : Type}

/-- The facts of the glued database. -/
inductive GFact (E : A → A → Prop) : Node A → Letter → Node A → Prop
  | sa (u : A) : GFact E (s u) .a (t u)
  | tb1 {u v : A} : E u v → GFact E (t u) .b (n n1 u v)
  | c12 {u v : A} : E u v → GFact E (n n1 u v) .c (n n2 u v)
  | d23 {u v : A} : E u v → GFact E (n n2 u v) .d (n n3 u v)
  | e14 {u v : A} : E u v → GFact E (n n1 u v) .e (n n4 u v)
  | f45 {u v : A} : E u v → GFact E (n n4 u v) .f (n n5 u v)
  | a67 {u v : A} : E u v → GFact E (n n6 u v) .a (n n7 u v)
  | b78 {u v : A} : E u v → GFact E (n n7 u v) .b (n n8 u v)
  | e84 {u v : A} : E u v → GFact E (n n8 u v) .e (n n4 u v)
  | c89 {u v : A} : E u v → GFact E (n n8 u v) .c (n n9 u v)
  | d910 {u v : A} : E u v → GFact E (n n9 u v) .d (n n10 u v)
  | tb11 {u v : A} : E u v → GFact E (t v) .b (n n11 u v)
  | c119 {u v : A} : E u v → GFact E (n n11 u v) .c (n n9 u v)

/-- The set of facts of the glued database. -/
def gfacts (E : A → A → Prop) : Set (GF A) := {x | GFact E x.1 x.2.1 x.2.2}

/-- The edges of `E`, as a set of pairs. -/
def edges (E : A → A → Prop) : Set (A × A) := {p | E p.1 p.2}

theorem mem_gfacts {E : A → A → Prop} {p q : Node A} {x : Letter} :
    (p, x, q) ∈ gfacts E ↔ GFact E p x q := Iff.rfl

/-! ### From a vertex cover to a contingency set -/

section Forward

variable (E : A → A → Prop) (VC : Set A)

/-- The contingency set built from a vertex cover `VC`: the endpoint facts of
the nodes of `VC`, and for each edge `(u, v)`, the facts `f(4,5)` and `d(9,10)`
if `u ∈ VC`, the facts `b(t u,1)` and `b(7,8)` otherwise. -/
def coverSet : Set (GF A) :=
  ((fun u => (s u, Letter.a, t u)) '' VC) ∪
  ((fun p : A × A => (n n4 p.1 p.2, Letter.f, n n5 p.1 p.2)) '' (edges E ∩ {p | p.1 ∈ VC})) ∪
  ((fun p : A × A => (n n9 p.1 p.2, Letter.d, n n10 p.1 p.2)) '' (edges E ∩ {p | p.1 ∈ VC})) ∪
  ((fun p : A × A => (t p.1, Letter.b, n n1 p.1 p.2)) '' (edges E \ {p | p.1 ∈ VC})) ∪
  ((fun p : A × A => (n n7 p.1 p.2, Letter.b, n n8 p.1 p.2)) '' (edges E \ {p | p.1 ∈ VC}))

theorem coverSet_subset : coverSet E VC ⊆ gfacts E := by
  rintro x hx
  simp only [coverSet, Set.mem_union, Set.mem_image] at hx
  rcases hx with (((⟨u, -, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
  · exact GFact.sa u
  · exact GFact.f45 hp.1
  · exact GFact.d910 hp.1
  · exact GFact.tb1 hp.1
  · exact GFact.b78 hp.1

theorem coverSet_ncard [Finite A] :
    (coverSet E VC).ncard ≤ VC.ncard + 2 * (edges E).ncard := by
  have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (edges E) {p : A × A | p.1 ∈ VC}
  unfold coverSet
  refine (Set.ncard_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (Set.ncard_union_le _ _) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Set.ncard_union_le _ _) _) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Set.ncard_union_le _ _) _) _) _).trans ?_
  have i1 := Set.ncard_image_le (f := fun u => (s u, Letter.a, t u)) (s := VC) (Set.toFinite _)
  have i2 := Set.ncard_image_le
    (f := fun p : A × A => (n n4 p.1 p.2, Letter.f, n n5 p.1 p.2))
    (s := edges E ∩ {p | p.1 ∈ VC}) (Set.toFinite _)
  have i3 := Set.ncard_image_le
    (f := fun p : A × A => (n n9 p.1 p.2, Letter.d, n n10 p.1 p.2))
    (s := edges E ∩ {p | p.1 ∈ VC}) (Set.toFinite _)
  have i4 := Set.ncard_image_le
    (f := fun p : A × A => (t p.1, Letter.b, n n1 p.1 p.2))
    (s := edges E \ {p | p.1 ∈ VC}) (Set.toFinite _)
  have i5 := Set.ncard_image_le
    (f := fun p : A × A => (n n7 p.1 p.2, Letter.b, n n8 p.1 p.2))
    (s := edges E \ {p | p.1 ∈ VC}) (Set.toFinite _)
  omega

variable {E VC} in
theorem mem_coverSet_sa (u : A) : (s u, Letter.a, t u) ∈ coverSet E VC ↔ u ∈ VC := by
  simp [coverSet]

variable {E VC} in
theorem mem_coverSet_f45 (u v : A) :
    (n n4 u v, Letter.f, n n5 u v) ∈ coverSet E VC ↔ E u v ∧ u ∈ VC := by
  simp [coverSet, edges]

variable {E VC} in
theorem mem_coverSet_d910 (u v : A) :
    (n n9 u v, Letter.d, n n10 u v) ∈ coverSet E VC ↔ E u v ∧ u ∈ VC := by
  simp [coverSet, edges]

variable {E VC} in
theorem mem_coverSet_tb1 (u v : A) :
    (t u, Letter.b, n n1 u v) ∈ coverSet E VC ↔ E u v ∧ u ∉ VC := by
  simp [coverSet, edges]

variable {E VC} in
theorem mem_coverSet_b78 (u v : A) :
    (n n7 u v, Letter.b, n n8 u v) ∈ coverSet E VC ↔ E u v ∧ u ∉ VC := by
  simp [coverSet, edges]

theorem coverSet_noWalk (hVC : ∀ u v, E u v → u ∈ VC ∨ v ∈ VC) :
    ¬ Spec.HasLWalk (gfacts E \ coverSet E VC) := by
  rintro ⟨α, hα, v, hw⟩
  rcases hα with rfl | rfl
  · obtain ⟨v1, ⟨h1, n1⟩, v2, ⟨h2, n2⟩, v3, ⟨h3, n3⟩, v4, ⟨h4, n4⟩, -⟩ := hw
    rw [mem_gfacts] at h1 h2 h3 h4
    cases h1 <;> cases h2 <;> cases h3 <;> cases h4
    · rw [mem_coverSet_sa] at n1
      rw [mem_coverSet_tb1] at n2
      tauto
    · rw [mem_coverSet_sa] at n1
      rw [mem_coverSet_d910] at n4
      rename_i he _ _
      have := hVC _ _ he
      tauto
    · rw [mem_coverSet_b78] at n2
      rw [mem_coverSet_d910] at n4
      tauto
  · obtain ⟨v1, ⟨h1, n1⟩, v2, ⟨h2, n2⟩, v3, ⟨h3, n3⟩, -⟩ := hw
    rw [mem_gfacts] at h1 h2 h3
    cases h1 <;> cases h2 <;> cases h3
    · rw [mem_coverSet_tb1] at n1
      rw [mem_coverSet_f45] at n3
      tauto
    · rw [mem_coverSet_b78] at n1
      rw [mem_coverSet_f45] at n3
      tauto

end Forward

/-! ### From a contingency set to a vertex cover -/

section Backward

/-- An injective code of the nodes, to show that there are finitely many. -/
def nodeCode : Node A → Option (Option IK) × A × A
  | s u => (none, u, u)
  | t u => (some none, u, u)
  | n k u v => (some (some k), u, v)

theorem nodeCode_injective : Function.Injective (nodeCode (A := A)) := by
  rintro (u | u | ⟨k, u, v⟩) (u' | u' | ⟨k', u', v'⟩) h <;> simp_all [nodeCode]

instance [Finite A] : Finite (Node A) := Finite.of_injective _ nodeCode_injective

/-- The edge owning a fact: the edge indexing its target node, if internal. -/
def owner : GF A → Option (A × A)
  | (_, _, n _ u v) => some (u, v)
  | _ => none

/-- The internal facts of `H1`. -/
def P1 (u v : A) (x : GF A) : Prop :=
  x = (t u, .b, n n1 u v) ∨ x = (n n1 u v, .c, n n2 u v) ∨ x = (n n2 u v, .d, n n3 u v)

/-- The facts of `H2`. -/
def P2 (u v : A) (x : GF A) : Prop :=
  x = (t u, .b, n n1 u v) ∨ x = (n n1 u v, .e, n n4 u v) ∨ x = (n n4 u v, .f, n n5 u v)

/-- The facts of `H3`. -/
def P3 (u v : A) (x : GF A) : Prop :=
  x = (n n7 u v, .b, n n8 u v) ∨ x = (n n8 u v, .e, n n4 u v) ∨ x = (n n4 u v, .f, n n5 u v)

/-- The facts of `H4`. -/
def P4 (u v : A) (x : GF A) : Prop :=
  x = (n n6 u v, .a, n n7 u v) ∨ x = (n n7 u v, .b, n n8 u v) ∨
    x = (n n8 u v, .c, n n9 u v) ∨ x = (n n9 u v, .d, n n10 u v)

/-- The internal facts of `H5`. -/
def P5 (u v : A) (x : GF A) : Prop :=
  x = (t v, .b, n n11 u v) ∨ x = (n n11 u v, .c, n n9 u v) ∨ x = (n n9 u v, .d, n n10 u v)

variable {E : A → A → Prop} {C : Set (GF A)}

theorem l_abcd : [Letter.a, .b, .c, .d] ∈ Problem.L := Or.inl rfl
theorem l_bef : [Letter.b, .e, .f] ∈ Problem.L := Or.inr rfl

theorem hit1 (h : ¬ Spec.HasLWalk (gfacts E \ C)) {u v : A} (he : E u v)
    (ha : (s u, Letter.a, t u) ∉ C) : ∃ x ∈ C, P1 u v x := by
  by_contra hn
  push Not at hn
  exact h ⟨_, l_abcd, s u, t u, ⟨GFact.sa u, ha⟩, n n1 u v,
    ⟨GFact.tb1 he, fun hc => hn _ hc (Or.inl rfl)⟩, n n2 u v,
    ⟨GFact.c12 he, fun hc => hn _ hc (Or.inr (Or.inl rfl))⟩, n n3 u v,
    ⟨GFact.d23 he, fun hc => hn _ hc (Or.inr (Or.inr rfl))⟩, trivial⟩

theorem hit2 (h : ¬ Spec.HasLWalk (gfacts E \ C)) {u v : A} (he : E u v) :
    ∃ x ∈ C, P2 u v x := by
  by_contra hn
  push Not at hn
  exact h ⟨_, l_bef, t u, n n1 u v,
    ⟨GFact.tb1 he, fun hc => hn _ hc (Or.inl rfl)⟩, n n4 u v,
    ⟨GFact.e14 he, fun hc => hn _ hc (Or.inr (Or.inl rfl))⟩, n n5 u v,
    ⟨GFact.f45 he, fun hc => hn _ hc (Or.inr (Or.inr rfl))⟩, trivial⟩

theorem hit3 (h : ¬ Spec.HasLWalk (gfacts E \ C)) {u v : A} (he : E u v) :
    ∃ x ∈ C, P3 u v x := by
  by_contra hn
  push Not at hn
  exact h ⟨_, l_bef, n n7 u v, n n8 u v,
    ⟨GFact.b78 he, fun hc => hn _ hc (Or.inl rfl)⟩, n n4 u v,
    ⟨GFact.e84 he, fun hc => hn _ hc (Or.inr (Or.inl rfl))⟩, n n5 u v,
    ⟨GFact.f45 he, fun hc => hn _ hc (Or.inr (Or.inr rfl))⟩, trivial⟩

theorem hit4 (h : ¬ Spec.HasLWalk (gfacts E \ C)) {u v : A} (he : E u v) :
    ∃ x ∈ C, P4 u v x := by
  by_contra hn
  push Not at hn
  exact h ⟨_, l_abcd, n n6 u v, n n7 u v,
    ⟨GFact.a67 he, fun hc => hn _ hc (Or.inl rfl)⟩, n n8 u v,
    ⟨GFact.b78 he, fun hc => hn _ hc (Or.inr (Or.inl rfl))⟩, n n9 u v,
    ⟨GFact.c89 he, fun hc => hn _ hc (Or.inr (Or.inr (Or.inl rfl)))⟩, n n10 u v,
    ⟨GFact.d910 he, fun hc => hn _ hc (Or.inr (Or.inr (Or.inr rfl)))⟩, trivial⟩

theorem hit5 (h : ¬ Spec.HasLWalk (gfacts E \ C)) {u v : A} (he : E u v)
    (ha : (s v, Letter.a, t v) ∉ C) : ∃ x ∈ C, P5 u v x := by
  by_contra hn
  push Not at hn
  exact h ⟨_, l_abcd, s v, t v, ⟨GFact.sa v, ha⟩, n n11 u v,
    ⟨GFact.tb11 he, fun hc => hn _ hc (Or.inl rfl)⟩, n n9 u v,
    ⟨GFact.c119 he, fun hc => hn _ hc (Or.inr (Or.inl rfl))⟩, n n10 u v,
    ⟨GFact.d910 he, fun hc => hn _ hc (Or.inr (Or.inr rfl))⟩, trivial⟩

theorem owner_P1 {u v : A} {x : GF A} (h : P1 u v x) : owner x = some (u, v) := by
  rcases h with rfl | rfl | rfl <;> rfl
theorem owner_P2 {u v : A} {x : GF A} (h : P2 u v x) : owner x = some (u, v) := by
  rcases h with rfl | rfl | rfl <;> rfl
theorem owner_P3 {u v : A} {x : GF A} (h : P3 u v x) : owner x = some (u, v) := by
  rcases h with rfl | rfl | rfl <;> rfl
theorem owner_P4 {u v : A} {x : GF A} (h : P4 u v x) : owner x = some (u, v) := by
  rcases h with rfl | rfl | rfl | rfl <;> rfl
theorem owner_P5 {u v : A} {x : GF A} (h : P5 u v x) : owner x = some (u, v) := by
  rcases h with rfl | rfl | rfl <;> rfl

theorem disj13 {u v : A} {x : GF A} (h1 : P1 u v x) (h3 : P3 u v x) : False := by
  rcases h1 with rfl | rfl | rfl <;> rcases h3 with h | h | h <;> simp at h
theorem disj15 {u v : A} {x : GF A} (h1 : P1 u v x) (h5 : P5 u v x) : False := by
  rcases h1 with rfl | rfl | rfl <;> rcases h5 with h | h | h <;> simp at h
theorem disj35 {u v : A} {x : GF A} (h3 : P3 u v x) (h5 : P5 u v x) : False := by
  rcases h3 with rfl | rfl | rfl <;> rcases h5 with h | h | h <;> simp at h
theorem disj24 {u v : A} {x : GF A} (h2 : P2 u v x) (h4 : P4 u v x) : False := by
  rcases h2 with rfl | rfl | rfl <;> rcases h4 with h | h | h | h <;> simp at h

variable (C) in
/-- An edge whose two endpoint facts survive. -/
def Bad (u v : A) : Prop := (s u, Letter.a, t u) ∉ C ∧ (s v, Letter.a, t v) ∉ C

open Classical in
variable (C) in
/-- The hyperedge from which the `i`-th witness of the edge `(u, v)` is taken. -/
noncomputable def QQ (u v : A) (i : Fin 3) : GF A → Prop :=
  if Bad C u v then ![P1 u v, P3 u v, P5 u v] i else ![P2 u v, P4 u v, P2 u v] i

open Classical in
variable (C) in
/-- A fact of `C` satisfying `P`, if any (`d` otherwise). -/
noncomputable def pick (d : GF A) (P : GF A → Prop) : GF A :=
  if h : ∃ x, x ∈ C ∧ P x then Classical.choose h else d

theorem pick_spec (d : GF A) {P : GF A → Prop} (h : ∃ x ∈ C, P x) :
    pick C d P ∈ C ∧ P (pick C d P) := by
  have h' : ∃ x, x ∈ C ∧ P x := h
  simp only [pick, h', ↓reduceDIte]
  exact Classical.choose_spec h'

variable (C) in
/-- The injection into `C`. -/
noncomputable def psi : A ⊕ ((A × A) × Fin 3) → GF A
  | .inl u => (s u, Letter.a, t u)
  | .inr ((u, v), i) => pick C (s u, Letter.a, t u) (QQ C u v i)

variable (E C) in
/-- Its domain. -/
def Dom : Set (A ⊕ ((A × A) × Fin 3)) :=
  Sum.inl '' {u | (s u, Letter.a, t u) ∈ C} ∪
    Sum.inr '' (edges E ×ˢ {0, 1} ∪ {p | E p.1 p.2 ∧ Bad C p.1 p.2} ×ˢ {2})

theorem psi_inr_spec (h : ¬ Spec.HasLWalk (gfacts E \ C)) {u v : A} {i : Fin 3}
    (hp : ((u, v), i) ∈ edges E ×ˢ ({0, 1} : Set (Fin 3)) ∪
      {p : A × A | E p.1 p.2 ∧ Bad C p.1 p.2} ×ˢ ({2} : Set (Fin 3))) :
    psi C (.inr ((u, v), i)) ∈ C ∧ QQ C u v i (psi C (.inr ((u, v), i))) := by
  apply pick_spec
  simp only [Set.mem_union, Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, edges] at hp
  rcases hp with ⟨he, rfl | rfl⟩ | ⟨⟨he, hb⟩, rfl⟩
  · by_cases hb : Bad C u v
    · simpa [QQ, hb] using hit1 h he hb.1
    · simpa [QQ, hb] using hit2 h he
  · by_cases hb : Bad C u v
    · simpa [QQ, hb] using hit3 h he
    · simpa [QQ, hb] using hit4 h he
  · simpa [QQ, hb] using hit5 h he hb.2

theorem owner_QQ {u v : A} {i : Fin 3} {x : GF A} (h : QQ C u v i x) :
    owner x = some (u, v) := by
  unfold QQ at h
  split_ifs at h <;> fin_cases i
  · exact owner_P1 h
  · exact owner_P3 h
  · exact owner_P5 h
  · exact owner_P2 h
  · exact owner_P4 h
  · exact owner_P2 h

theorem psi_injOn (h : ¬ Spec.HasLWalk (gfacts E \ C)) : Set.InjOn (psi C) (Dom E C) := by
  rintro (u | ⟨⟨u, v⟩, i⟩) hx (u' | ⟨⟨u', v'⟩, i'⟩) hy heq
  · simp [psi] at heq
    rw [heq]
  · exfalso
    have hs := (psi_inr_spec h (by simpa [Dom] using hy)).2
    have ho := owner_QQ hs
    rw [← heq] at ho
    simp [psi, owner] at ho
  · exfalso
    have hs := (psi_inr_spec h (by simpa [Dom] using hx)).2
    have ho := owner_QQ hs
    rw [heq] at ho
    simp [psi, owner] at ho
  · have hs := psi_inr_spec h (by simpa [Dom] using hx)
    have hs' := psi_inr_spec h (by simpa [Dom] using hy)
    have ho := owner_QQ hs.2
    have ho' := owner_QQ hs'.2
    rw [heq, ho'] at ho
    simp only [Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    have hq := hs.2
    rw [heq] at hq
    have hq' := hs'.2
    by_contra hne
    simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hne
    have hx' : ((u', v'), i) ∈ edges E ×ˢ ({0, 1} : Set (Fin 3)) ∪
      {p : A × A | E p.1 p.2 ∧ Bad C p.1 p.2} ×ˢ ({2} : Set (Fin 3)) := by
      simpa [Dom] using hx
    have hy' : ((u', v'), i') ∈ edges E ×ˢ ({0, 1} : Set (Fin 3)) ∪
      {p : A × A | E p.1 p.2 ∧ Bad C p.1 p.2} ×ˢ ({2} : Set (Fin 3)) := by
      simpa [Dom] using hy
    unfold QQ at hq hq'
    by_cases hb : Bad C u' v'
    · simp only [hb, ite_true] at hq hq'
      fin_cases i <;> fin_cases i' <;> simp at hne hq hq'
      · exact disj13 hq hq'
      · exact disj15 hq hq'
      · exact disj13 hq' hq
      · exact disj35 hq hq'
      · exact disj15 hq' hq
      · exact disj35 hq' hq
    · simp only [hb, ite_false] at hq hq'
      simp only [Set.mem_union, Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_ofPred_eq] at hx' hy'
      fin_cases i <;> fin_cases i' <;> simp at hne hq hq' hx' hy' <;> try tauto
      · exact disj24 hq hq'
      · exact disj24 hq' hq

theorem psi_mem (h : ¬ Spec.HasLWalk (gfacts E \ C)) : ∀ x ∈ Dom E C, psi C x ∈ C := by
  rintro (u | ⟨⟨u, v⟩, i⟩) hx
  · simpa [Dom, psi] using hx
  · exact (psi_inr_spec h (by simpa [Dom] using hx)).1

theorem dom_ncard [Finite A] : (Dom E C).ncard =
    {u | (s u, Letter.a, t u) ∈ C}.ncard + (2 * (edges E).ncard +
      {p : A × A | E p.1 p.2 ∧ Bad C p.1 p.2}.ncard) := by
  unfold Dom
  rw [Set.ncard_union_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_union_eq, Set.ncard_prod,
    Set.ncard_prod, Set.ncard_pair (by decide), Set.ncard_singleton]
  · ring
  · rw [Set.disjoint_left]
    rintro ⟨p, i⟩ h1 h2
    simp only [Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1.2 with h | h <;> rw [h] at h2 <;> exact absurd h2.2 (by decide)
  · rw [Set.disjoint_left]
    rintro _ ⟨u, -, rfl⟩ ⟨p, -, hp⟩
    exact Sum.inr_ne_inl hp

theorem res_to_cover [Finite A] (h : ¬ Spec.HasLWalk (gfacts E \ C)) :
    ∃ VC : Set A, (∀ u v, E u v → u ∈ VC ∨ v ∈ VC) ∧
      VC.ncard + 2 * (edges E).ncard ≤ C.ncard := by
  refine ⟨{u | (s u, Letter.a, t u) ∈ C} ∪
    Prod.fst '' {p : A × A | E p.1 p.2 ∧ Bad C p.1 p.2}, ?_, ?_⟩
  · intro u v he
    by_cases hu : (s u, Letter.a, t u) ∈ C
    · exact Or.inl (Or.inl hu)
    by_cases hv : (s v, Letter.a, t v) ∈ C
    · exact Or.inr (Or.inl hv)
    exact Or.inl (Or.inr ⟨(u, v), ⟨he, hu, hv⟩, rfl⟩)
  · have h1 := Set.ncard_union_le {u | (s u, Letter.a, t u) ∈ C}
      (Prod.fst '' {p : A × A | E p.1 p.2 ∧ Bad C p.1 p.2})
    have h2 := Set.ncard_image_le (f := Prod.fst)
      (s := {p : A × A | E p.1 p.2 ∧ Bad C p.1 p.2}) (Set.toFinite _)
    have h3 := Set.ncard_le_ncard_of_injOn (psi C) (psi_mem h) (psi_injOn h) (Set.toFinite C)
    rw [dom_ncard] at h3
    omega

end Backward

end Proof
