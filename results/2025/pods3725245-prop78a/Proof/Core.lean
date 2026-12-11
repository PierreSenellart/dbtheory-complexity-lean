import Spec

/-!
# The combinatorial core of the reduction

The gadget of Figure 15 of the full version (proof of Proposition 7.12, i.e.
Proposition 7.8 of the published paper), glued along a directed graph as in
Definition 4.5, written as a database on the node type `Tag × A × A`.

* For a vertex `u` of the graph: the fact `(s,u,u) --a--> (t,u,u)`.
* For an edge `(x, y)` of the graph: a copy of the gadget, whose internal
  nodes are `(nᵢ, x, y)` (`i = 1, …, 11`), whose in-element is `(t,x,x)` and
  whose out-element is `(t,y,y)`.

The matches of `abcd | be | ef` on a copy of the completed gadget form, after
condensation, the odd path
`a_in – b(tin,1) – e(1,4) – f(4,5) – e(8,4) – b(7,8) – d(9,10) – a_out`
of length 7. We do not go through the condensed hypergraph: we enumerate the
walks (`sat_cases`) and count directly.
-/

open Spec Problem

namespace Proof

/-- The tags of the nodes: `s`, `t` for the two nodes of a vertex fact, and
the eleven internal nodes of the gadget. -/
inductive Tg
  | s | t | n1 | n2 | n3 | n4 | n5 | n6 | n7 | n8 | n9 | n10 | n11
  deriving DecidableEq

instance : Fintype Tg :=
  ⟨{.s, .t, .n1, .n2, .n3, .n4, .n5, .n6, .n7, .n8, .n9, .n10, .n11}, fun x => by
    cases x <;> simp⟩

instance : Nonempty Tg := ⟨.s⟩

/-- The shape of a fact, determined by its label and the tags of its two
nodes. -/
inductive Kind
  | none | vert | srcB | tgtB | inner

/-- The facts of the encoding, by label and tags. -/
def tmpl : Letter → Tg → Tg → Kind
  | .a, .s, .t => .vert
  | .b, .t, .n1 => .srcB
  | .c, .n1, .n2 => .inner
  | .d, .n2, .n3 => .inner
  | .e, .n1, .n4 => .inner
  | .f, .n4, .n5 => .inner
  | .a, .n6, .n7 => .inner
  | .b, .n7, .n8 => .inner
  | .e, .n8, .n4 => .inner
  | .c, .n8, .n9 => .inner
  | .d, .n9, .n10 => .inner
  | .b, .t, .n11 => .tgtB
  | .c, .n11, .n9 => .inner
  | _, _, _ => .none

variable {A : Type} (Ed : A → A → Prop)

/-- The condition on the coordinates of the two nodes of a fact of a given
shape. -/
def kindHolds : Kind → A → A → A → A → Prop
  | .none, _, _, _, _ => False
  | .vert, p0, p1, q0, q1 => p1 = p0 ∧ q0 = p0 ∧ q1 = p0
  | .srcB, p0, p1, q0, q1 => p1 = p0 ∧ q0 = p0 ∧ Ed q0 q1
  | .tgtB, p0, p1, q0, q1 => p1 = p0 ∧ q1 = p0 ∧ Ed q0 q1
  | .inner, p0, p1, q0, q1 => q0 = p0 ∧ q1 = p1 ∧ Ed p0 p1

/-- The nodes of the encoding. -/
abbrev Node (A : Type) : Type := Tg × A × A

/-- A fact of the encoding. -/
abbrev Fct (A : Type) : Type := Node A × Letter × Node A

/-- The database encoding the graph `Ed`. -/
def E : Set (Fct A) :=
  {x | kindHolds Ed (tmpl x.2.1 x.1.1 x.2.2.1) x.1.2.1 x.1.2.2 x.2.2.2.1 x.2.2.2.2}

/-! ### Named facts -/

/-- The vertex fact `s_u --a--> t_u`. -/
def vf (u : A) : Fct A := ((.s, u, u), .a, (.t, u, u))
/-- `t_x --b--> 1`. -/
def g1 (x y : A) : Fct A := ((.t, x, x), .b, (.n1, x, y))
/-- `1 --c--> 2`. -/
def g2 (x y : A) : Fct A := ((.n1, x, y), .c, (.n2, x, y))
/-- `2 --d--> 3`. -/
def g3 (x y : A) : Fct A := ((.n2, x, y), .d, (.n3, x, y))
/-- `1 --e--> 4`. -/
def g4 (x y : A) : Fct A := ((.n1, x, y), .e, (.n4, x, y))
/-- `4 --f--> 5`. -/
def g5 (x y : A) : Fct A := ((.n4, x, y), .f, (.n5, x, y))
/-- `6 --a--> 7`. -/
def g6 (x y : A) : Fct A := ((.n6, x, y), .a, (.n7, x, y))
/-- `7 --b--> 8`. -/
def g7 (x y : A) : Fct A := ((.n7, x, y), .b, (.n8, x, y))
/-- `8 --e--> 4`. -/
def g8 (x y : A) : Fct A := ((.n8, x, y), .e, (.n4, x, y))
/-- `8 --c--> 9`. -/
def g9 (x y : A) : Fct A := ((.n8, x, y), .c, (.n9, x, y))
/-- `9 --d--> 10`. -/
def g10 (x y : A) : Fct A := ((.n9, x, y), .d, (.n10, x, y))
/-- `t_y --b--> 11`. -/
def g11 (x y : A) : Fct A := ((.t, y, y), .b, (.n11, x, y))
/-- `11 --c--> 9`. -/
def g12 (x y : A) : Fct A := ((.n11, x, y), .c, (.n9, x, y))

theorem vf_mem (u : A) : vf u ∈ E Ed := by
  simp [vf, E, tmpl, kindHolds]

section Mem

variable {Ed} {x y : A} (h : Ed x y)
include h

theorem g1_mem : g1 x y ∈ E Ed := by simp [g1, E, tmpl, kindHolds, h]
theorem g2_mem : g2 x y ∈ E Ed := by simp [g2, E, tmpl, kindHolds, h]
theorem g3_mem : g3 x y ∈ E Ed := by simp [g3, E, tmpl, kindHolds, h]
theorem g4_mem : g4 x y ∈ E Ed := by simp [g4, E, tmpl, kindHolds, h]
theorem g5_mem : g5 x y ∈ E Ed := by simp [g5, E, tmpl, kindHolds, h]
theorem g6_mem : g6 x y ∈ E Ed := by simp [g6, E, tmpl, kindHolds, h]
theorem g7_mem : g7 x y ∈ E Ed := by simp [g7, E, tmpl, kindHolds, h]
theorem g8_mem : g8 x y ∈ E Ed := by simp [g8, E, tmpl, kindHolds, h]
theorem g9_mem : g9 x y ∈ E Ed := by simp [g9, E, tmpl, kindHolds, h]
theorem g10_mem : g10 x y ∈ E Ed := by simp [g10, E, tmpl, kindHolds, h]
theorem g11_mem : g11 x y ∈ E Ed := by simp [g11, E, tmpl, kindHolds, h]
theorem g12_mem : g12 x y ∈ E Ed := by simp [g12, E, tmpl, kindHolds, h]

end Mem

/-! ### The facts of each label -/

section Letters

variable {Ed}

theorem of_a {u v : Node A} (h : (u, Letter.a, v) ∈ E Ed) :
    (∃ w, u = (.s, w, w) ∧ v = (.t, w, w)) ∨
      (∃ x y, Ed x y ∧ u = (.n6, x, y) ∧ v = (.n7, x, y)) := by
  obtain ⟨tp, p0, p1⟩ := u
  obtain ⟨tq, q0, q1⟩ := v
  cases tp <;> cases tq <;> simp [E, tmpl, kindHolds] at h ⊢ <;> aesop

theorem of_b {u v : Node A} (h : (u, Letter.b, v) ∈ E Ed) :
    (∃ x y, Ed x y ∧ u = (.t, x, x) ∧ v = (.n1, x, y)) ∨
      (∃ x y, Ed x y ∧ u = (.t, y, y) ∧ v = (.n11, x, y)) ∨
      (∃ x y, Ed x y ∧ u = (.n7, x, y) ∧ v = (.n8, x, y)) := by
  obtain ⟨tp, p0, p1⟩ := u
  obtain ⟨tq, q0, q1⟩ := v
  cases tp <;> cases tq <;> simp [E, tmpl, kindHolds] at h ⊢ <;> aesop

theorem of_c {u v : Node A} (h : (u, Letter.c, v) ∈ E Ed) :
    (∃ x y, Ed x y ∧ u = (.n1, x, y) ∧ v = (.n2, x, y)) ∨
      (∃ x y, Ed x y ∧ u = (.n8, x, y) ∧ v = (.n9, x, y)) ∨
      (∃ x y, Ed x y ∧ u = (.n11, x, y) ∧ v = (.n9, x, y)) := by
  obtain ⟨tp, p0, p1⟩ := u
  obtain ⟨tq, q0, q1⟩ := v
  cases tp <;> cases tq <;> simp [E, tmpl, kindHolds] at h ⊢ <;> aesop

theorem of_d {u v : Node A} (h : (u, Letter.d, v) ∈ E Ed) :
    (∃ x y, Ed x y ∧ u = (.n2, x, y) ∧ v = (.n3, x, y)) ∨
      (∃ x y, Ed x y ∧ u = (.n9, x, y) ∧ v = (.n10, x, y)) := by
  obtain ⟨tp, p0, p1⟩ := u
  obtain ⟨tq, q0, q1⟩ := v
  cases tp <;> cases tq <;> simp [E, tmpl, kindHolds] at h ⊢ <;> aesop

theorem of_e {u v : Node A} (h : (u, Letter.e, v) ∈ E Ed) :
    (∃ x y, Ed x y ∧ u = (.n1, x, y) ∧ v = (.n4, x, y)) ∨
      (∃ x y, Ed x y ∧ u = (.n8, x, y) ∧ v = (.n4, x, y)) := by
  obtain ⟨tp, p0, p1⟩ := u
  obtain ⟨tq, q0, q1⟩ := v
  cases tp <;> cases tq <;> simp [E, tmpl, kindHolds] at h ⊢ <;> aesop

theorem of_f {u v : Node A} (h : (u, Letter.f, v) ∈ E Ed) :
    (∃ x y, Ed x y ∧ u = (.n4, x, y) ∧ v = (.n5, x, y)) := by
  obtain ⟨tp, p0, p1⟩ := u
  obtain ⟨tq, q0, q1⟩ := v
  cases tp <;> cases tq <;> simp [E, tmpl, kindHolds] at h ⊢; aesop

end Letters

/-! ### Walks -/

/-- The seven matches of the query on the copy of the completed gadget for
the edge `(x, y)`. -/
def Matches (F : Set (Fct A)) (x y : A) : Prop :=
  (vf x ∈ F ∧ g1 x y ∈ F ∧ g2 x y ∈ F ∧ g3 x y ∈ F) ∨
  (vf y ∈ F ∧ g11 x y ∈ F ∧ g12 x y ∈ F ∧ g10 x y ∈ F) ∨
  (g6 x y ∈ F ∧ g7 x y ∈ F ∧ g9 x y ∈ F ∧ g10 x y ∈ F) ∨
  (g1 x y ∈ F ∧ g4 x y ∈ F) ∨
  (g7 x y ∈ F ∧ g8 x y ∈ F) ∨
  (g4 x y ∈ F ∧ g5 x y ∈ F) ∨
  (g8 x y ∈ F ∧ g5 x y ∈ F)

/-- Every `L`-walk in a subset of the encoding contains one of the matches of
one copy of the gadget (Claim 4.6 and the enumeration of the walks of the
gadget). -/
theorem sat_cases {Ed} {F : Set (Fct A)} (hF : F ⊆ E Ed) (h : Sat F) :
    ∃ x y, Ed x y ∧ Matches F x y := by
  obtain ⟨α, hα, u, hw⟩ := h
  simp only [lang, List.mem_cons, List.not_mem_nil, or_false] at hα
  rcases hα with rfl | rfl | rfl
  · obtain ⟨v1, h1, v2, h2, v3, h3, v4, h4, -⟩ := hw
    rcases of_a (hF h1) with ⟨w, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩
    · rcases of_b (hF h2) with ⟨x, y, hxy, he, rfl⟩ | ⟨x, y, hxy, he, rfl⟩ |
          ⟨x, y, hxy, he, -⟩ <;> simp only [Prod.mk.injEq, reduceCtorEq, false_and,
            true_and, and_self] at he
      · subst he
        rcases of_c (hF h3) with ⟨x', y', -, he', rfl⟩ | ⟨x', y', -, he', -⟩ |
          ⟨x', y', -, he', -⟩ <;> simp only [Prod.mk.injEq, reduceCtorEq, false_and,
            true_and] at he'
        obtain ⟨rfl, rfl⟩ := he'
        rcases of_d (hF h4) with ⟨x'', y'', -, he'', rfl⟩ | ⟨x'', y'', -, he'', -⟩ <;>
          simp only [Prod.mk.injEq, reduceCtorEq, false_and, true_and] at he''
        obtain ⟨rfl, rfl⟩ := he''
        exact ⟨_, _, hxy, Or.inl ⟨h1, h2, h3, h4⟩⟩
      · subst he
        rcases of_c (hF h3) with ⟨x', y', -, he', -⟩ | ⟨x', y', -, he', -⟩ |
          ⟨x', y', -, he', rfl⟩ <;> simp only [Prod.mk.injEq, reduceCtorEq, false_and,
            true_and] at he'
        obtain ⟨rfl, rfl⟩ := he'
        rcases of_d (hF h4) with ⟨x'', y'', -, he'', -⟩ | ⟨x'', y'', -, he'', rfl⟩ <;>
          simp only [Prod.mk.injEq, reduceCtorEq, false_and, true_and] at he''
        obtain ⟨rfl, rfl⟩ := he''
        exact ⟨_, _, hxy, Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)⟩
    · rcases of_b (hF h2) with ⟨x', y', -, he, -⟩ | ⟨x', y', -, he, -⟩ |
          ⟨x', y', -, he, rfl⟩ <;> simp only [Prod.mk.injEq, reduceCtorEq, false_and,
            true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases of_c (hF h3) with ⟨x', y', -, he', -⟩ | ⟨x', y', -, he', rfl⟩ |
        ⟨x', y', -, he', -⟩ <;> simp only [Prod.mk.injEq, reduceCtorEq, false_and,
          true_and] at he'
      obtain ⟨rfl, rfl⟩ := he'
      rcases of_d (hF h4) with ⟨x'', y'', -, he'', -⟩ | ⟨x'', y'', -, he'', rfl⟩ <;>
        simp only [Prod.mk.injEq, reduceCtorEq, false_and, true_and] at he''
      obtain ⟨rfl, rfl⟩ := he''
      exact ⟨x, y, hxy, Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩))⟩
  · obtain ⟨v1, h1, v2, h2, -⟩ := hw
    rcases of_b (hF h1) with ⟨x, y, hxy, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩ |
        ⟨x, y, hxy, rfl, rfl⟩
    · rcases of_e (hF h2) with ⟨x', y', -, he, rfl⟩ | ⟨x', y', -, he, -⟩ <;>
        simp only [Prod.mk.injEq, reduceCtorEq, false_and, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨x, y, hxy, Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))⟩
    · rcases of_e (hF h2) with ⟨x', y', -, he, -⟩ | ⟨x', y', -, he, -⟩ <;>
        simp only [Prod.mk.injEq, reduceCtorEq, false_and] at he
    · rcases of_e (hF h2) with ⟨x', y', -, he, -⟩ | ⟨x', y', -, he, rfl⟩ <;>
        simp only [Prod.mk.injEq, reduceCtorEq, false_and, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨x, y, hxy, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))⟩
  · obtain ⟨v1, h1, v2, h2, -⟩ := hw
    rcases of_e (hF h1) with ⟨x, y, hxy, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩
    · obtain ⟨x', y', -, he, rfl⟩ := of_f (hF h2)
      simp only [Prod.mk.injEq, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨x, y, hxy, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))))⟩
    · obtain ⟨x', y', -, he, rfl⟩ := of_f (hF h2)
      simp only [Prod.mk.injEq, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨x, y, hxy, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))))⟩

/-- Each match is an `L`-walk: a set of facts containing a match satisfies the
query. -/
theorem sat_of_matches {F : Set (Fct A)} {x y : A} (h : Matches F x y) : Sat F := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨[.a, .b, .c, .d], by simp [lang], _, _, h1, _, h2, _, h3, _, h4, trivial⟩
  · exact ⟨[.a, .b, .c, .d], by simp [lang], _, _, h1, _, h2, _, h3, _, h4, trivial⟩
  · exact ⟨[.a, .b, .c, .d], by simp [lang], _, _, h1, _, h2, _, h3, _, h4, trivial⟩
  · exact ⟨[.b, .e], by simp [lang], _, _, h1, _, h2, trivial⟩
  · exact ⟨[.b, .e], by simp [lang], _, _, h1, _, h2, trivial⟩
  · exact ⟨[.e, .f], by simp [lang], _, _, h1, _, h2, trivial⟩
  · exact ⟨[.e, .f], by simp [lang], _, _, h1, _, h2, trivial⟩

end Proof
