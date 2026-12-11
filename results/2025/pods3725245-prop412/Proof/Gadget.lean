import Spec

/-!
# The gadget of Proposition 4.12 and the encoded database

Node tags, the paper's gadget for `axb|cxd` (full version, Figure 4a), and the
database encoding a directed graph: one fact `a(s_v, t_v)` per vertex and one
copy of the gadget per edge.
-/

namespace PropProof

open Problem (Letter)

/-- Node tags: `s`, `t` (vertex nodes) and `n1, …, n16` (gadget nodes). -/
inductive Tag
  | s | t | n1 | n2 | n3 | n4 | n5 | n6 | n7 | n8 | n9 | n10 | n11 | n12 | n13 | n14
  | n15 | n16
  deriving DecidableEq

instance : Fintype Tag :=
  ⟨{.s, .t, .n1, .n2, .n3, .n4, .n5, .n6, .n7, .n8, .n9, .n10, .n11, .n12, .n13, .n14,
    .n15, .n16}, fun x => by cases x <;> simp⟩

instance : Nonempty Tag := ⟨Tag.s⟩

/-- The internal facts of the gadget (both endpoints are gadget nodes). -/
def gEdge : Tag → Letter → Tag → Bool
  | .n1, .b, .n2 => true
  | .n1, .d, .n3 => true
  | .n4, .x, .n1 => true
  | .n5, .a, .n4 => true
  | .n6, .c, .n4 => true
  | .n7, .x, .n1 => true
  | .n8, .c, .n7 => true
  | .n7, .x, .n9 => true
  | .n9, .b, .n11 => true
  | .n9, .d, .n10 => true
  | .n12, .x, .n9 => true
  | .n13, .a, .n12 => true
  | .n14, .c, .n12 => true
  | .n12, .x, .n15 => true
  | .n15, .b, .n16 => true
  | _, _, _ => false

/-- Nodes of the encoded database. -/
abbrev Node (A : Type) : Type := Tag × (Fin 2 → A)

section Semantics

variable {A : Type} (Adj : A → A → Prop) (Mk : A → Prop)

/-- The (loop-free) edges of the graph. -/
def E (u v : A) : Prop := u ≠ v ∧ Adj u v

/-- The facts of the encoded database, in coordinates. -/
def Fct (t1 : Tag) (p : Fin 2 → A) (l : Letter) (t2 : Tag) (q : Fin 2 → A) : Prop :=
  ((t1 = .s ∧ l = .a ∧ t2 = .t) ∧ (p 0 = p 1 ∧ q 0 = p 0 ∧ q 1 = p 0)) ∨
  ((t1 = .t ∧ l = .x ∧ t2 = .n1) ∧ (p 0 = p 1 ∧ q 0 = p 0 ∧ E Adj (q 0) (q 1))) ∨
  ((t1 = .t ∧ l = .x ∧ t2 = .n15) ∧ (p 0 = p 1 ∧ q 1 = p 0 ∧ E Adj (q 0) (q 1))) ∨
  (gEdge t1 l t2 = true ∧ (q 0 = p 0 ∧ q 1 = p 1 ∧ E Adj (p 0) (p 1)))

/-- The marked nodes, in coordinates. -/
def Mrk (tg : Tag) (p : Fin 2 → A) : Prop :=
  (tg = .s ∧ (p 0 = p 1 ∧ Mk (p 0))) ∨
  ((tg = .n1 ∨ tg = .n2 ∨ tg = .n3 ∨ tg = .n4) ∧ E Adj (p 0) (p 1))

/-- The encoded database. -/
def Dset : Set (Spec.Edge (Node A)) := {f | Fct Adj f.1.1 f.1.2 f.2.1 f.2.2.1 f.2.2.2}

/-- The marked set of the encoded instance. -/
def Mset : Set (Node A) := {w | Mrk Adj Mk w.1 w.2}

/-- The vertex fact `a(s_v, t_v)`. -/
def vfact (v : A) : Spec.Edge (Node A) := ((.s, ![v, v]), .a, (.t, ![v, v]))

/-- An internal gadget fact of the copy for the edge `(u, v)`. -/
def gf (τ : Tag × Letter × Tag) (u v : A) : Spec.Edge (Node A) :=
  ((τ.1, ![u, v]), τ.2.1, (τ.2.2, ![u, v]))

/-- Edges with four indices. -/
def EF : Set ((A × A) × Fin 4) := {e | E Adj e.1.1 e.1.2}


/-- The tags of the marked gadget nodes. -/
def mTag : Fin 4 → Tag := ![.n1, .n2, .n3, .n4]

/-- The marked nodes, as an image of the marked vertices and the indexed edges. -/
def mu : A ⊕ ((A × A) × Fin 4) → Node A
  | .inl v => (.s, ![v, v])
  | .inr ((u, v), i) => (mTag i, ![u, v])

theorem mu_injective : Function.Injective (mu (A := A)) := by
  rintro (v | ⟨⟨u, v⟩, i⟩) (v' | ⟨⟨u', v'⟩, i'⟩) h <;>
    simp only [mu, Prod.mk.injEq] at h
  · have := congrFun h.2 0
    simp at this
    rw [this]
  · fin_cases i' <;> simp [mTag] at h
  · fin_cases i <;> simp [mTag] at h
  · obtain ⟨h1, h2⟩ := h
    have e0 := congrFun h2 0
    have e1 := congrFun h2 1
    simp at e0 e1
    have : i = i' := by
      fin_cases i <;> fin_cases i' <;> simp_all [mTag]
    rw [e0, e1, this]

theorem mset_eq : Mset Adj Mk = mu '' (Sum.inl '' {v | Mk v} ∪ Sum.inr '' EF Adj) := by
  ext ⟨tg, p⟩
  simp only [Mset, Mrk, Set.mem_ofPred_eq, Set.mem_image, Set.mem_union]
  constructor
  · rintro (⟨rfl, h01, hm⟩ | ⟨htg, hE⟩)
    · refine ⟨.inl (p 0), Or.inl ⟨p 0, hm, rfl⟩, ?_⟩
      simp only [mu, Prod.mk.injEq, true_and]
      funext i; fin_cases i <;> simp [h01]
    · have : ∃ i, mTag i = tg := by
        rcases htg with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      obtain ⟨i, rfl⟩ := this
      refine ⟨.inr ((p 0, p 1), i), Or.inr ⟨((p 0, p 1), i), hE, rfl⟩, ?_⟩
      simp only [mu, Prod.mk.injEq, true_and]
      funext j; fin_cases j <;> rfl
  · rintro ⟨x, (⟨v, hv, rfl⟩ | ⟨⟨⟨u, v⟩, i⟩, hE, rfl⟩), hx⟩
    · simp only [mu, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact Or.inl ⟨rfl, by simp, by simpa using hv⟩
    · simp only [mu, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      refine Or.inr ⟨?_, by simpa [EF] using hE⟩
      fin_cases i <;> simp [mTag]

theorem encard_sum_images {α β : Type} (X : Set α) (Y : Set β) :
    (Sum.inl '' X ∪ Sum.inr '' Y : Set (α ⊕ β)).encard = X.encard + Y.encard := by
  rw [Set.encard_union_eq, Sum.inl_injective.encard_image, Sum.inr_injective.encard_image]
  rw [Set.disjoint_left]
  rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩
  cases h

theorem mset_encard : (Mset Adj Mk).encard = {v | Mk v}.encard + (EF Adj).encard := by
  rw [mset_eq, mu_injective.encard_image, encard_sum_images]

end Semantics

end PropProof
