import Spec
import CslibFrontier.Computability.Complexity.Problems.Coloring
import CslibFrontier.Tactic.PolyTime

/-!
# The reduction from 3-colorability to `CQ¹¬_HT` membership

Given a graph `G` with declared vertices `V` and edges `E`, the query `red G` is

  `q() :- P(x) ∧ Γ ∧ ¬P(y)`

where `Γ` consists of

* `F(x, c)` and `F'(c, y)` for the three constants `c ∈ {0, 1, 2}`,
* `E(c, d)` for distinct constants `c, d ∈ {0, 1, 2}` (a triangle),
* `F(x, z_v)` and `F'(z_v, y)` for each declared vertex `v`,
* `E(z_u, z_v)` for each edge `(u, v)` between distinct declared vertices.

Predicates: `P = 0`, `F = 1`, `F' = 2`, `E = 3`. Variables: `x = 0`, `y = 2`, `z_v = 2 v + 4`.

The tgd version `P(x) ∧ Γ → P(y)` is one-bounded exactly when `G` is 3-colorable.

This file defines the map and proves that it is computable in polynomial time.
-/

namespace Proof

open Turing.MultiTapeTM Cslib.Complexity Problem

/-! ### Raw form of queries -/

/-- Raw terms: variables on the left, constants on the right. -/
abbrev RT := ℕ ⊕ ℕ
/-- Raw atoms. -/
abbrev RA := ℕ × List RT
/-- Raw queries. -/
abbrev RQ := List RA × List RA

/-- Encoding of raw atoms. -/
def encRA : RA ↪ List Bool := encPair encNat (encList (encSum encNat encNat))
/-- Encoding of raw queries. -/
def encRQ : RQ ↪ List Bool := encPair (encList encRA) (encList encRA)

/-- Decoding raw terms. -/
def decT : RT → QTerm
  | .inl v => .var v
  | .inr c => .cst c

/-- Decoding raw atoms. -/
def decA (a : RA) : Atom QTerm := ⟨a.1, a.2.map decT⟩

/-- Decoding raw queries. -/
def decQ (q : RQ) : Query := ⟨q.1.map decA, q.2.map decA⟩

theorem encQTerm_decT (t : RT) : Spec.encQTerm (decT t) = encSum encNat encNat t := by
  cases t <;> rfl

theorem encList_map {α β : Type} (f : α → β) (e₁ : β ↪ List Bool) (e₂ : α ↪ List Bool)
    (h : ∀ a, e₁ (f a) = e₂ a) (l : List α) : encList e₁ (l.map f) = encList e₂ l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h, ih]

theorem encAtom_decA (a : RA) : Spec.encAtom (decA a) = encRA a := by
  obtain ⟨n, l⟩ := a
  show frame (encNat n) ++ encList Spec.encQTerm (l.map decT) =
    frame (encNat n) ++ encList (encSum encNat encNat) l
  rw [encList_map decT _ _ encQTerm_decT]

theorem enc_decQ (q : RQ) : Spec.enc (decQ q) = encRQ q := by
  obtain ⟨p, n⟩ := q
  show frame (encList Spec.encAtom (p.map decA)) ++ encList Spec.encAtom (n.map decA) =
    frame (encList encRA p) ++ encList encRA n
  rw [encList_map decA _ _ encAtom_decA, encList_map decA _ _ encAtom_decA]

theorem decQ_polyTime : ComputableInPolyTime decQ encRQ Spec.enc :=
  ComputableInPolyTime.of_eq enc_decQ

/-! ### The raw reduction -/

/-- The variable `z_v` of vertex `v`. -/
def zv (v : ℕ) : ℕ := 2 * v + 4

@[fun_prop] theorem zv_polyTime : ComputableInPolyTime zv encNat encNat := by
  unfold zv; fun_prop

/-- The fixed part of `Γ`, as raw atoms. -/
def rawConst : List RA :=
  [(1, [.inl 0, .inr 0]), (1, [.inl 0, .inr 1]), (1, [.inl 0, .inr 2]),
   (2, [.inr 0, .inl 2]), (2, [.inr 1, .inl 2]), (2, [.inr 2, .inl 2]),
   (3, [.inr 0, .inr 1]), (3, [.inr 0, .inr 2]), (3, [.inr 1, .inr 0]),
   (3, [.inr 1, .inr 2]), (3, [.inr 2, .inr 0]), (3, [.inr 2, .inr 1])]

/-- The raw atoms of a vertex. -/
def rawVertex (v : ℕ) : List RA :=
  [(1, [.inl 0, .inl (zv v)]), (2, [.inl (zv v), .inl 2])]

@[fun_prop] theorem rawVertex_polyTime :
    ComputableInPolyTime rawVertex encNat (encList encRA) := by
  unfold rawVertex encRA; fun_prop

/-- The raw atom of an edge. -/
def rawEdge (e : ℕ × ℕ) : RA := (3, [.inl (zv e.1), .inl (zv e.2)])

@[fun_prop] theorem rawEdge_polyTime :
    ComputableInPolyTime rawEdge (encPair encNat encNat) encRA := by
  unfold rawEdge encRA; fun_prop

/-- The edges between distinct declared vertices. -/
def goodEdges (G : Graph) : List (ℕ × ℕ) :=
  G.edges.filter fun e => decide (e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 ≠ e.2)

@[fun_prop] theorem goodEdges_polyTime :
    ComputableInPolyTime goodEdges encGraph (encList (encPair encNat encNat)) := by
  unfold goodEdges; fun_prop

/-- The raw atoms of the vertices. -/
def rawVertices (G : Graph) : List RA := G.vertices.flatMap rawVertex

@[fun_prop] theorem rawVertices_polyTime :
    ComputableInPolyTime rawVertices encGraph (encList encRA) := by
  unfold rawVertices; fun_prop

/-- The raw atoms of the edges. -/
def rawEdges (G : Graph) : List RA := (goodEdges G).map rawEdge

@[fun_prop] theorem rawEdges_polyTime :
    ComputableInPolyTime rawEdges encGraph (encList encRA) := by
  unfold rawEdges; fun_prop

/-- The raw positive body. -/
def rawPos (G : Graph) : List RA :=
  (0, [.inl 0]) :: (rawConst ++ (rawVertices G ++ rawEdges G))

@[fun_prop] theorem rawPos_polyTime :
    ComputableInPolyTime rawPos encGraph (encList encRA) := by
  unfold rawPos; fun_prop

/-- The raw reduction. -/
def rawRed (G : Graph) : RQ := (rawPos G, [(0, [.inl 2])])

@[fun_prop] theorem rawRed_polyTime : ComputableInPolyTime rawRed encGraph encRQ := by
  unfold rawRed encRQ; fun_prop

/-- The reduction. -/
def red (G : Graph) : Problem.Instance := decQ (rawRed G)

theorem red_polyTime : ComputableInPolyTime red encGraph Spec.enc := by
  unfold red
  exact ComputableInPolyTime.comp decQ_polyTime rawRed_polyTime

end Proof
