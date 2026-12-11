import Mathlib

/-!
# The decision problem D-3GMOP

D-3GMOP (Definition 3.12 of the paper): given an input `(G, w)` of 3GMOP — a weighted
bipartite graph without isolated nodes, with edge weights `0 < w(e) ≤ 1`, in which every node
has degree at most 3 — and a number `q ∈ ℚ>0`, decide whether there is a `P ∈ Sol(G, w)`
(Definition 3.3) with `w(G_P) ≥ q` (Definitions 3.1, 3.2).

Encoding (Section 3.3 of the paper): the weight of every edge is given as a pair
`(numerator, d)` of natural numbers with one denominator `d` common to all edges, and `q` is
given as a pair `(numerator, denominator)`.
-/

namespace Problem

/-- An instance of D-3GMOP.

* The vertex set of `G` is `V₁(G) ⊎ V₂(G)` with `V₁(G) = {0, …, n₁ - 1}` and
  `V₂(G) = {0, …, n₂ - 1}`.
* `edges` lists the edges of `G`: an entry `(i, j, a)` is the edge between node `i` of `V₁(G)`
  and node `j` of `V₂(G)`, of weight `a / den`.
* `den` is the common denominator of all edge weights.
* `q = qNum / qDen` is the threshold. -/
structure Instance where
  n₁ : ℕ
  n₂ : ℕ
  edges : List (ℕ × ℕ × ℕ)
  den : ℕ
  qNum : ℕ
  qDen : ℕ

/-- Length of the binary representation of a natural number (`0` is written with one digit). -/
def bitLength (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of an instance: one unit per node, the binary lengths of the three numbers of every
edge entry, and the binary lengths of the common denominator and of the two numbers
encoding `q`. -/
def size (I : Instance) : ℕ :=
  I.n₁ + I.n₂ +
  (I.edges.map fun t => bitLength t.1 + bitLength t.2.1 + bitLength t.2.2).sum +
  bitLength I.den + bitLength I.qNum + bitLength I.qDen

/-- The nodes of `G`: `Sum.inl i` is node `i` of `V₁(G)`, `Sum.inr j` is node `j` of `V₂(G)`. -/
abbrev Vertex (I : Instance) : Type := Fin I.n₁ ⊕ Fin I.n₂

/-- The edge set `E(G)`; the pair `(i, j)` stands for the edge `{inl i, inr j}`. -/
def edgeSet (I : Instance) : Finset (Fin I.n₁ × Fin I.n₂) :=
  Finset.univ.filter fun p => ∃ t ∈ I.edges, t.1 = p.1.val ∧ t.2.1 = p.2.val

/-- The weight `w(e)` of the edge `e = {inl i, inr j}` as a rational number: `a / den`, where
`(i, j, a)` is the entry of `edges` for this edge. -/
def weight (I : Instance) (p : Fin I.n₁ × Fin I.n₂) : ℚ :=
  match I.edges.find? (fun t => t.1 == p.1.val && t.2.1 == p.2.val) with
  | some t => (t.2.2 : ℚ) / (I.den : ℚ)
  | none => 0

/-- `E(G_Q)` for a set `Q` of pairwise disjoint sets of nodes (Definition 3.1): the union over
`Y ∈ Q` of the edges of `G` having both endpoints in `Y`. For `Q = {X}` this is `E(G_X)`. -/
def inducedEdges (I : Instance) (Q : Finset (Finset (Vertex I))) :
    Finset (Fin I.n₁ × Fin I.n₂) :=
  (edgeSet I).filter fun p => ∃ Y ∈ Q, Sum.inl p.1 ∈ Y ∧ Sum.inr p.2 ∈ Y

/-- Average weight of a set of edges (Definition 3.2): `0` if it is empty, and otherwise the
sum of the weights divided by the number of edges. -/
def avgWeight (I : Instance) (F : Finset (Fin I.n₁ × Fin I.n₂)) : ℚ :=
  if F = ∅ then 0 else (∑ e ∈ F, weight I e) / (F.card : ℚ)

/-- Condition (1) of Definition 3.3 for a set `X` of nodes: `G_X` is a complete bipartite
graph (every node of `X ∩ V₁(G)` is adjacent to every node of `X ∩ V₂(G)`), and `X` contains
at least one element of `V₁(G)` and at least one element of `V₂(G)`. -/
def IsCompleteBlock (I : Instance) (X : Finset (Vertex I)) : Prop :=
  (∀ (i : Fin I.n₁) (j : Fin I.n₂), Sum.inl i ∈ X → Sum.inr j ∈ X → (i, j) ∈ edgeSet I) ∧
  (∃ i : Fin I.n₁, Sum.inl i ∈ X) ∧ (∃ j : Fin I.n₂, Sum.inr j ∈ X)

/-- `P ∈ Sol(G, w)` (Definition 3.3), for a partition `P` of `V(G)`: every `X ∈ P` satisfies
(1) `IsCompleteBlock`, and (2) there is no partition `Q` of `X` with `|Q| ≥ 2`,
`w(G_Q) ≥ w(G_X)`, and every `Y ∈ Q` satisfying condition (1). -/
def InSol (I : Instance) (P : Finpartition (Finset.univ : Finset (Vertex I))) : Prop :=
  ∀ X ∈ P.parts,
    IsCompleteBlock I X ∧
    ¬ ∃ Q : Finpartition X,
        2 ≤ Q.parts.card ∧
        avgWeight I (inducedEdges I {X}) ≤ avgWeight I (inducedEdges I Q.parts) ∧
        ∀ Y ∈ Q.parts, IsCompleteBlock I Y

/-- The conditions that make the data an input `((G, w), q)` of D-3GMOP:
* the entries of `edges` refer to existing nodes, and no edge is listed twice;
* `den > 0` and every edge weight `a / den` satisfies `0 < a / den ≤ 1`;
* `G` has no isolated node;
* every node of `G` has degree at most 3;
* `q > 0`, with a positive denominator. -/
def IsValidInput (I : Instance) : Prop :=
  (∀ t ∈ I.edges, t.1 < I.n₁ ∧ t.2.1 < I.n₂) ∧
  (I.edges.map fun t => (t.1, t.2.1)).Nodup ∧
  0 < I.den ∧
  (∀ t ∈ I.edges, 0 < t.2.2 ∧ t.2.2 ≤ I.den) ∧
  (∀ i : Fin I.n₁, ∃ j : Fin I.n₂, (i, j) ∈ edgeSet I) ∧
  (∀ j : Fin I.n₂, ∃ i : Fin I.n₁, (i, j) ∈ edgeSet I) ∧
  (∀ i : Fin I.n₁, ((edgeSet I).filter fun p => p.1 = i).card ≤ 3) ∧
  (∀ j : Fin I.n₂, ((edgeSet I).filter fun p => p.2 = j).card ≤ 3) ∧
  0 < I.qNum ∧ 0 < I.qDen

/-- Yes-instances of D-3GMOP: valid inputs for which some `P ∈ Sol(G, w)` has
`w(G_P) ≥ q`. -/
def IsYes (I : Instance) : Prop :=
  IsValidInput I ∧
  ∃ P : Finpartition (Finset.univ : Finset (Vertex I)),
    InSol I P ∧ (I.qNum : ℚ) / (I.qDen : ℚ) ≤ avgWeight I (inducedEdges I P.parts)

end Problem
