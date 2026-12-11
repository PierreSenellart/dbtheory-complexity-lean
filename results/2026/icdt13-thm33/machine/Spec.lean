import Problem
import CslibFrontier.Computability.Complexity.Classes.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum

/-!
# Encoding of the instances of the GQL evaluation problem as bit strings

An instance (a property graph given by four lists, and a candidate tuple) is encoded with the
library's standard combinators of `Turing.MultiTapeTM`:

* natural numbers by `encNat`, their binary digits, least significant first;
* graph objects (`Problem.Obj`) by one tag bit (`false` for a node, `true` for an edge)
  followed by the identifier (`encSum encNat encNat`);
* values (`Problem.Value`) by the tags `false` (node), `true false` (edge) and `true true`
  (property value) followed by the identifier or value (`encSum encNat (encSum encNat encNat)`);
* pairs by `encPair`, the framed first component followed by the second component, and
  triples `(a, b, c)` as the pairs `(a, (b, c))`;
* lists by `encList`, the concatenation of the framed encodings of their elements;
* a graph as the tuple `(nodes, (edges, (props, labels)))`, and an instance as the pair
  `(graph, tuple)`.

`frame w` writes each bit `b` of `w` as `true b` and ends with `false`.
-/

namespace Spec

open Turing.MultiTapeTM

/-! ## The encoding -/

/-- A graph object as a tagged natural number: `inl n` for the node `n`, `inr e` for the
edge `e`. -/
def objToSum : Problem.Obj ↪ ℕ ⊕ ℕ :=
  ⟨fun
    | .node n => .inl n
    | .edge e => .inr e,
   by rintro (a | a) (b | b) h <;> simp_all⟩

/-- A value as a tagged natural number: `inl n` for the node `n`, `inr (inl e)` for the
edge `e`, `inr (inr v)` for the property value `v`. -/
def valueToSum : Problem.Value ↪ ℕ ⊕ (ℕ ⊕ ℕ) :=
  ⟨fun
    | .node n => .inl n
    | .edge e => .inr (.inl e)
    | .data v => .inr (.inr v),
   by rintro (a | a | a) (b | b | b) h <;> simp_all⟩

/-- A graph as the tuple of its four lists. -/
def graphToTuple : Problem.Graph ↪
    List ℕ × List (ℕ × ℕ × ℕ) × List (Problem.Obj × ℕ × ℕ) × List (Problem.Obj × ℕ) :=
  ⟨fun G => (G.nodes, G.edges, G.props, G.labels),
   by rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; simp_all⟩

/-- An instance as the pair of its graph and its candidate tuple. -/
def instanceToPair : Problem.Instance ↪ Problem.Graph × List Problem.Value :=
  ⟨fun I => (I.graph, I.tuple), by rintro ⟨_, _⟩ ⟨_, _⟩ h; simp_all⟩

/-- Graph objects: a tag bit (`false` node, `true` edge) and the binary identifier. -/
def encObj : Problem.Obj ↪ List Bool := objToSum.trans (encSum encNat encNat)

/-- Values: a tag (`false` node, `true false` edge, `true true` property value) and the
binary identifier or value. -/
def encValue : Problem.Value ↪ List Bool := valueToSum.trans (encSum encNat (encSum encNat encNat))

/-- Edge triples `(e, src(e), tgt(e))`. -/
def encEdge : ℕ × ℕ × ℕ ↪ List Bool := encPair encNat (encPair encNat encNat)

/-- Property triples `(o, k, v)`. -/
def encProp : Problem.Obj × ℕ × ℕ ↪ List Bool := encPair encObj (encPair encNat encNat)

/-- Label pairs `(o, ℓ)`. -/
def encLabel : Problem.Obj × ℕ ↪ List Bool := encPair encObj encNat

/-- Graphs: the tuple `(nodes, (edges, (props, labels)))` of the lists of framed entries. -/
def encGraph : Problem.Graph ↪ List Bool :=
  graphToTuple.trans
    (encPair (encList encNat)
      (encPair (encList encEdge) (encPair (encList encProp) (encList encLabel))))

/-- **The encoding of instances**: the pair (graph, candidate tuple), the tuple being the list
of its framed values. -/
def enc : Problem.Instance ↪ List Bool :=
  instanceToPair.trans (encPair encGraph (encList encValue))

/-! ## Length bounds -/

lemma length_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun a => 2 * (e a).length + 1).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [length_frame, ih]

lemma length_encNat_le (n : ℕ) : (encNat n).length ≤ Problem.bits n := by
  rw [encNat_apply, Nat.size_eq_bits_len, Problem.bits]
  exact Nat.size_le.mpr (Nat.lt_log2_self)

lemma bits_le_length_encNat (n : ℕ) : Problem.bits n ≤ (encNat n).length + 1 := by
  rw [encNat_apply, Nat.size_eq_bits_len, Problem.bits]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
    have h2 : n < 2 ^ n.size := Nat.lt_size_self n
    by_contra hc
    have : 2 ^ n.size ≤ 2 ^ Nat.log2 n := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

lemma encObj_node (n : ℕ) : encObj (.node n) = false :: encNat n := rfl
lemma encObj_edge (n : ℕ) : encObj (.edge n) = true :: encNat n := rfl
lemma encValue_node (n : ℕ) : encValue (.node n) = false :: encNat n := rfl
lemma encValue_edge (n : ℕ) : encValue (.edge n) = true :: false :: encNat n := rfl
lemma encValue_data (n : ℕ) : encValue (.data n) = true :: true :: encNat n := rfl

lemma length_encObj (o : Problem.Obj) :
    (encObj o).length ≤ o.size ∧ o.size ≤ (encObj o).length + 1 := by
  cases o with
  | node n | edge n =>
    have := length_encNat_le n; have := bits_le_length_encNat n
    simp only [encObj_node, encObj_edge, List.length_cons, Problem.Obj.size]
    omega

lemma length_encValue (v : Problem.Value) :
    1 ≤ (encValue v).length ∧ (encValue v).length ≤ v.size ∧ v.size ≤ (encValue v).length + 2 := by
  cases v with
  | node n | edge n | data n =>
    have := length_encNat_le n; have := bits_le_length_encNat n
    simp only [encValue_node, encValue_edge, encValue_data, List.length_cons, Problem.Value.size]
    omega

/-- Linear bounds, in both directions, between the length of the encoding of a list and the
sum of the sizes of its entries, from the same bounds for each framed entry. -/
lemma encList_bounds {α : Type} (e : α ↪ List Bool) (s : α → ℕ) (l : List α)
    (h₁ : ∀ a, 2 * (e a).length + 1 ≤ 5 * s a) (h₂ : ∀ a, s a ≤ 2 * (2 * (e a).length + 1)) :
    (encList e l).length ≤ 5 * (l.map s).sum ∧ (l.map s).sum ≤ 2 * (encList e l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h₁ a; have := h₂ a
    simp only [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons]
    omega

/-- The length of the encoding of an instance in terms of the lengths of the encodings of its
five lists. -/
lemma length_enc (i : Problem.Instance) :
    (enc i).length = 2 * (2 * (encList encNat i.graph.nodes).length + 1 +
      (2 * (encList encEdge i.graph.edges).length + 1 +
      (2 * (encList encProp i.graph.props).length + 1 +
      (encList encLabel i.graph.labels).length))) + 1 + (encList encValue i.tuple).length := by
  simp only [enc, encGraph, Function.Embedding.trans_apply, instanceToPair, graphToTuple,
    length_encPair]
  rfl

lemma all_bounds (i : Problem.Instance) :
    ((encList encNat i.graph.nodes).length ≤
        5 * (i.graph.nodes.map (fun n => 1 + Problem.bits n)).sum ∧
      (i.graph.nodes.map (fun n => 1 + Problem.bits n)).sum ≤
        2 * (encList encNat i.graph.nodes).length) ∧
    ((encList encEdge i.graph.edges).length ≤
        5 * (i.graph.edges.map (fun r => 1 + Problem.bits r.1 + Problem.bits r.2.1 +
          Problem.bits r.2.2)).sum ∧
      (i.graph.edges.map (fun r => 1 + Problem.bits r.1 + Problem.bits r.2.1 +
          Problem.bits r.2.2)).sum ≤ 2 * (encList encEdge i.graph.edges).length) ∧
    ((encList encProp i.graph.props).length ≤
        5 * (i.graph.props.map (fun r => 1 + r.1.size + Problem.bits r.2.1 +
          Problem.bits r.2.2)).sum ∧
      (i.graph.props.map (fun r => 1 + r.1.size + Problem.bits r.2.1 +
          Problem.bits r.2.2)).sum ≤ 2 * (encList encProp i.graph.props).length) ∧
    ((encList encLabel i.graph.labels).length ≤
        5 * (i.graph.labels.map (fun r => 1 + r.1.size + Problem.bits r.2)).sum ∧
      (i.graph.labels.map (fun r => 1 + r.1.size + Problem.bits r.2)).sum ≤
        2 * (encList encLabel i.graph.labels).length) ∧
    ((encList encValue i.tuple).length ≤ 5 * (i.tuple.map (fun v => 1 + v.size)).sum ∧
      (i.tuple.map (fun v => 1 + v.size)).sum ≤ 2 * (encList encValue i.tuple).length) := by
  refine ⟨encList_bounds _ _ _ (fun n => ?_) (fun n => ?_),
    encList_bounds _ _ _ (fun r => ?_) (fun r => ?_),
    encList_bounds _ _ _ (fun r => ?_) (fun r => ?_),
    encList_bounds _ _ _ (fun r => ?_) (fun r => ?_),
    encList_bounds _ _ _ (fun v => ?_) (fun v => ?_)⟩
  · have := length_encNat_le n; omega
  · have := bits_le_length_encNat n; omega
  all_goals first
    | (obtain ⟨a, b, c⟩ := r
       have := length_encNat_le a; have := bits_le_length_encNat a
       have := length_encNat_le b; have := bits_le_length_encNat b
       have := length_encNat_le c; have := bits_le_length_encNat c
       simp only [encEdge, length_encPair]; omega)
    | (obtain ⟨o, b, c⟩ := r
       have := length_encObj o
       have := length_encNat_le b; have := bits_le_length_encNat b
       have := length_encNat_le c; have := bits_le_length_encNat c
       simp only [encProp, length_encPair]; omega)
    | (obtain ⟨o, b⟩ := r
       have := length_encObj o
       have := length_encNat_le b; have := bits_le_length_encNat b
       simp only [encLabel, length_encPair]; omega)
    | (have := length_encValue v; omega)

/-- The encoding is at most linear in the size of the instance. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨27, 1, fun i => ?_⟩
  have h := all_bounds i
  rw [length_enc, pow_one, Problem.size]
  omega

/-- The size of the instance is at most linear in the length of its encoding. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨2, 1, fun i => ?_⟩
  have h := all_bounds i
  rw [length_enc, pow_one, Problem.size]
  omega

end Spec

open Cslib.Complexity in
def MainStatement : Prop :=
  (∀ q, {i | Problem.IsYes q i} ∈ NL Spec.enc) ∧
  (∃ q, LogSpaceHard NL Spec.enc {i | Problem.IsYes q i})
