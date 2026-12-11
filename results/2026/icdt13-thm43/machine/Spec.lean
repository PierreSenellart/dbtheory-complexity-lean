import Problem
import CslibFrontier.Computability.Complexity.Classes.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List

/-!
# Statement of Theorem 4.3 (restrictor-free case)

The instances of `Problem` (property graphs) are encoded as bit strings by `Spec.enc`, built
from the library's encodings: binary naturals (`encNat`), binary sign-magnitude integers
(`encIntBin`), tagged sums (`encSum`), framed pairs (`encPair`) and framed lists (`encList`).
The encoding length and `Problem.size` are polynomially (in fact linearly) related
(`Spec.enc_length_le`, `Spec.size_le_enc`).

`MainStatement` says that for every data type `M` and every Boolean restrictor-free query `Q`
the evaluation problem is in `NL`, and that for some `(M, Q)` it is `NL`-hard under logspace
many-one reductions.
-/

namespace Spec

open Turing.MultiTapeTM Problem

/-! ## Components -/

/-- Object identifiers as a sum: a node `n` is `inl n`, an edge `e` is `inr e`. -/
def objToSum : Obj ↪ ℕ ⊕ ℕ :=
  ⟨fun o => match o with
    | .node n => .inl n
    | .edge e => .inr e,
   fun a b h => by cases a <;> cases b <;> simp_all⟩

/-- Object identifiers: a tag bit (`false` for nodes, `true` for edges) followed by the
binary digits of the identifier, least significant first. -/
def encObj : Obj ↪ List Bool := objToSum.trans (encSum encNat encNat)

/-- Value codes as a sum: `nat n` is `inl n`, `rat num den` is `inr (num, den)`. -/
def valueCodeToSum : ValueCode ↪ ℕ ⊕ (ℤ × ℕ) :=
  ⟨fun v => match v with
    | .nat n => .inl n
    | .rat num den => .inr (num, den),
   fun a b h => by cases a <;> cases b <;> simp_all⟩

/-- Value codes: a tag bit (`false` for `nat`, `true` for `rat`), followed for `nat n` by the
binary digits of `n`, and for `rat num den` by the framed sign-magnitude code of `num` and the
binary digits of `den`. -/
def encValueCode : ValueCode ↪ List Bool :=
  valueCodeToSum.trans (encSum encNat (encPair encIntBin encNat))

/-- Encoding of an edge triple `(e, s, t)`. -/
def encEdge : ℕ × ℕ × ℕ ↪ List Bool := encPair encNat (encPair encNat encNat)

/-- Encoding of a label pair `(o, ℓ)`. -/
def encLabel : Obj × ℕ ↪ List Bool := encPair encObj encNat

/-- Encoding of a property triple `(o, k, v)`. -/
def encProp : Obj × ℕ × ValueCode ↪ List Bool := encPair encObj (encPair encNat encValueCode)

/-- A property graph as the tuple of its four lists. -/
def graphToTuple :
    PropertyGraph ↪ List ℕ × List (ℕ × ℕ × ℕ) × List (Obj × ℕ) × List (Obj × ℕ × ValueCode) :=
  ⟨fun G => (G.nodes, G.edges, G.labels, G.props), fun G H h => by
    cases G; cases H; simp_all⟩

/-- **The encoding of instances.** A property graph is encoded as the framed pair of its node
list, edge list, label list and property list, each list being the concatenation of its framed
elements. -/
def enc : Problem.Instance ↪ List Bool :=
  graphToTuple.trans
    (encPair (encList encNat)
      (encPair (encList encEdge) (encPair (encList encLabel) (encList encProp))))

/-! ## Length bounds -/

theorem length_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun a => 2 * (e a).length + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem sum_map_le_mul {α : Type} (l : List α) (f g : α → ℕ) (K : ℕ)
    (h : ∀ a, f a ≤ K * g a) : (l.map f).sum ≤ K * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add]; have := h a; omega

theorem size_le_natBits (n : ℕ) : n.size ≤ natBits n := le_max_right _ _

theorem one_le_natBits (n : ℕ) : 1 ≤ natBits n := le_max_left _ _

theorem natBits_le_size (n : ℕ) : natBits n ≤ n.size + 1 := by
  unfold natBits; omega

theorem length_encNat (n : ℕ) : (encNat n).length = n.size := by
  simp [Nat.size_eq_bits_len]

theorem encObj_node (n : ℕ) : encObj (.node n) = false :: encNat n := rfl

theorem encObj_edge (e : ℕ) : encObj (.edge e) = true :: encNat e := rfl

theorem encValueCode_nat (n : ℕ) : encValueCode (.nat n) = false :: encNat n := rfl

theorem encValueCode_rat (z : ℤ) (d : ℕ) :
    encValueCode (.rat z d) = true :: encPair encIntBin encNat (z, d) := rfl

theorem length_encObj (o : Obj) :
    (encObj o).length ≤ o.size ∧ o.size ≤ (encObj o).length + 1 := by
  cases o with
  | node n =>
    rw [encObj_node, List.length_cons, length_encNat, Obj.size]
    have := size_le_natBits n; have := natBits_le_size n; omega
  | edge n =>
    rw [encObj_edge, List.length_cons, length_encNat, Obj.size]
    have := size_le_natBits n; have := natBits_le_size n; omega

theorem length_encValueCode_le (v : ValueCode) : (encValueCode v).length ≤ 4 * v.size := by
  cases v with
  | nat n =>
    rw [encValueCode_nat, List.length_cons, length_encNat, ValueCode.size]
    have := size_le_natBits n; omega
  | rat z d =>
    rw [encValueCode_rat, List.length_cons, length_encPair, length_encNat, length_encIntBin,
      ValueCode.size, intBits]
    dsimp only
    have := size_le_natBits z.natAbs; have := size_le_natBits d; omega

theorem size_le_length_encValueCode (v : ValueCode) : v.size ≤ 3 * (encValueCode v).length := by
  cases v with
  | nat n =>
    rw [encValueCode_nat, List.length_cons, length_encNat, ValueCode.size]
    have := natBits_le_size n; omega
  | rat z d =>
    rw [encValueCode_rat, List.length_cons, length_encPair, length_encNat, length_encIntBin,
      ValueCode.size, intBits]
    dsimp only
    have := natBits_le_size z.natAbs; have := natBits_le_size d; omega

/-- The element costs of the encoding and of `Problem.size`. -/
def nodeSize (n : ℕ) : ℕ := natBits n
def edgeSize (e : ℕ × ℕ × ℕ) : ℕ := natBits e.1 + natBits e.2.1 + natBits e.2.2
def labelSize (l : Obj × ℕ) : ℕ := l.1.size + natBits l.2
def propSize (p : Obj × ℕ × ValueCode) : ℕ := p.1.size + natBits p.2.1 + p.2.2.size

theorem size_eq (G : Problem.Instance) :
    Problem.size G = 1 + (G.nodes.map nodeSize).sum + (G.edges.map edgeSize).sum +
      (G.labels.map labelSize).sum + (G.props.map propSize).sum := rfl

theorem length_enc (G : Problem.Instance) :
    (enc G).length =
      2 * (G.nodes.map fun a => 2 * (encNat a).length + 1).sum + 1 +
      (2 * (G.edges.map fun a => 2 * (encEdge a).length + 1).sum + 1 +
      (2 * (G.labels.map fun a => 2 * (encLabel a).length + 1).sum + 1 +
      (G.props.map fun a => 2 * (encProp a).length + 1).sum)) := by
  simp only [enc, Function.Embedding.trans_apply, length_encPair, length_encList]
  rfl

theorem node_upper (n : ℕ) : 2 * (encNat n).length + 1 ≤ 3 * nodeSize n := by
  rw [length_encNat]; have := size_le_natBits n; have := one_le_natBits n
  unfold nodeSize; omega

theorem node_lower (n : ℕ) : nodeSize n ≤ 2 * (encNat n).length + 1 := by
  rw [length_encNat]; have := natBits_le_size n; unfold nodeSize; omega

theorem edge_upper (e : ℕ × ℕ × ℕ) : 2 * (encEdge e).length + 1 ≤ 20 * edgeSize e := by
  simp only [encEdge, length_encPair, length_encNat, edgeSize]
  have := size_le_natBits e.1; have := size_le_natBits e.2.1; have := size_le_natBits e.2.2
  have := one_le_natBits e.1; omega

theorem edge_lower (e : ℕ × ℕ × ℕ) : edgeSize e ≤ 2 * (encEdge e).length + 1 := by
  simp only [encEdge, length_encPair, length_encNat, edgeSize]
  have := natBits_le_size e.1; have := natBits_le_size e.2.1; have := natBits_le_size e.2.2
  omega

theorem label_upper (l : Obj × ℕ) : 2 * (encLabel l).length + 1 ≤ 20 * labelSize l := by
  simp only [encLabel, length_encPair, length_encNat, labelSize]
  obtain ⟨_, _⟩ := length_encObj l.1; have := size_le_natBits l.2; have := one_le_natBits l.2; omega

theorem label_lower (l : Obj × ℕ) : labelSize l ≤ 2 * (encLabel l).length + 1 := by
  simp only [encLabel, length_encPair, length_encNat, labelSize]
  obtain ⟨_, _⟩ := length_encObj l.1; have := natBits_le_size l.2; omega

theorem prop_upper (p : Obj × ℕ × ValueCode) : 2 * (encProp p).length + 1 ≤ 40 * propSize p := by
  simp only [encProp, length_encPair, length_encNat, propSize]
  obtain ⟨_, _⟩ := length_encObj p.1; have := size_le_natBits p.2.1; have := one_le_natBits p.2.1
  have := length_encValueCode_le p.2.2; omega

theorem prop_lower (p : Obj × ℕ × ValueCode) : propSize p ≤ 3 * (2 * (encProp p).length + 1) := by
  simp only [encProp, length_encPair, length_encNat, propSize]
  obtain ⟨_, _⟩ := length_encObj p.1; have := natBits_le_size p.2.1
  have := size_le_length_encValueCode p.2.2; omega

/-- The encoding length is at most linear in `Problem.size`. -/
theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨80, 1, fun G => ?_⟩
  rw [length_enc, size_eq, pow_one]
  have h1 := sum_map_le_mul G.nodes _ _ 3 node_upper
  have h2 := sum_map_le_mul G.edges _ _ 20 edge_upper
  have h3 := sum_map_le_mul G.labels _ _ 20 label_upper
  have h4 := sum_map_le_mul G.props _ _ 40 prop_upper
  omega

/-- `Problem.size` is at most linear in the encoding length. -/
theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨3, 1, fun G => ?_⟩
  rw [length_enc, size_eq, pow_one]
  have h1 := sum_map_le_mul G.nodes nodeSize (fun a => 2 * (encNat a).length + 1) 1 (fun a => by have := node_lower a; omega)
  have h2 := sum_map_le_mul G.edges edgeSize (fun a => 2 * (encEdge a).length + 1) 1 (fun a => by have := edge_lower a; omega)
  have h3 := sum_map_le_mul G.labels labelSize (fun a => 2 * (encLabel a).length + 1) 1 (fun a => by have := label_lower a; omega)
  have h4 := sum_map_le_mul G.props _ _ 3 prop_lower
  omega

end Spec

open Cslib.Complexity in
/-- **Theorem 4.3, restrictor-free case** (Figueira, Lin, Peterfreund): for each data type
`M ∈ {M_{ℕ,+,<}, M_{ℝ,+,≤}, M_{ℝ,+,×,≤}}` and each Boolean restrictor-free GQL query `Q` with
an `M`-data type, the evaluation problem on property graphs encoded by `Spec.enc` is in `NL`;
and for some `(M, Q)` it is `NL`-hard under logspace many-one reductions. -/
def MainStatement : Prop :=
  (∀ q, {i | Problem.IsYes q i} ∈ NL Spec.enc) ∧
  (∃ q, LogSpaceHard NL Spec.enc {i | Problem.IsYes q i})
