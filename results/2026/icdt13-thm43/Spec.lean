import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.LogSpace

/-!
# Theorem 4.3 (restrictor-free case) on finite structures

A property graph `G` (`Problem.Instance`) is represented by a finite ordered structure:

* one element per entry of each of the four lists of `G` (nodes, edges, labels,
  properties), in list order, followed by a block of *bit positions*;
* the kind of each element (`Kind`) is a unary relation;
* every number of an entry (node or edge identifier, endpoints, object identifier,
  label, key, numerator, denominator) is written in binary: `bit f (x, p)` holds when
  bit `p` of field `f` of entry `x` is `1`, the place value of a position being given by
  its rank among the positions;
* three unary flags record the tag of an object (node or edge), the kind of a value code
  (`nat` or `rat`), and the sign of a numerator;
* a binary relation `le` is the linear order of the universe.

A structure is read back as a property graph by `readGraph`, along the enumeration of its
universe given by `le`. The problem `problem q` holds on a structure when `le` is a
linear order and the property graph read from it is a yes-instance of `Problem.IsYes q`.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-! ## The vocabulary -/

/-- Kinds of elements: entries of the four lists of a property graph, and bit
positions. The listed order is the order of the blocks in an encoding. -/
inductive Kind : Type
  | node
  | edge
  | label
  | prop
  | pos
  deriving DecidableEq

instance : Fintype Kind :=
  ⟨{.node, .edge, .label, .prop, .pos}, fun x => by cases x <;> simp⟩

/-- Rank of a kind in the block order of an encoding. -/
def Kind.rank : Kind → ℕ
  | .node => 0
  | .edge => 1
  | .label => 2
  | .prop => 3
  | .pos => 4

/-- Numeric fields of an entry, each written in binary over the bit positions:
* `id` : the identifier of a node entry or of an edge entry;
* `src`, `tgt` : the endpoints of an edge entry;
* `obj` : the identifier of the object of a label or property entry;
* `name` : the label of a label entry, the key of a property entry;
* `num` : the value of a `nat` code, the absolute value of the numerator of a `rat` code;
* `den` : the denominator of a `rat` code. -/
inductive Field : Type
  | id
  | src
  | tgt
  | obj
  | name
  | num
  | den
  deriving DecidableEq

instance : Fintype Field :=
  ⟨{.id, .src, .tgt, .obj, .name, .num, .den}, fun x => by cases x <;> simp⟩

/-- Boolean flags of an entry:
* `onEdge` : the object of a label or property entry is an edge (otherwise a node);
* `rat` : the value code of a property entry is `rat` (otherwise `nat`);
* `neg` : the numerator of a `rat` code is negative. -/
inductive Flag : Type
  | onEdge
  | rat
  | neg
  deriving DecidableEq

instance : Fintype Flag :=
  ⟨{.onEdge, .rat, .neg}, fun x => by cases x <;> simp⟩

/-- The kinds of entries that carry a field. -/
def Field.allowed : Field → Kind → Bool
  | .id, .node => true
  | .id, .edge => true
  | .src, .edge => true
  | .tgt, .edge => true
  | .obj, .label => true
  | .obj, .prop => true
  | .name, .label => true
  | .name, .prop => true
  | .num, .prop => true
  | .den, .prop => true
  | _, _ => false

/-- The kinds of entries that carry a flag. -/
def Flag.allowed : Flag → Kind → Bool
  | .onEdge, .label => true
  | .onEdge, .prop => true
  | .rat, .prop => true
  | .neg, .prop => true
  | _, _ => false

/-- Relation symbols, indexed by arity:
* `le x y` : the linear order of the universe;
* `kind k x` : `x` is an element of kind `k`;
* `bit f x p` : bit number (rank of) `p` of field `f` of entry `x` is `1`;
* `flag g x` : flag `g` of entry `x` is set. -/
inductive Rel : ℕ → Type
  | le : Rel 2
  | kind (k : Kind) : Rel 1
  | bit (f : Field) : Rel 2
  | flag (g : Flag) : Rel 1

/-- The relational vocabulary of encoded property graphs. -/
abbrev lang : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

/-- The symbol `le` of `lang`. -/
abbrev symLe : lang.Relations 2 := Rel.le

/-- The symbol `kind k` of `lang`. -/
abbrev symKind (k : Kind) : lang.Relations 1 := Rel.kind k

/-- The symbol `bit f` of `lang`. -/
abbrev symBit (f : Field) : lang.Relations 2 := Rel.bit f

/-- The symbol `flag g` of `lang`. -/
abbrev symFlag (g : Flag) : lang.Relations 1 := Rel.flag g

/-- The vocabulary for the fixed part `q`: the same for every data type and query. -/
abbrev L (_q : Problem.Param) : FirstOrder.Language.{0, 0} := lang

instance instIsRelational (q : Problem.Param) : (L q).IsRelational :=
  fun _ => (inferInstance : IsEmpty Empty)

/-! ## Reading a structure as a property graph -/

/-- The relations of the vocabulary other than the order, as Boolean functions on a type
`α`. -/
structure Reader (α : Type) where
  /-- `kind k x`. -/
  kind : Kind → α → Bool
  /-- `bit f x p`. -/
  bit : Field → α → α → Bool
  /-- `flag g x`. -/
  flag : Flag → α → Bool

/-- Pull a reader back along a map. -/
def Reader.comap {α β : Type} (r : Reader β) (f : α → β) : Reader α where
  kind k a := r.kind k (f a)
  bit g a b := r.bit g (f a) (f b)
  flag g a := r.flag g (f a)

/-- The number whose binary digits, least significant first, are read from the positions
`ps` by `b`. -/
def readNum {α : Type} (ps : List α) (b : α → Bool) : ℕ :=
  ps.foldr (fun p acc => (if b p then 1 else 0) + 2 * acc) 0

/-- The property graph read from the list `es` of elements, in order: the positions are
the elements of kind `pos`, in order of increasing place value; the node, edge, label and
property entries are the elements of the corresponding kinds, in order. -/
def readGraph {α : Type} (r : Reader α) (es : List α) : Problem.PropertyGraph :=
  let ps := es.filter (r.kind .pos)
  let num : Field → α → ℕ := fun f x => readNum ps (r.bit f x)
  let obj : α → Problem.Obj := fun x =>
    if r.flag .onEdge x then .edge (num .obj x) else .node (num .obj x)
  let code : α → Problem.ValueCode := fun x =>
    if r.flag .rat x then
      .rat (if r.flag .neg x then -(num .num x : ℤ) else (num .num x : ℤ)) (num .den x)
    else .nat (num .num x)
  { nodes := (es.filter (r.kind .node)).map (num .id)
    edges := (es.filter (r.kind .edge)).map fun x => (num .id x, num .src x, num .tgt x)
    labels := (es.filter (r.kind .label)).map fun x => (obj x, num .name x)
    props := (es.filter (r.kind .prop)).map fun x => (obj x, num .name x, code x) }

theorem readNum_map {α β : Type} (ps : List α) (f : α → β) (b : β → Bool) :
    readNum (ps.map f) b = readNum ps (b ∘ f) := by
  simp [readNum, List.foldr_map]

theorem readGraph_map {α β : Type} (r : Reader β) (f : α → β) (es : List α) :
    readGraph r (es.map f) = readGraph (r.comap f) es := by
  simp only [readGraph, Reader.comap, List.filter_map, List.map_map, readNum_map]
  rfl

/-! ## The encoding -/

/-- Elements of an encoded property graph: the `j`-th entry of a list, or the bit
position of place value `2 ^ p`. -/
inductive Cell : Type
  | node (j : ℕ)
  | edge (j : ℕ)
  | label (j : ℕ)
  | prop (j : ℕ)
  | pos (p : ℕ)
  deriving DecidableEq

/-- The kind of an element. -/
def Cell.kind : Cell → Kind
  | .node _ => .node
  | .edge _ => .edge
  | .label _ => .label
  | .prop _ => .prop
  | .pos _ => .pos

/-- Identifier of an object. -/
def objId : Problem.Obj → ℕ
  | .node n => n
  | .edge e => e

/-- Whether an object is an edge. -/
def objOnEdge : Problem.Obj → Bool
  | .node _ => false
  | .edge _ => true

/-- The number written in the `num` field of a value code. -/
def codeNum : Problem.ValueCode → ℕ
  | .nat n => n
  | .rat z _ => z.natAbs

/-- The number written in the `den` field of a value code. -/
def codeDen : Problem.ValueCode → ℕ
  | .nat _ => 0
  | .rat _ d => d

/-- The `rat` flag of a value code. -/
def codeRat : Problem.ValueCode → Bool
  | .nat _ => false
  | .rat _ _ => true

/-- The `neg` flag of a value code. -/
def codeNeg : Problem.ValueCode → Bool
  | .nat _ => false
  | .rat z _ => decide (z < 0)

/-- Default label entry. -/
def labelDefault : Problem.Obj × ℕ := (.node 0, 0)

/-- Default property entry. -/
def propDefault : Problem.Obj × ℕ × Problem.ValueCode := (.node 0, 0, .nat 0)

/-- The number written in field `f` of an element (`0` for fields an element does not
carry). -/
def fieldVal (G : Problem.Instance) : Field → Cell → ℕ
  | .id, .node j => G.nodes.getD j 0
  | .id, .edge j => (G.edges.getD j (0, 0, 0)).1
  | .src, .edge j => (G.edges.getD j (0, 0, 0)).2.1
  | .tgt, .edge j => (G.edges.getD j (0, 0, 0)).2.2
  | .obj, .label j => objId (G.labels.getD j labelDefault).1
  | .obj, .prop j => objId (G.props.getD j propDefault).1
  | .name, .label j => (G.labels.getD j labelDefault).2
  | .name, .prop j => (G.props.getD j propDefault).2.1
  | .num, .prop j => codeNum (G.props.getD j propDefault).2.2
  | .den, .prop j => codeDen (G.props.getD j propDefault).2.2
  | _, _ => 0

/-- The value of flag `g` of an element. -/
def flagVal (G : Problem.Instance) : Flag → Cell → Bool
  | .onEdge, .label j => objOnEdge (G.labels.getD j labelDefault).1
  | .onEdge, .prop j => objOnEdge (G.props.getD j propDefault).1
  | .rat, .prop j => codeRat (G.props.getD j propDefault).2.2
  | .neg, .prop j => codeNeg (G.props.getD j propDefault).2.2
  | _, _ => false

/-- Bit `p` of `n`, read at the position of place value `2 ^ p`. -/
def posBit (n : ℕ) : Cell → Bool
  | .pos p => n.testBit p
  | _ => false

/-- The relations of the encoding of `G`, on elements. -/
def cellReader (G : Problem.Instance) : Reader Cell where
  kind k c := decide (c.kind = k)
  bit f c := posBit (fieldVal G f c)
  flag g c := flagVal G g c

/-- The elements of the encoding of `G`, in order: the node entries, the edge entries,
the label entries, the property entries, then `Problem.size G` bit positions. -/
def cells (G : Problem.Instance) : List Cell :=
  (List.range G.nodes.length).map Cell.node ++
  (List.range G.edges.length).map Cell.edge ++
  (List.range G.labels.length).map Cell.label ++
  (List.range G.props.length).map Cell.prop ++
  (List.range (Problem.size G)).map Cell.pos

/-- The encoder: the relations of the encoding of `G`, on its universe
`Fin (cells G).length`, ordered as `Fin`. -/
def encRel (G : Problem.Instance) :
    ∀ {n : ℕ}, Rel n → (Fin n → Fin (cells G).length) → Bool
  | _, .le, x => decide (x 0 ≤ x 1)
  | _, .kind k, x => (cellReader G).kind k ((cells G).get (x 0))
  | _, .bit f, x => (cellReader G).bit f ((cells G).get (x 0)) ((cells G).get (x 1))
  | _, .flag g, x => (cellReader G).flag g ((cells G).get (x 0))

/-! ### Reading back an encoding -/

theorem foldr_testBit (P : ℕ) : ∀ n : ℕ, n < 2 ^ P →
    (List.range P).foldr (fun p acc => (if n.testBit p then 1 else 0) + 2 * acc) 0 = n := by
  induction P with
  | zero => intro n h; simp at h; simp [h]
  | succ P ih =>
    intro n h
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
    have h2 : n / 2 < 2 ^ P := by
      rw [pow_succ] at h; omega
    have := ih (n / 2) h2
    simp only [Nat.succ_eq_add_one, Nat.testBit_succ] at *
    rw [this, Nat.testBit_zero]
    by_cases hn : n % 2 = 1 <;> simp [hn] <;> omega

theorem readNum_pos (P n : ℕ) (h : n < 2 ^ P) :
    readNum ((List.range P).map Cell.pos) (posBit n) = n := by
  rw [readNum_map]
  exact foldr_testBit P n h

theorem map_range_eq {β : Type} (l : List β) (f : ℕ → β)
    (h : ∀ j (hj : j < l.length), f j = l[j]) : (List.range l.length).map f = l := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact h j h2

theorem lt_pow_of_natBits_le {n P : ℕ} (h : Problem.natBits n ≤ P) : n < 2 ^ P :=
  lt_of_lt_of_le (Nat.lt_size_self n)
    (Nat.pow_le_pow_right (by norm_num) (le_trans (le_max_right _ _) h))

theorem natBits_objId_le (o : Problem.Obj) : Problem.natBits (objId o) ≤ o.size := by
  cases o <;> simp [objId, Problem.Obj.size]

theorem natBits_codeNum_le (v : Problem.ValueCode) : Problem.natBits (codeNum v) ≤ v.size := by
  cases v
  · simp [codeNum, Problem.ValueCode.size]
  · simp only [codeNum, Problem.ValueCode.size, Problem.intBits]; omega

theorem natBits_codeDen_le (v : Problem.ValueCode) : Problem.natBits (codeDen v) ≤ v.size := by
  cases v
  · simp [codeDen, Problem.ValueCode.size, Problem.natBits]; omega
  · simp only [codeDen, Problem.ValueCode.size]; omega

section Bounds

variable (G : Problem.Instance)

theorem node_le_size {x : ℕ} (hx : x ∈ G.nodes) : Problem.natBits x ≤ Problem.size G := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := Problem.natBits) hx)
  simp only [Problem.size]; omega

theorem edge_le_size {e : ℕ × ℕ × ℕ} (he : e ∈ G.edges) :
    Problem.natBits e.1 + Problem.natBits e.2.1 + Problem.natBits e.2.2 ≤ Problem.size G := by
  have := List.le_sum_of_mem (List.mem_map_of_mem
    (f := fun e : ℕ × ℕ × ℕ => Problem.natBits e.1 + Problem.natBits e.2.1 +
      Problem.natBits e.2.2) he)
  simp only [Problem.size]; omega

theorem label_le_size {l : Problem.Obj × ℕ} (hl : l ∈ G.labels) :
    l.1.size + Problem.natBits l.2 ≤ Problem.size G := by
  have := List.le_sum_of_mem (List.mem_map_of_mem
    (f := fun l : Problem.Obj × ℕ => l.1.size + Problem.natBits l.2) hl)
  simp only [Problem.size]; omega

theorem prop_le_size {p : Problem.Obj × ℕ × Problem.ValueCode} (hp : p ∈ G.props) :
    p.1.size + Problem.natBits p.2.1 + p.2.2.size ≤ Problem.size G := by
  have := List.le_sum_of_mem (List.mem_map_of_mem
    (f := fun p : Problem.Obj × ℕ × Problem.ValueCode =>
      p.1.size + Problem.natBits p.2.1 + p.2.2.size) hp)
  simp only [Problem.size]; omega

end Bounds

theorem filter_cells (G : Problem.Instance) :
    ((cells G).filter ((cellReader G).kind .pos) = (List.range (Problem.size G)).map Cell.pos) ∧
    ((cells G).filter ((cellReader G).kind .node) = (List.range G.nodes.length).map Cell.node) ∧
    ((cells G).filter ((cellReader G).kind .edge) = (List.range G.edges.length).map Cell.edge) ∧
    ((cells G).filter ((cellReader G).kind .label) =
      (List.range G.labels.length).map Cell.label) ∧
    ((cells G).filter ((cellReader G).kind .prop) =
      (List.range G.props.length).map Cell.prop) := by
  simp [cells, cellReader, List.filter_append, List.filter_map, Function.comp_def, Cell.kind]

/-- Reading the elements of the encoding of `G`, in order, gives back `G`. -/
theorem readGraph_cells (G : Problem.Instance) : readGraph (cellReader G) (cells G) = G := by
  obtain ⟨hpos, hnode, hedge, hlabel, hprop⟩ := filter_cells G
  obtain ⟨nodes, edges, labels, props⟩ := G
  simp only [readGraph, hpos, hnode, hedge, hlabel, hprop, List.map_map]
  congr 1
  · apply map_range_eq
    intro j hj
    simp only [Function.comp_apply, cellReader, fieldVal]
    rw [List.getD_eq_getElem _ _ hj]
    exact readNum_pos _ _ (lt_pow_of_natBits_le (node_le_size _ (List.getElem_mem hj)))
  · apply map_range_eq
    intro j hj
    have hb := edge_le_size ⟨nodes, edges, labels, props⟩ (List.getElem_mem hj)
    simp only [Function.comp_apply, cellReader, fieldVal]
    rw [List.getD_eq_getElem _ _ hj]
    rw [readNum_pos _ _ (lt_pow_of_natBits_le (by omega)),
      readNum_pos _ _ (lt_pow_of_natBits_le (by omega)),
      readNum_pos _ _ (lt_pow_of_natBits_le (by omega))]
  · apply map_range_eq
    intro j hj
    have hb := label_le_size ⟨nodes, edges, labels, props⟩ (List.getElem_mem hj)
    have ho := natBits_objId_le (labels[j]).1
    simp only [Function.comp_apply, cellReader, fieldVal, flagVal,
      List.getD_eq_getElem _ _ hj]
    rw [readNum_pos _ _ (lt_pow_of_natBits_le (by omega)),
      readNum_pos _ _ (lt_pow_of_natBits_le (by omega))]
    obtain ⟨o, l⟩ := labels[j]
    cases o <;> rfl
  · apply map_range_eq
    intro j hj
    have hb := prop_le_size ⟨nodes, edges, labels, props⟩ (List.getElem_mem hj)
    have ho := natBits_objId_le (props[j]).1
    have hn := natBits_codeNum_le (props[j]).2.2
    have hd := natBits_codeDen_le (props[j]).2.2
    simp only [Function.comp_apply, cellReader, fieldVal, flagVal,
      List.getD_eq_getElem _ _ hj]
    rw [readNum_pos _ _ (lt_pow_of_natBits_le (by omega)),
      readNum_pos _ _ (lt_pow_of_natBits_le (by omega)),
      readNum_pos _ _ (lt_pow_of_natBits_le (by omega)),
      readNum_pos _ _ (lt_pow_of_natBits_le (by omega))]
    obtain ⟨o, k, v⟩ := props[j]
    cases o <;> cases v <;> simp [objOnEdge, objId, codeRat, codeNeg, codeNum, codeDen] <;>
      split_ifs with hz
    all_goals first
      | rw [abs_of_neg hz, neg_neg]
      | exact abs_of_nonneg (not_lt.mp hz)

theorem length_le_sum_map {α : Type} (l : List α) (f : α → ℕ) (hf : ∀ x, 1 ≤ f x) :
    l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; have := hf a; omega

theorem length_cells (G : Problem.Instance) :
    (cells G).length =
      G.nodes.length + G.edges.length + G.labels.length + G.props.length + Problem.size G := by
  simp [cells]; omega

theorem entries_le_size (G : Problem.Instance) :
    G.nodes.length + G.edges.length + G.labels.length + G.props.length ≤ Problem.size G := by
  have h1 := length_le_sum_map G.nodes Problem.natBits fun _ => le_max_left _ _
  have h2 := length_le_sum_map G.edges
    (fun e : ℕ × ℕ × ℕ =>
      Problem.natBits e.1 + Problem.natBits e.2.1 + Problem.natBits e.2.2)
    fun e => by have := le_max_left 1 (Nat.size e.1); simp only [Problem.natBits]; omega
  have h3 := length_le_sum_map G.labels
    (fun l : Problem.Obj × ℕ => l.1.size + Problem.natBits l.2)
    fun l => by cases l.1 <;> simp only [Problem.Obj.size] <;> omega
  have h4 := length_le_sum_map G.props
    (fun p : Problem.Obj × ℕ × Problem.ValueCode =>
      p.1.size + Problem.natBits p.2.1 + p.2.2.size)
    fun p => by cases p.1 <;> simp [Problem.Obj.size] <;> omega
  simp only [Problem.size]
  omega

/-- The encoding of a property graph `G`: the universe is `Fin (cells G).length` (one
element per list entry and `Problem.size G` bit positions), with the relations computed
by `encRel`. -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ G := Fin (cells G).length
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool G {_} R x := encRel G R x
  card_le := Encoding.linear_bound (c := 2) fun G => by
    have := entries_le_size G
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, length_cells]
    omega
  le_card := Encoding.linear_bound (c := 1) fun G => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, length_cells]
    omega

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

/-! ## The problem on finite structures -/

/-- `es` enumerates the type `α` in increasing order for `le`: it lists every element
exactly once, and `le` holds between two listed elements exactly when the first one does
not come after the second one. At most one list does so (`IsEnum.unique`). -/
def IsEnum {α : Type} (le : α → α → Prop) (es : List α) : Prop :=
  es.Nodup ∧ (∀ a, a ∈ es) ∧ ∀ i j : Fin es.length, (le es[i] es[j] ↔ i ≤ j)

instance {α : Type} [Fintype α] [DecidableEq α] (le : α → α → Prop) [DecidableRel le]
    (es : List α) : Decidable (IsEnum le es) := by
  unfold IsEnum; infer_instance

theorem IsEnum.le_iff {α : Type} {le : α → α → Prop} {es : List α} (h : IsEnum le es)
    {i j : ℕ} (hi : i < es.length) (hj : j < es.length) : le es[i] es[j] ↔ i ≤ j :=
  h.2.2 ⟨i, hi⟩ ⟨j, hj⟩

theorem IsEnum.unique {α : Type} {le : α → α → Prop} {es es' : List α} (h : IsEnum le es)
    (h' : IsEnum le es') : es = es' := by
  have pw : ∀ {l : List α}, IsEnum le l → l.Pairwise le := fun {l} hl =>
    List.pairwise_iff_getElem.mpr fun i j hi hj hij => (hl.le_iff hi hj).mpr (le_of_lt hij)
  refine List.Perm.eq_of_pairwise (fun a b ha _ hab hba => ?_) (pw h) (pw h')
    ((List.perm_ext_iff_of_nodup h.1 h'.1).mpr fun a => iff_of_true (h.2.1 a) (h'.2.1 a))
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (h.2.1 b)
  have := (h.le_iff hi hj).mp hab
  have := (h.le_iff hj hi).mp hba
  have : i = j := by omega
  subst this; rfl

/-- The order relation of a structure. -/
def LeRel (A : Type) [lang.Structure A] (a b : A) : Prop :=
  RelMap symLe ![a, b]

open Classical in
/-- The relations of a structure other than the order, as Boolean functions. -/
noncomputable def readerOf (A : Type) [lang.Structure A] : Reader A where
  kind k a := decide (RelMap (symKind k) ![a])
  bit f a b := decide (RelMap (symBit f) ![a, b])
  flag g a := decide (RelMap (symFlag g) ![a])

/-- The property graph represented by a structure `A`, read along an enumeration `es`
of `A` in increasing order. -/
noncomputable def graphOf (A : Type) [lang.Structure A] (es : List A) : Problem.Instance :=
  readGraph (readerOf A) es

theorem comp_vec1 {A B : Type} (f : A → B) (a : A) : f ∘ ![a] = ![f a] := by
  funext i; fin_cases i; rfl

theorem comp_vec2 {A B : Type} (f : A → B) (a b : A) : f ∘ ![a, b] = ![f a, f b] := by
  funext i; fin_cases i <;> rfl

theorem holds_of_equiv (q : Problem.Param) {A B : Type} [lang.Structure A] [lang.Structure B]
    (e : A ≃[lang] B)
    (h : ∃ es : List A, IsEnum (LeRel A) es ∧ Problem.IsYes q (graphOf A es)) :
    ∃ es : List B, IsEnum (LeRel B) es ∧ Problem.IsYes q (graphOf B es) := by
  obtain ⟨es, hes, hyes⟩ := h
  refine ⟨es.map e, ⟨hes.1.map e.injective, fun b => ?_, fun i j => ?_⟩, ?_⟩
  · exact List.mem_map.mpr ⟨e.symm b, hes.2.1 _, by simp⟩
  · simp only [Fin.getElem_fin, List.getElem_map, LeRel]
    rw [← comp_vec2, e.map_rel]
    exact hes.le_iff (by simpa using i.2) (by simpa using j.2)
  · have hr : (readerOf B).comap e = readerOf A := by
      simp only [Reader.comap, readerOf]
      congr 1
      · funext k a
        exact decide_eq_decide.mpr (by rw [← comp_vec1]; exact e.map_rel _ _)
      · funext f a b
        exact decide_eq_decide.mpr (by rw [← comp_vec2]; exact e.map_rel _ _)
      · funext g a
        exact decide_eq_decide.mpr (by rw [← comp_vec1]; exact e.map_rel _ _)
    rw [graphOf, readGraph_map, hr]
    exact hyes

/-- The problem on finite structures: some list `es` enumerates the structure in
increasing order for `le` (so `le` is a linear order, and `es` is unique), and the
property graph read from the structure along `es` (`graphOf`) is a yes-instance of
`Problem.IsYes q`. -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds A _ := ∃ es : List A, IsEnum (LeRel A) es ∧ Problem.IsYes q (graphOf A es)
  iso_invariant e := ⟨holds_of_equiv q e, holds_of_equiv q e.symm⟩

/-! ### The problem on encoded structures -/

theorem readGraph_finRange (G : Problem.Instance) :
    readGraph ((cellReader G).comap (cells G).get) (List.finRange (cells G).length) = G := by
  rw [← readGraph_map, List.map_get_finRange, readGraph_cells]

theorem readerOf_encoding (q : Problem.Param) (G : Problem.Instance) :
    readerOf ((encoding q).Univ G) = (cellReader G).comap (cells G).get := by
  simp only [readerOf, Reader.comap]
  congr 1
  · funext k a; exact Bool.decide_eq_true
  · funext f a b; exact Bool.decide_eq_true
  · funext g a; exact Bool.decide_eq_true

theorem isEnum_encoding (q : Problem.Param) (G : Problem.Instance) :
    IsEnum (LeRel ((encoding q).Univ G)) (List.finRange (cells G).length) := by
  refine ⟨List.nodup_finRange _, List.mem_finRange, fun i j => ?_⟩
  change decide ((List.finRange (cells G).length)[i.1] ≤ (List.finRange (cells G).length)[j.1])
    = true ↔ _
  rw [decide_eq_true_iff, List.getElem_finRange, List.getElem_finRange]
  exact Iff.rfl

theorem problem_encoding (q : Problem.Param) (G : Problem.Instance) :
    problem q ((encoding q).Univ G) ↔ Problem.IsYes q G := by
  have hg : graphOf ((encoding q).Univ G) (List.finRange (cells G).length) = G := by
    show readGraph (readerOf _) _ = G
    rw [readerOf_encoding]
    exact readGraph_finRange G
  constructor
  · rintro ⟨es, hes, hy⟩
    rw [hes.unique (isEnum_encoding q G), hg] at hy
    exact hy
  · intro hy
    exact ⟨_, isEnum_encoding q G, hg.symm ▸ hy⟩

/-! ## The decoder -/

/-- The order of a presented structure. -/
def presLe {q : Problem.Param} (S : FinPresentation (L q)) (a b : Fin S.card) : Prop :=
  S.relBool symLe ![a, b] = true

instance {q : Problem.Param} (S : FinPresentation (L q)) : DecidableRel (presLe S) :=
  fun a b => inferInstanceAs (Decidable (S.relBool symLe ![a, b] = true))

/-- The relations of a presented structure other than the order. -/
def presReader {q : Problem.Param} (S : FinPresentation (L q)) : Reader (Fin S.card) where
  kind k a := S.relBool (symKind k) ![a]
  bit f a b := S.relBool (symBit f) ![a, b]
  flag g a := S.relBool (symFlag g) ![a]

/-- The elements of a presented structure, sorted by its order. -/
def presEnum {q : Problem.Param} (S : FinPresentation (L q)) : List (Fin S.card) :=
  (List.finRange S.card).insertionSort (presLe S)

/-- A list that is not a well-formed property graph: its only edge has endpoints that
are not nodes. -/
def junkGraph : Problem.Instance := ⟨[], [(0, 0, 0)], [], []⟩

/-- The decoder: sort the elements of the presented structure by its order `le`; when the
sorted list enumerates the structure in increasing order for `le`, return the property
graph read along it, and otherwise `junkGraph`. -/
def decode (q : Problem.Param) (S : FinPresentation (L q)) : Option Problem.Instance :=
  if IsEnum (presLe S) (presEnum S) then some (readGraph (presReader S) (presEnum S))
  else some junkGraph

theorem not_isYes_junkGraph (q : Problem.Param) : ¬ Problem.IsYes q junkGraph := by
  rintro ⟨⟨_, h, _⟩, _⟩
  simpa [junkGraph] using h 0 0 0

theorem insertionSort_eq_of_isEnum {α : Type} {le : α → α → Prop} [DecidableRel le]
    {es l : List α} (h : IsEnum le es) (hl : l.Nodup) (hall : ∀ a, a ∈ l) :
    l.insertionSort le = es := by
  have idx : ∀ a, ∃ i, ∃ hi : i < es.length, es[i] = a := fun a =>
    List.getElem_of_mem (h.2.1 a)
  have htot : Std.Total le := ⟨fun a b => by
    obtain ⟨i, hi, rfl⟩ := idx a
    obtain ⟨j, hj, rfl⟩ := idx b
    rcases le_total i j with hij | hji
    · exact Or.inl ((h.le_iff hi hj).mpr hij)
    · exact Or.inr ((h.le_iff hj hi).mpr hji)⟩
  have htrans : IsTrans α le := ⟨fun a b c hab hbc => by
    obtain ⟨i, hi, rfl⟩ := idx a
    obtain ⟨j, hj, rfl⟩ := idx b
    obtain ⟨k, hk, rfl⟩ := idx c
    exact (h.le_iff hi hk).mpr (le_trans ((h.le_iff hi hj).mp hab) ((h.le_iff hj hk).mp hbc))⟩
  refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => ?_) (List.pairwise_insertionSort le l)
    (List.pairwise_iff_getElem.mpr fun i j hi hj hij => (h.le_iff hi hj).mpr (le_of_lt hij))
    ((List.perm_insertionSort le l).trans
      ((List.perm_ext_iff_of_nodup hl h.1).mpr fun a => iff_of_true (hall a) (h.2.1 a)))
  obtain ⟨i, hi, rfl⟩ := idx a
  obtain ⟨j, hj, rfl⟩ := idx b
  have := (h.le_iff hi hj).mp hab
  have := (h.le_iff hj hi).mp hba
  have : i = j := by omega
  subst this; rfl

theorem readerOf_pres {q : Problem.Param} (S : FinPresentation (L q)) :
    readerOf (Fin S.card) = presReader S := by
  simp only [readerOf, presReader]
  congr 1
  · funext k a; exact Bool.decide_eq_true
  · funext f a b; exact Bool.decide_eq_true
  · funext g a; exact Bool.decide_eq_true

theorem decode_sound (q : Problem.Param) (S : FinPresentation (L q)) (G : Problem.Instance)
    (hG : G ∈ decode q S) : Problem.IsYes q G ↔ problem q (Fin S.card) := by
  have hle : LeRel (Fin S.card) = presLe S := rfl
  change Problem.IsYes q G ↔ ∃ es : List (Fin S.card), IsEnum (LeRel (Fin S.card)) es ∧
    Problem.IsYes q (graphOf (Fin S.card) es)
  rw [hle]
  unfold decode at hG
  split_ifs at hG with h
  · cases Option.some_injective _ hG
    constructor
    · intro hy
      exact ⟨_, h, by rw [graphOf, readerOf_pres]; exact hy⟩
    · rintro ⟨es, hes, hy⟩
      rw [← hes.unique h, graphOf, readerOf_pres] at *
      exact hy
  · cases Option.some_injective _ hG
    refine iff_of_false (not_isYes_junkGraph q) ?_
    rintro ⟨es, hes, -⟩
    apply h
    rw [presEnum, insertionSort_eq_of_isEnum hes (List.nodup_finRange _) List.mem_finRange]
    exact hes

/-! ## Well-formedness -/

/-- Well-formedness of a structure, as a first-order sentence:
* `le` is a linear order (reflexive, antisymmetric, transitive, total);
* every element has exactly one kind;
* the kinds come in blocks, in the order node, edge, label, property, position;
* `bit f x p` only holds when `p` is a position and `x` an entry of a kind carrying the
  field `f` (`Field.allowed`);
* a flag is only set on an entry of a kind carrying it (`Flag.allowed`);
* the `neg` flag and the bits of the `den` field only occur on `rat` value codes. -/
noncomputable def wfSentence (q : Problem.Param) : (L q).Sentence :=
  fo% (∀ x, symLe(x, x)) ∧
    (∀ x y, symLe(x, y) ∧ symLe(y, x) → x ≐ y) ∧
    (∀ x y z, symLe(x, y) ∧ symLe(y, z) → symLe(x, z)) ∧
    (∀ x y, symLe(x, y) ∨ symLe(y, x)) ∧
    (∀ x, ⋁ k : Kind, (symKind k)(x)) ∧
    (∀ x, ⋀ p : {p : Kind × Kind // p.1 ≠ p.2},
      ¬ ((symKind p.1.1)(x) ∧ (symKind p.1.2)(x))) ∧
    (∀ x y, ⋀ p : {p : Kind × Kind // p.1.rank < p.2.rank},
      (symKind p.1.1)(x) ∧ (symKind p.1.2)(y) → symLe(x, y)) ∧
    (∀ x y, ⋀ f : Field, (symBit f)(x, y) →
      (symKind Kind.pos)(y) ∧ ⋁ k : {k : Kind // f.allowed k}, (symKind k.1)(x)) ∧
    (∀ x, ⋀ g : Flag, (symFlag g)(x) →
      ⋁ k : {k : Kind // g.allowed k}, (symKind k.1)(x)) ∧
    (∀ x, (symFlag Flag.neg)(x) → (symFlag Flag.rat)(x)) ∧
    (∀ x y, (symBit Field.den)(x, y) → (symFlag Flag.rat)(x))

/-- The well-formed structures. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

section EncodedRelations

variable {q : Problem.Param} {G : Problem.Instance}

theorem enc_le (a b : (encoding q).Univ G) :
    RelMap symLe ![a, b] ↔
      (show Fin (cells G).length from a) ≤ (show Fin (cells G).length from b) :=
  decide_eq_true_iff

theorem enc_kind (k : Kind) (a : (encoding q).Univ G) :
    RelMap (symKind k) ![a] ↔ ((cells G).get a).kind = k :=
  decide_eq_true_iff

theorem enc_bit (f : Field) (a b : (encoding q).Univ G) :
    RelMap (symBit f) ![a, b] ↔
      posBit (fieldVal G f ((cells G).get a)) ((cells G).get b) = true :=
  Iff.rfl

theorem enc_flag (g : Flag) (a : (encoding q).Univ G) :
    RelMap (symFlag g) ![a] ↔ flagVal G g ((cells G).get a) = true :=
  Iff.rfl

end EncodedRelations

theorem cells_pairwise (G : Problem.Instance) :
    (cells G).Pairwise (fun c c' => c.kind.rank ≤ c'.kind.rank) := by
  have ht : ∀ n, (List.range n).Pairwise (fun _ _ => True) := fun _ =>
    List.pairwise_of_forall fun _ _ => trivial
  simp only [cells, List.pairwise_append, List.pairwise_map, Cell.kind, Kind.rank, le_refl, ht,
    List.mem_append, List.mem_map, List.mem_range, true_and]
  aesop

theorem cells_rank (G : Problem.Instance) (i j : Fin (cells G).length)
    (h : ((cells G).get i).kind.rank < ((cells G).get j).kind.rank) : i ≤ j := by
  by_contra hji
  have := List.pairwise_iff_getElem.mp (cells_pairwise G) j i j.2 i.2 (by omega)
  simp only [List.get_eq_getElem] at h
  omega

theorem posBit_true {n : ℕ} {c : Cell} (h : posBit n c = true) : c.kind = .pos ∧ n ≠ 0 := by
  cases c <;> simp_all [posBit, Cell.kind]
  rintro rfl
  simp at h

theorem fieldVal_allowed (G : Problem.Instance) (f : Field) (c : Cell) (h : fieldVal G f c ≠ 0) :
    f.allowed c.kind = true := by
  cases f <;> cases c <;> simp_all [fieldVal, Field.allowed, Cell.kind]

theorem flagVal_allowed (G : Problem.Instance) (g : Flag) (c : Cell) (h : flagVal G g c = true) :
    g.allowed c.kind = true := by
  cases g <;> cases c <;> simp_all [flagVal, Flag.allowed, Cell.kind]

theorem flagVal_neg (G : Problem.Instance) (c : Cell) (h : flagVal G .neg c = true) :
    flagVal G .rat c = true := by
  cases c <;> simp only [flagVal, Bool.false_eq_true] at h ⊢
  generalize (G.props.getD _ propDefault).2.2 = v at h ⊢
  cases v <;> simp_all [codeNeg, codeRat]

theorem fieldVal_den (G : Problem.Instance) (c : Cell) (h : fieldVal G .den c ≠ 0) :
    flagVal G .rat c = true := by
  cases c <;> simp only [fieldVal, flagVal, ne_eq, not_true_eq_false] at h ⊢
  generalize (G.props.getD _ propDefault).2.2 = v at h ⊢
  cases v <;> simp_all [codeDen, codeRat]

/-- Every encoded structure is well-formed. -/
theorem wellFormed_encoding (q : Problem.Param) (G : Problem.Instance) :
    wellFormed q ((encoding q).Univ G) := by
  simp only [wellFormed, DecisionProblem.ofSentence_holds, wfSentence, Sentence.Realize,
    Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₁,
    Formula.realize_rel₂, Formula.realize_equal, Formula.realize_sup, Formula.realize_iInf,
    Formula.realize_iSup, Formula.realize_not, Term.realize_var, Sum.elim_inr,
    enc_le, enc_kind, enc_bit, enc_flag]
  refine ⟨fun i => le_refl (α := Fin (cells G).length) _,
    fun i h => le_antisymm (α := Fin (cells G).length) h.1 h.2,
    fun i h => le_trans (α := Fin (cells G).length) h.1 h.2,
    fun i => le_total (α := Fin (cells G).length) _ _, fun i => ⟨_, rfl⟩,
    fun i p h => p.2 (h.1.symm.trans h.2),
    fun i p h => cells_rank G _ _ (by rw [h.1, h.2]; exact p.2), fun i f h => ?_,
    fun i g h => ⟨⟨_, flagVal_allowed G g _ h⟩, rfl⟩, fun i h => flagVal_neg G _ h,
    fun i h => fieldVal_den G _ (posBit_true h).2⟩
  exact ⟨(posBit_true h).1, ⟨_, fieldVal_allowed G f _ (posBit_true h).2⟩, rfl⟩

/-! ## Faithfulness and decoding -/

/-- The encoding is faithful: a property graph is a yes-instance exactly when its
encoding is well-formed and a yes-instance of `problem q`. -/
theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := fun G =>
  ⟨fun h => ⟨wellFormed_encoding q G, (problem_encoding q G).mpr h⟩,
    fun h => (problem_encoding q G).mp h.2⟩

/-- The decoding of presented structures into property graphs (`decode`). -/
def decoding (q : Problem.Param) :
    Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode q
  sound := decode_sound q
  total S _ _ := by unfold decode; split <;> rfl

end Spec

/-- Theorem 4.3, restrictor-free case: for every data type `M` and every Boolean
restrictor-free query `Q`, evaluation is in NL, and it is NL-hard for some `M` and `Q`. -/
def MainStatement : Prop :=
  (∀ q, (Spec.wellFormed q ⊓ Spec.problem q) ∈ DescriptiveComplexity.NL) ∧
  (∃ q, DescriptiveComplexity.NL.Hard (Spec.wellFormed q ⊓ Spec.problem q))
