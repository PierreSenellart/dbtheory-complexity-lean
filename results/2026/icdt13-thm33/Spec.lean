import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.LogSpace
import DescriptiveComplexity.Numbers.BinRel

/-!
# Evaluation of restrictor-free GQL queries, on finite structures

The instances of `Problem.IsYes q` (a property graph given by four lists, and a
candidate tuple) are encoded as finite structures of the vocabulary
`FirstOrder.Language.propGraph`:

* one element per *entry* of each of the five lists of an instance (node identifiers,
  edge triples, property triples, label pairs, components of the candidate tuple),
  marked by the unary relations `node`, `edge`, `prop`, `label`, `comp`;
* one element per *bit position*, marked by `posn`;
* a linear order `le` on the whole universe, which orders the entries of each list as
  in the list, and gives each bit position its place value (its rank among the
  positions);
* three binary relations `bitA`, `bitB`, `bitC`: `bitA x p` says that the first number
  of the entry `x` has bit `1` at the position `p`, and similarly for the second and
  third numbers;
* two unary tags: `isEdge x` (the object of a property or label entry, or the value of a
  tuple component, is an edge) and `isData x` (the value of a tuple component is a
  property value); untagged objects and values are nodes.

All numbers are written in binary, as the declared size `Problem.size` counts their bit
length. The problem on structures lists the elements of the structure along `le` and
reads the instance back from the relations (`Spec.read`).
-/

namespace FirstOrder

namespace Language

/-- The relational language of encoded GQL evaluation instances: five kinds of list
entries, bit positions, a linear order, the bits of the (up to three) numbers of each
entry, and two tags giving the sort of an object or value. -/
fo_language propGraph with pg where
  /-- `node x`: `x` is an entry of the list of node identifiers. -/
  node : 1
  /-- `edge x`: `x` is an entry of the list of edge triples `(e, src(e), tgt(e))`. -/
  edge : 1
  /-- `prop x`: `x` is an entry of the list of property triples `(o, k, v)`. -/
  prop : 1
  /-- `label x`: `x` is an entry of the list of label pairs `(o, ℓ)`. -/
  label : 1
  /-- `comp x`: `x` is a component of the candidate tuple. -/
  comp : 1
  /-- `posn p`: `p` is a bit position. -/
  posn : 1
  /-- `le x y`: the linear order of the universe. -/
  le : 2
  /-- `bitA x p`: the first number of the entry `x` has bit `1` at the position `p`. -/
  bitA : 2
  /-- `bitB x p`: the second number of the entry `x` has bit `1` at the position `p`. -/
  bitB : 2
  /-- `bitC x p`: the third number of the entry `x` has bit `1` at the position `p`. -/
  bitC : 2
  /-- `isEdge x`: the object of the property or label entry `x`, or the value of the
  tuple component `x`, is an edge. -/
  isEdge : 1
  /-- `isData x`: the value of the tuple component `x` is a property value. -/
  isData : 1

end Language

end FirstOrder

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-- The vocabulary (the same for every query). -/
abbrev L (_q : Problem.Param) : Language := Language.propGraph

instance (q : Problem.Param) : (L q).IsRelational := inferInstanceAs Language.propGraph.IsRelational

/-! ## Reading an instance off a listing of the elements -/

/-- The number written by a list of bits, least significant bit first. -/
def ofBits : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * ofBits bs

/-- The graph object of sort `edge` if the tag is set, `node` otherwise. -/
def readObj (e : Bool) (n : ℕ) : Problem.Obj := if e then .edge n else .node n

/-- The value of sort `edge` if the first tag is set, `data` if only the second one is,
`node` otherwise. -/
def readValue (e d : Bool) (n : ℕ) : Problem.Value :=
  if e then .edge n else if d then .data n else .node n

section Read

variable {α : Type} (rel : ∀ {n}, Language.propGraph.Relations n → (Fin n → α) → Bool)

/-- The bit positions of a listing, in the order of the listing. -/
def positions (els : List α) : List α := els.filter fun p => rel pgPosn ![p]

/-- The number given by the bits `R x p` at the positions of the listing, the `i`-th
position having place value `2 ^ i`. -/
def readNum (els : List α) (R : Language.propGraph.Relations 2) (x : α) : ℕ :=
  ofBits ((positions rel els).map fun p => rel R ![x, p])

/-- The entries of a listing of a given kind, in the order of the listing. -/
def ofKind (els : List α) (K : Language.propGraph.Relations 1) : List α :=
  els.filter fun x => rel K ![x]

/-- The instance read off a listing `els` of the elements of a structure whose relations
are given by `rel`: each list of the instance is the list of entries of the
corresponding kind, in the order of the listing, and the numbers of each entry are read
in binary from the bit relations. -/
def read (els : List α) : Problem.Instance where
  graph :=
    { nodes := (ofKind rel els pgNode).map fun x => readNum rel els pgBitA x
      edges := (ofKind rel els pgEdge).map fun x =>
        (readNum rel els pgBitA x, readNum rel els pgBitB x, readNum rel els pgBitC x)
      props := (ofKind rel els pgProp).map fun x =>
        (readObj (rel pgIsEdge ![x]) (readNum rel els pgBitA x),
          readNum rel els pgBitB x, readNum rel els pgBitC x)
      labels := (ofKind rel els pgLabel).map fun x =>
        (readObj (rel pgIsEdge ![x]) (readNum rel els pgBitA x), readNum rel els pgBitB x) }
  tuple := (ofKind rel els pgComp).map fun x =>
    readValue (rel pgIsEdge ![x]) (rel pgIsData ![x]) (readNum rel els pgBitA x)

end Read

/-- Reading commutes with renaming the elements along a map preserving the relations. -/
theorem read_map {α β : Type} (relA : ∀ {n}, Language.propGraph.Relations n → (Fin n → α) → Bool)
    (relB : ∀ {n}, Language.propGraph.Relations n → (Fin n → β) → Bool) (f : α → β)
    (h : ∀ {n} (R : Language.propGraph.Relations n) (x : Fin n → α), relB R (f ∘ x) = relA R x)
    (els : List α) : read relB (els.map f) = read relA els := by
  have h1 : ∀ (R : Language.propGraph.Relations 1) (x : α), relB R ![f x] = relA R ![x] := by
    intro R x
    rw [← h R ![x] ]
    congr 1
    ext i
    fin_cases i
    rfl
  have h2 : ∀ (R : Language.propGraph.Relations 2) (x y : α),
      relB R ![f x, f y] = relA R ![x, y] := by
    intro R x y
    rw [← h R ![x, y] ]
    congr 1
    ext i
    fin_cases i <;> rfl
  have hpos : positions relB (els.map f) = (positions relA els).map f := by
    simp only [positions, List.filter_map]
    congr 1
    apply List.filter_congr
    intro x _
    simp [h1]
  have hnum : ∀ R x, readNum relB (els.map f) R (f x) = readNum relA els R x := by
    intro R x
    simp only [readNum, hpos, List.map_map]
    congr 2
    funext p
    simp [h2]
  have hkind : ∀ K, ofKind relB (els.map f) K = (ofKind relA els K).map f := by
    intro K
    simp only [ofKind, List.filter_map]
    congr 1
    apply List.filter_congr
    intro x _
    simp [h1]
  simp only [read, hkind, List.map_map, Function.comp_def, hnum, h1]

/-! ## The problem on finite structures -/

section Structure

variable (A : Type) [Language.propGraph.Structure A]

open Classical in
/-- The relations of a structure, as Boolean functions. -/
noncomputable def relOf : ∀ {n}, Language.propGraph.Relations n → (Fin n → A) → Bool :=
  fun R x => decide (RelMap R x)

/-- A listing of a structure: a list of all its elements, without repetition, sorted by
the relation `le`. When `le` is a linear order, a finite structure has exactly one
listing. -/
def IsListing (l : List A) : Prop :=
  l.Nodup ∧ (∀ a, a ∈ l) ∧ l.Pairwise fun a b => RelMap pgLe ![a, b]

/-- The yes-instances on structures: the instance read off some listing of the structure
is a yes-instance of `Problem.IsYes q`. -/
def Holds (q : Problem.Param) : Prop :=
  ∃ l : List A, IsListing A l ∧ Problem.IsYes q (read (relOf A) l)

end Structure

theorem relOf_equiv {A B : Type} [Language.propGraph.Structure A] [Language.propGraph.Structure B]
    (e : A ≃[Language.propGraph] B) {n} (R : Language.propGraph.Relations n) (x : Fin n → A) :
    relOf B R (e ∘ x) = relOf A R x := by
  unfold relOf
  exact decide_eq_decide.mpr (e.map_rel R x)

theorem isListing_map {A B : Type} [Language.propGraph.Structure A]
    [Language.propGraph.Structure B] (e : A ≃[Language.propGraph] B) {l : List A}
    (hl : IsListing A l) : IsListing B (l.map e) := by
  obtain ⟨hnd, hall, hsort⟩ := hl
  refine ⟨hnd.map e.injective, fun b => ?_, ?_⟩
  · exact List.mem_map.mpr ⟨e.symm b, hall _, by simp⟩
  · rw [List.pairwise_map]
    refine hsort.imp fun {a b} hab => ?_
    have := e.map_rel pgLe ![a, b]
    rw [show (e : A → B) ∘ ![a, b] = ![e a, e b] by ext i; fin_cases i <;> rfl] at this
    exact this.mpr hab

theorem holds_of_equiv {A B : Type} [Language.propGraph.Structure A]
    [Language.propGraph.Structure B] (e : A ≃[Language.propGraph] B) (q : Problem.Param)
    (h : Holds A q) : Holds B q := by
  obtain ⟨l, hl, hy⟩ := h
  refine ⟨l.map e, isListing_map e hl, ?_⟩
  rwa [read_map (relOf A) (relOf B) e (fun R x => relOf_equiv e R x)]

/-- The evaluation problem for the query `q`, on finite structures. -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds := fun A _ => Holds A q
  iso_invariant := fun e => ⟨holds_of_equiv e q, holds_of_equiv e.symm q⟩

/-! ## The encoding -/

/-- An entry of one of the five lists of an instance. -/
inductive Entry where
  /-- A node identifier. -/
  | node (n : ℕ)
  /-- An edge triple `(e, src(e), tgt(e))`. -/
  | edge (e s t : ℕ)
  /-- A property triple `(o, k, v)`. -/
  | prop (o : Problem.Obj) (k v : ℕ)
  /-- A label pair `(o, ℓ)`. -/
  | label (o : Problem.Obj) (l : ℕ)
  /-- A component of the candidate tuple. -/
  | comp (v : Problem.Value)
  deriving DecidableEq

/-- The identifier of a graph object. -/
def objId : Problem.Obj → ℕ
  | .node n => n
  | .edge e => e

/-- The identifier, or property value, carried by a value. -/
def valueId : Problem.Value → ℕ
  | .node n => n
  | .edge e => e
  | .data v => v

namespace Entry

/-- Whether the entry is of the kind marked by the unary relation `K`. -/
def isKind : Entry → Language.propGraph.Relations 1 → Bool
  | .node _, .node => true
  | .edge .., .edge => true
  | .prop .., .prop => true
  | .label .., .label => true
  | .comp _, .comp => true
  | _, _ => false

/-- The first number of an entry. -/
def numA : Entry → ℕ
  | .node n => n
  | .edge e _ _ => e
  | .prop o _ _ => objId o
  | .label o _ => objId o
  | .comp v => valueId v

/-- The second number of an entry (`0`, with no bit set, when there is none). -/
def numB : Entry → ℕ
  | .edge _ s _ => s
  | .prop _ k _ => k
  | .label _ l => l
  | _ => 0

/-- The third number of an entry (`0`, with no bit set, when there is none). -/
def numC : Entry → ℕ
  | .edge _ _ t => t
  | .prop _ _ v => v
  | _ => 0

/-- The object or value of the entry is an edge. -/
def tagEdge : Entry → Bool
  | .prop (.edge _) _ _ => true
  | .label (.edge _) _ => true
  | .comp (.edge _) => true
  | _ => false

/-- The value of the entry is a property value. -/
def tagData : Entry → Bool
  | .comp (.data _) => true
  | _ => false

end Entry

/-- The entries of an instance: its nodes, edges, properties, labels and tuple
components, in this order and each list in its own order. -/
def entries (I : Problem.Instance) : List Entry :=
  I.graph.nodes.map Entry.node ++
  I.graph.edges.map (fun r => Entry.edge r.1 r.2.1 r.2.2) ++
  I.graph.props.map (fun r => Entry.prop r.1 r.2.1 r.2.2) ++
  I.graph.labels.map (fun r => Entry.label r.1 r.2) ++
  I.tuple.map Entry.comp

/-- The universe of an encoded instance: its entries, then `Problem.size I` bit
positions. -/
abbrev Univ (I : Problem.Instance) : Type := Fin (entries I).length ⊕ Fin (Problem.size I)

/-- The order of an encoded instance: the entries in the order of `entries`, then the
bit positions by increasing place value. -/
def leB {I : Problem.Instance} : Univ I → Univ I → Bool
  | .inl i, .inl j => decide (i ≤ j)
  | .inl _, .inr _ => true
  | .inr _, .inl _ => false
  | .inr p, .inr p' => decide (p ≤ p')

/-- The kind of an element of an encoded instance (positions are of no entry kind). -/
def kindAt {I : Problem.Instance} (K : Language.propGraph.Relations 1) : Univ I → Bool
  | .inl i => ((entries I).get i).isKind K
  | .inr _ => false

/-- The bits of a number of the entries of an encoded instance. -/
def bitAt {I : Problem.Instance} (f : Entry → ℕ) : Univ I → Univ I → Bool
  | .inl i, .inr p => (f ((entries I).get i)).testBit p
  | _, _ => false

/-- A tag of the entries of an encoded instance. -/
def tagAt {I : Problem.Instance} (f : Entry → Bool) : Univ I → Bool
  | .inl i => f ((entries I).get i)
  | .inr _ => false

/-- The encoder: the relations of the structure encoding an instance. -/
def relBool (I : Problem.Instance) {n : ℕ} (R : Language.propGraph.Relations n) :
    (Fin n → Univ I) → Bool :=
  match n, R with
  | _, .node => fun x => kindAt pgNode (x 0)
  | _, .edge => fun x => kindAt pgEdge (x 0)
  | _, .prop => fun x => kindAt pgProp (x 0)
  | _, .label => fun x => kindAt pgLabel (x 0)
  | _, .comp => fun x => kindAt pgComp (x 0)
  | _, .posn => fun x => (x 0).isRight
  | _, .le => fun x => leB (x 0) (x 1)
  | _, .bitA => fun x => bitAt Entry.numA (x 0) (x 1)
  | _, .bitB => fun x => bitAt Entry.numB (x 0) (x 1)
  | _, .bitC => fun x => bitAt Entry.numC (x 0) (x 1)
  | _, .isEdge => fun x => tagAt Entry.tagEdge (x 0)
  | _, .isData => fun x => tagAt Entry.tagData (x 0)

theorem length_le_sum_map {β : Type} (l : List β) (f : β → ℕ) (hf : ∀ b, 1 ≤ f b) :
    l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; have := hf b; omega

theorem length_entries_le (I : Problem.Instance) : (entries I).length ≤ Problem.size I := by
  have h1 := length_le_sum_map I.graph.nodes (fun n => 1 + Problem.bits n) (fun _ => by omega)
  have h2 := length_le_sum_map I.graph.edges
    (fun r => 1 + Problem.bits r.1 + Problem.bits r.2.1 + Problem.bits r.2.2) (fun _ => by omega)
  have h3 := length_le_sum_map I.graph.props
    (fun r => 1 + r.1.size + Problem.bits r.2.1 + Problem.bits r.2.2) (fun _ => by omega)
  have h4 := length_le_sum_map I.graph.labels
    (fun r => 1 + r.1.size + Problem.bits r.2) (fun _ => by omega)
  have h5 := length_le_sum_map I.tuple (fun v => 1 + v.size) (fun _ => by omega)
  simp only [entries, List.length_append, List.length_map]
  unfold Problem.size
  omega

/-- The encoding of the instances of the evaluation problem. -/
def encoding (_q : Problem.Param) : Encoding (L _q) Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R => relBool I R
  card_le := Encoding.linear_bound (c := 2) fun I => by
    have := length_entries_le I
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    omega

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

/-! ## Reading an encoded instance back -/

theorem ofBits_testBit (B n : ℕ) : ofBits ((List.range B).map n.testBit) = n % 2 ^ B := by
  induction B generalizing n with
  | zero => simp [ofBits, Nat.mod_one]
  | succ B ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [ofBits]
    have h : (n.testBit ∘ Nat.succ) = (n / 2).testBit := by
      funext i; simp [Nat.testBit_div_two]
    rw [h, ih, Nat.testBit_zero, pow_succ', Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1 <;> simp [*]

/-- The listing of an encoded instance: its entries, then its bit positions. -/
def listing (I : Problem.Instance) : List (Univ I) :=
  (List.finRange (entries I).length).map Sum.inl ++ (List.finRange (Problem.size I)).map Sum.inr

/-- The instance read off a list of entries, its numbers taken modulo `2 ^ B`. -/
def readEntries (B : ℕ) (es : List Entry) : Problem.Instance where
  graph :=
    { nodes := (es.filter (·.isKind pgNode)).map fun e => e.numA % 2 ^ B
      edges := (es.filter (·.isKind pgEdge)).map fun e =>
        (e.numA % 2 ^ B, e.numB % 2 ^ B, e.numC % 2 ^ B)
      props := (es.filter (·.isKind pgProp)).map fun e =>
        (readObj e.tagEdge (e.numA % 2 ^ B), e.numB % 2 ^ B, e.numC % 2 ^ B)
      labels := (es.filter (·.isKind pgLabel)).map fun e =>
        (readObj e.tagEdge (e.numA % 2 ^ B), e.numB % 2 ^ B) }
  tuple := (es.filter (·.isKind pgComp)).map fun e =>
    readValue e.tagEdge e.tagData (e.numA % 2 ^ B)

theorem positions_listing (I : Problem.Instance) :
    positions (relBool I) (listing I) = (List.finRange (Problem.size I)).map Sum.inr := by
  simp [positions, listing, List.filter_append, List.filter_map, relBool, Function.comp_def]

theorem filter_map_get {β : Type} (es : List Entry) (K : Language.propGraph.Relations 1)
    (g : Entry → β) :
    (es.filter (·.isKind K)).map g =
      ((List.finRange es.length).filter (fun i => (es.get i).isKind K)).map
        (fun i => g (es.get i)) := by
  conv_lhs => rw [← List.map_get_finRange es]
  rw [List.filter_map, List.map_map]
  rfl

theorem readNum_listing (I : Problem.Instance) (R : Language.propGraph.Relations 2)
    (f : Entry → ℕ)
    (hR : ∀ i p, relBool I R ![Sum.inl i, Sum.inr p] = (f ((entries I).get i)).testBit p)
    (i : Fin (entries I).length) :
    readNum (relBool I) (listing I) R (Sum.inl i) = f ((entries I).get i) % 2 ^ Problem.size I := by
  rw [readNum, positions_listing, List.map_map, ← ofBits_testBit, ← List.map_coe_finRange_eq_range,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  exact hR i p

theorem ofKind_listing (I : Problem.Instance) (K : Language.propGraph.Relations 1)
    (hK : ∀ x, relBool I K ![x] = kindAt K x) :
    ofKind (relBool I) (listing I) K =
      ((List.finRange (entries I).length).filter
        (fun i => ((entries I).get i).isKind K)).map Sum.inl := by
  simp [ofKind, listing, List.filter_append, List.filter_map, Function.comp_def, hK, kindAt]

theorem read_listing (I : Problem.Instance) :
    read (relBool I) (listing I) = readEntries (Problem.size I) (entries I) := by
  have hA := readNum_listing I pgBitA Entry.numA (fun _ _ => rfl)
  have hB := readNum_listing I pgBitB Entry.numB (fun _ _ => rfl)
  have hC := readNum_listing I pgBitC Entry.numC (fun _ _ => rfl)
  have hE : ∀ i, relBool I pgIsEdge ![Sum.inl i] = ((entries I).get i).tagEdge := fun _ => rfl
  have hD : ∀ i, relBool I pgIsData ![Sum.inl i] = ((entries I).get i).tagData := fun _ => rfl
  simp only [readEntries, filter_map_get, read, ofKind_listing I pgNode (fun _ => rfl),
    ofKind_listing I pgEdge (fun _ => rfl), ofKind_listing I pgProp (fun _ => rfl),
    ofKind_listing I pgLabel (fun _ => rfl), ofKind_listing I pgComp (fun _ => rfl), List.map_map,
    Function.comp_def, hA, hB, hC, hE, hD]

theorem readEntries_entries (I : Problem.Instance) (B : ℕ)
    (hn : ∀ n ∈ I.graph.nodes, n < 2 ^ B)
    (he : ∀ r ∈ I.graph.edges, r.1 < 2 ^ B ∧ r.2.1 < 2 ^ B ∧ r.2.2 < 2 ^ B)
    (hp : ∀ r ∈ I.graph.props, objId r.1 < 2 ^ B ∧ r.2.1 < 2 ^ B ∧ r.2.2 < 2 ^ B)
    (hl : ∀ r ∈ I.graph.labels, objId r.1 < 2 ^ B ∧ r.2 < 2 ^ B)
    (ht : ∀ v ∈ I.tuple, valueId v < 2 ^ B) :
    readEntries B (entries I) = I := by
  obtain ⟨⟨nodes, edges, props, labels⟩, tuple⟩ := I
  simp only [readEntries, entries, List.filter_append, List.filter_map,
    List.map_map, Function.comp_def, Entry.isKind, List.filter_true, List.filter_false,
    List.map_nil, List.append_nil, List.nil_append]
  simp only at hn he hp hl ht
  congr 2
  · conv_rhs => rw [← List.map_id nodes]
    exact List.map_congr_left fun n h => Nat.mod_eq_of_lt (hn n h)
  · conv_rhs => rw [← List.map_id edges]
    refine List.map_congr_left fun r h => ?_
    obtain ⟨h1, h2, h3⟩ := he r h
    simp [Entry.numA, Entry.numB, Entry.numC, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2,
      Nat.mod_eq_of_lt h3]
  · conv_rhs => rw [← List.map_id props]
    refine List.map_congr_left fun r h => ?_
    obtain ⟨h1, h2, h3⟩ := hp r h
    obtain ⟨o, k, v⟩ := r
    cases o <;>
      simp_all [Entry.numA, Entry.numB, Entry.numC, Entry.tagEdge, objId, readObj,
        Nat.mod_eq_of_lt]
  · conv_rhs => rw [← List.map_id labels]
    refine List.map_congr_left fun r h => ?_
    obtain ⟨h1, h2⟩ := hl r h
    obtain ⟨o, k⟩ := r
    cases o <;>
      simp_all [Entry.numA, Entry.numB, Entry.tagEdge, objId, readObj, Nat.mod_eq_of_lt]
  · conv_rhs => rw [← List.map_id tuple]
    refine List.map_congr_left fun v h => ?_
    have h1 := ht v h
    cases v <;>
      simp_all [Entry.numA, Entry.tagEdge, Entry.tagData, valueId, readValue, Nat.mod_eq_of_lt]

theorem lt_two_pow_of_bits_le {n B : ℕ} (h : Problem.bits n ≤ B) : n < 2 ^ B :=
  lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by norm_num) h)

theorem read_listing_eq (I : Problem.Instance) :
    read (relBool I) (listing I) = I := by
  rw [read_listing]
  obtain ⟨⟨nodes, edges, props, labels⟩, tuple⟩ := I
  have hs : ∀ {β : Type} (l : List β) (f : β → ℕ) (x : β), x ∈ l → f x ≤ (l.map f).sum :=
    fun l f x h => List.le_sum_of_mem (List.mem_map_of_mem h)
  apply readEntries_entries
  · intro n h
    have := hs _ (fun n => 1 + Problem.bits n) n h
    apply lt_two_pow_of_bits_le
    unfold Problem.size
    simp only at this ⊢
    omega
  · intro r h
    have := hs _ (fun r : ℕ × ℕ × ℕ => 1 + Problem.bits r.1 + Problem.bits r.2.1 +
      Problem.bits r.2.2) r h
    refine ⟨lt_two_pow_of_bits_le ?_, lt_two_pow_of_bits_le ?_, lt_two_pow_of_bits_le ?_⟩ <;>
    · unfold Problem.size
      simp only at this ⊢
      omega
  · intro r h
    have := hs _ (fun r : Problem.Obj × Problem.Key × Problem.PVal => 1 + r.1.size + Problem.bits r.2.1 +
      Problem.bits r.2.2) r h
    have ho : Problem.bits (objId r.1) ≤ r.1.size := by
      cases r.1 <;> simp [objId, Problem.Obj.size]
    refine ⟨lt_two_pow_of_bits_le ?_, lt_two_pow_of_bits_le ?_, lt_two_pow_of_bits_le ?_⟩ <;>
    · unfold Problem.size
      simp only at this ⊢
      omega
  · intro r h
    have := hs _ (fun r : Problem.Obj × Problem.Label => 1 + r.1.size + Problem.bits r.2) r h
    have ho : Problem.bits (objId r.1) ≤ r.1.size := by
      cases r.1 <;> simp [objId, Problem.Obj.size]
    refine ⟨lt_two_pow_of_bits_le ?_, lt_two_pow_of_bits_le ?_⟩ <;>
    · unfold Problem.size
      simp only at this ⊢
      omega
  · intro v h
    have := hs _ (fun v : Problem.Value => 1 + v.size) v h
    have ho : Problem.bits (valueId v) ≤ v.size := by
      cases v <;> simp [valueId, Problem.Value.size]
    apply lt_two_pow_of_bits_le
    unfold Problem.size
    simp only at this ⊢
    omega

/-! ## Well-formedness -/

section WF

fo_predicates Language.propGraph pg

variable (A : Type) [Language.propGraph.Structure A]

/-- Well-formed structures: `le` is a linear order, every element is of exactly one of
the six kinds (an entry of one of the five lists, or a bit position), the bit relations
only relate entries having the corresponding number to bit positions, and the tags only
mark entries whose object or value they describe. -/
def WF : Prop :=
  IsLinOrd (fun a b : A => PGLe a b) ∧
  (∀ x : A, PGNode x ∨ PGEdge x ∨ PGProp x ∨ PGLabel x ∨ PGComp x ∨ PGPosn x) ∧
  (∀ x : A, (PGNode x → ¬PGEdge x ∧ ¬PGProp x ∧ ¬PGLabel x ∧ ¬PGComp x ∧ ¬PGPosn x) ∧
    (PGEdge x → ¬PGProp x ∧ ¬PGLabel x ∧ ¬PGComp x ∧ ¬PGPosn x) ∧
    (PGProp x → ¬PGLabel x ∧ ¬PGComp x ∧ ¬PGPosn x) ∧
    (PGLabel x → ¬PGComp x ∧ ¬PGPosn x) ∧
    (PGComp x → ¬PGPosn x)) ∧
  (∀ x p : A, PGBitA x p → PGPosn p ∧ ¬PGPosn x) ∧
  (∀ x p : A, PGBitB x p → PGPosn p ∧ (PGEdge x ∨ PGProp x ∨ PGLabel x)) ∧
  (∀ x p : A, PGBitC x p → PGPosn p ∧ (PGEdge x ∨ PGProp x)) ∧
  (∀ x : A, PGIsEdge x → PGProp x ∨ PGLabel x ∨ PGComp x) ∧
  (∀ x : A, PGIsData x → PGComp x ∧ ¬PGIsEdge x)

end WF

/-- The first-order sentence expressing `WF`. -/
noncomputable def wfSentence (_q : Problem.Param) : (L _q).Sentence :=
  (fo% ∀ x, pgLe(x, x)) ⊓
  (fo% ∀ x y z, pgLe(x, y) ∧ pgLe(y, z) → pgLe(x, z)) ⊓
  (fo% ∀ x y, pgLe(x, y) ∧ pgLe(y, x) → x ≐ y) ⊓
  (fo% ∀ x y, pgLe(x, y) ∨ pgLe(y, x)) ⊓
  (fo% ∀ x, pgNode(x) ∨ pgEdge(x) ∨ pgProp(x) ∨ pgLabel(x) ∨ pgComp(x) ∨ pgPosn(x)) ⊓
  (fo% ∀ x,
    (pgNode(x) → ¬ pgEdge(x) ∧ ¬ pgProp(x) ∧ ¬ pgLabel(x) ∧ ¬ pgComp(x) ∧ ¬ pgPosn(x)) ∧
    (pgEdge(x) → ¬ pgProp(x) ∧ ¬ pgLabel(x) ∧ ¬ pgComp(x) ∧ ¬ pgPosn(x)) ∧
    (pgProp(x) → ¬ pgLabel(x) ∧ ¬ pgComp(x) ∧ ¬ pgPosn(x)) ∧
    (pgLabel(x) → ¬ pgComp(x) ∧ ¬ pgPosn(x)) ∧
    (pgComp(x) → ¬ pgPosn(x))) ⊓
  (fo% ∀ x p, pgBitA(x, p) → pgPosn(p) ∧ ¬ pgPosn(x)) ⊓
  (fo% ∀ x p, pgBitB(x, p) → pgPosn(p) ∧ (pgEdge(x) ∨ pgProp(x) ∨ pgLabel(x))) ⊓
  (fo% ∀ x p, pgBitC(x, p) → pgPosn(p) ∧ (pgEdge(x) ∨ pgProp(x))) ⊓
  (fo% ∀ x, pgIsEdge(x) → pgProp(x) ∨ pgLabel(x) ∨ pgComp(x)) ⊓
  (fo% ∀ x, pgIsData(x) → pgComp(x) ∧ ¬ pgIsEdge(x))

theorem realize_wfSentence (q : Problem.Param) (A : Type) [Language.propGraph.Structure A] :
    A ⊨ wfSentence q ↔ WF A := by
  have h2 : ∀ (a : A) (v : Fin 2 → A), (Fin.cons a v : Fin 3 → A) 2 = v 1 := fun _ _ => rfl
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_not, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_sup, Formula.realize_equal, Term.realize_var, Sum.elim_inr,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero]
  simp only [WF, IsLinOrd, PGLe, PGNode, PGEdge, PGProp, PGLabel, PGComp, PGPosn, PGBitA, PGBitB,
    PGBitC, PGIsEdge, PGIsData, Fin.cons_one, Fin.isValue, Fin.cons_zero, and_imp, h2, and_assoc]

/-! ## Encoded structures are well formed, and list as the instance -/

@[simp] theorem encoding_relBool (q : Problem.Param) (I : Problem.Instance) {n : ℕ}
    (R : Language.propGraph.Relations n) (x : Fin n → (encoding q).Univ I) :
    (encoding q).relBool I R x = relBool I R x := rfl

theorem entry_kind (e : Entry) :
    e.isKind pgNode = true ∨ e.isKind pgEdge = true ∨ e.isKind pgProp = true ∨
      e.isKind pgLabel = true ∨ e.isKind pgComp = true := by
  cases e <;> simp [Entry.isKind]

theorem entry_excl (e : Entry) :
    (e.isKind pgNode = true → ¬e.isKind pgEdge = true ∧ ¬e.isKind pgProp = true ∧
      ¬e.isKind pgLabel = true ∧ ¬e.isKind pgComp = true) ∧
    (e.isKind pgEdge = true → ¬e.isKind pgProp = true ∧ ¬e.isKind pgLabel = true ∧
      ¬e.isKind pgComp = true) ∧
    (e.isKind pgProp = true → ¬e.isKind pgLabel = true ∧ ¬e.isKind pgComp = true) ∧
    (e.isKind pgLabel = true → ¬e.isKind pgComp = true) := by
  cases e <;> simp [Entry.isKind]

theorem entry_bitB (e : Entry) (p : ℕ) (h : e.numB.testBit p = true) :
    e.isKind pgEdge = true ∨ e.isKind pgProp = true ∨ e.isKind pgLabel = true := by
  cases e <;> simp_all [Entry.isKind, Entry.numB]

theorem entry_bitC (e : Entry) (p : ℕ) (h : e.numC.testBit p = true) :
    e.isKind pgEdge = true ∨ e.isKind pgProp = true := by
  cases e <;> simp_all [Entry.isKind, Entry.numC]

theorem entry_tagEdge (e : Entry) (h : e.tagEdge = true) :
    e.isKind pgProp = true ∨ e.isKind pgLabel = true ∨ e.isKind pgComp = true := by
  rcases e with _ | _ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _ | _⟩ <;> simp_all [Entry.isKind, Entry.tagEdge]

theorem entry_tagData (e : Entry) (h : e.tagData = true) :
    e.isKind pgComp = true ∧ ¬e.tagEdge = true := by
  rcases e with _ | _ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _ | _⟩ <;>
    simp_all [Entry.isKind, Entry.tagEdge, Entry.tagData]

theorem wf_encoding (q : Problem.Param) (I : Problem.Instance) : WF ((encoding q).Univ I) := by
  simp only [WF, IsLinOrd, PGLe, PGNode, PGEdge, PGProp, PGLabel, PGComp, PGPosn, PGBitA, PGBitB,
    PGBitC, PGIsEdge, PGIsData, Encoding.relMap_iff, encoding_relBool]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | p) <;> simp [relBool, leB]
  · rintro (i | p) (j | p') (k | p'') <;> simp [relBool, leB] <;> exact le_trans
  · rintro (i | p) (j | p') <;> simp [relBool, leB] <;> intro h h' <;> exact congrArg _ (le_antisymm h h')
  · rintro (i | p) (j | p') <;> simp [relBool, leB, le_total]
  · rintro (i | p)
    · simpa [relBool, kindAt] using entry_kind ((entries I).get i)
    · simp [relBool, kindAt]
  · rintro (i | p)
    · simpa [relBool, kindAt] using entry_excl ((entries I).get i)
    · simp [relBool, kindAt]
  · rintro (i | p) (j | p') <;> simp [relBool, bitAt]
  · rintro (i | p) (j | p') h <;> simp [relBool, bitAt, kindAt] at h ⊢
    simpa using entry_bitB ((entries I).get i) _ h
  · rintro (i | p) (j | p') h <;> simp [relBool, bitAt, kindAt] at h ⊢
    simpa using entry_bitC ((entries I).get i) _ h
  · rintro (i | p) h <;> simp [relBool, tagAt, kindAt] at h ⊢
    simpa using entry_tagEdge ((entries I).get i) h
  · rintro (i | p) h <;> simp [relBool, tagAt, kindAt] at h ⊢
    simpa using entry_tagData ((entries I).get i) h

theorem listing_nodup (I : Problem.Instance) : (listing I).Nodup := by
  simp only [listing]
  rw [List.nodup_append]
  refine ⟨(List.nodup_finRange _).map Sum.inl_injective,
    (List.nodup_finRange _).map Sum.inr_injective, ?_⟩
  simp

theorem mem_listing (I : Problem.Instance) (x : Univ I) : x ∈ listing I := by
  rcases x with i | p <;> simp [listing]

theorem listing_pairwise (I : Problem.Instance) :
    (listing I).Pairwise fun a b => relBool I pgLe ![a, b] = true := by
  simp only [listing, List.pairwise_append, List.pairwise_map]
  refine ⟨(List.pairwise_le_finRange _).imp fun h => ?_,
    (List.pairwise_le_finRange _).imp fun h => ?_, ?_⟩
  · simpa [relBool, leB] using h
  · simpa [relBool, leB] using h
  · simp [relBool, leB]

theorem isListing_listing (q : Problem.Param) (I : Problem.Instance) :
    IsListing ((encoding q).Univ I) (listing I) :=
  ⟨listing_nodup I, mem_listing I, listing_pairwise I⟩

/-- A structure whose order is antisymmetric has at most one listing. -/
theorem listing_unique {A : Type} [Language.propGraph.Structure A]
    (hanti : ∀ a b : A, PGLe a b → PGLe b a → a = b) {l₁ l₂ : List A}
    (h₁ : IsListing A l₁) (h₂ : IsListing A l₂) : l₁ = l₂ :=
  List.Perm.eq_of_pairwise (fun a b _ _ => hanti a b) h₁.2.2 h₂.2.2
    ((List.perm_ext_iff_of_nodup h₁.1 h₂.1).mpr fun a => by simp [h₁.2.1, h₂.2.1])

theorem read_congr {α : Type} {rel₁ rel₂ : ∀ {n}, Language.propGraph.Relations n → (Fin n → α) → Bool}
    (h : ∀ {n} (R : Language.propGraph.Relations n) (x : Fin n → α), rel₁ R x = rel₂ R x)
    (l : List α) : read rel₁ l = read rel₂ l := by
  have := read_map rel₂ rel₁ id (fun R x => h R x) l
  rwa [List.map_id] at this

theorem relOf_encoding (q : Problem.Param) (I : Problem.Instance) {n : ℕ}
    (R : Language.propGraph.Relations n) (x : Fin n → (encoding q).Univ I) :
    relOf ((encoding q).Univ I) R x = relBool I R x := by
  unfold relOf
  cases h : relBool I R x <;> simp [Encoding.relMap_iff, h]

/-- The well-formed structures, cut out by `wfSentence`. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

theorem holds_encoding_iff (q : Problem.Param) (I : Problem.Instance) :
    Holds ((encoding q).Univ I) q ↔ Problem.IsYes q I := by
  have hread : read (relOf ((encoding q).Univ I)) (listing I) = I := by
    exact (read_congr (relOf_encoding q I) (listing I)).trans (read_listing_eq I)
  constructor
  · rintro ⟨l, hl, hy⟩
    have hanti := (wf_encoding q I).1.2.2.1
    rw [listing_unique hanti hl (isListing_listing q I), hread] at hy
    exact hy
  · intro h
    exact ⟨listing I, isListing_listing q I, hread.symm ▸ h⟩

/-- The encoding is faithful: an instance is a yes-instance exactly when its encoding is
a well-formed yes-instance of `problem q`. -/
theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := fun I => by
  rw [DecisionProblem.min_holds]
  refine ⟨fun h => ⟨(realize_wfSentence q _).mpr (wf_encoding q I),
    (holds_encoding_iff q I).mpr h⟩, fun h => (holds_encoding_iff q I).mp h.2⟩

/-! ## The decoding -/

section Decoder

variable {q : Problem.Param} (S : FinPresentation (L q))

/-- The order of a presented structure, as a Boolean function. -/
def leP (a b : Fin S.card) : Bool := S.relBool pgLe ![a, b]

/-- The order of a presented structure is a linear order. -/
def IsLinP : Prop :=
  (∀ a, leP S a a = true) ∧ (∀ a b c, leP S a b = true → leP S b c = true → leP S a c = true) ∧
    (∀ a b, leP S a b = true → leP S b a = true → a = b) ∧ (∀ a b, (leP S a b || leP S b a) = true)

instance : Decidable (IsLinP S) := by unfold IsLinP; infer_instance

/-- The elements of a presented structure, sorted by its order. -/
def sortFin : List (Fin S.card) := (List.finRange S.card).mergeSort (leP S)

/-- The decoder: when the order of the presented structure is a linear order, the
instance read off its elements sorted by the order; `none` otherwise. -/
def decode : Option Problem.Instance :=
  if IsLinP S then some (read S.relBool (sortFin S)) else none

theorem relOf_pres {n : ℕ} (R : Language.propGraph.Relations n) (x : Fin n → Fin S.card) :
    relOf (Fin S.card) R x = S.relBool R x := by
  unfold relOf
  cases h : S.relBool R x <;> simp [FinPresentation.relMap_iff, h]

theorem pgLe_pres (a b : Fin S.card) : PGLe a b ↔ leP S a b = true := Iff.rfl

theorem isListing_sortFin (h : IsLinP S) : IsListing (Fin S.card) (sortFin S) := by
  obtain ⟨_, htrans, _, htot⟩ := h
  refine ⟨(List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_finRange _), fun a => ?_, ?_⟩
  · exact (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_finRange a)
  · exact List.pairwise_mergeSort htrans htot _

theorem decode_sound (i : Problem.Instance) (hi : i ∈ decode S) :
    (Problem.IsYes q i ↔ problem q (Fin S.card)) := by
  unfold decode at hi
  split at hi
  · next h =>
    rw [Option.mem_def, Option.some.injEq] at hi
    subst hi
    change _ ↔ Holds (Fin S.card) q
    have hread : read (relOf (Fin S.card)) (sortFin S) = read S.relBool (sortFin S) :=
      read_congr (relOf_pres S) _
    constructor
    · intro hy
      exact ⟨sortFin S, isListing_sortFin S h, hread ▸ hy⟩
    · rintro ⟨l, hl, hy⟩
      have hanti : ∀ a b : Fin S.card, PGLe a b → PGLe b a → a = b := h.2.2.1
      rw [listing_unique hanti hl (isListing_sortFin S h), hread] at hy
      exact hy
  · exact absurd hi (by simp)

theorem decode_total (_hpos : 0 < S.card) (hW : wellFormed q (Fin S.card)) :
    (decode S).isSome := by
  have hwf := ((realize_wfSentence q (Fin S.card)).mp hW).1
  obtain ⟨hrefl, htrans, hanti, htot⟩ := hwf
  have h : IsLinP S := ⟨hrefl, htrans, hanti, fun a b => by
    rcases htot a b with h | h <;> simp [(pgLe_pres S _ _).mp h]⟩
  simp [decode, h]

end Decoder

/-- The computable decoding of well-formed structures into instances. -/
def decoding (q : Problem.Param) :
    Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode
  sound := decode_sound
  total := decode_total

/-! ## Running the encoder and the decoder -/

/-- The encoded structure of an instance, as a presentation on `Fin n`. -/
def presentation (q : Problem.Param) (I : Problem.Instance) : FinPresentation (L q) where
  card := (entries I).length + Problem.size I
  relBool := fun R x => relBool I R fun j => finSumFinEquiv.symm (x j)

/-- A small instance: three nodes, two edges, two properties, two labels, and a tuple
with a node, an edge and a property value. -/
def exampleInstance : Problem.Instance :=
  ⟨⟨[1, 5, 1000], [(7, 1, 5), (8, 5, 1000)], [(.node 5, 3, 42), (.edge 8, 2, 9)],
    [(.node 1, 11), (.edge 7, 4)]⟩, [.node 1, .edge 8, .data 42]⟩

/-- A query: the single-node pattern `(x₀)`, returning `x₀`. -/
def exampleParam : Problem.Param := ⟨.pat (.node (some 0)) [.var 0], trivial⟩

#guard decode (presentation exampleParam exampleInstance) = some exampleInstance

end Spec

open DescriptiveComplexity

/-- Theorem 3.3: the evaluation problem of every restrictor-free GQL query is in NL, and
that of some restrictor-free GQL query is NL-hard (on well-formed structures). -/
def MainStatement : Prop :=
  (∀ q, (Spec.wellFormed q ⊓ Spec.problem q) ∈ DescriptiveComplexity.NL) ∧
  (∃ q, DescriptiveComplexity.NL.Hard (Spec.wellFormed q ⊓ Spec.problem q))
