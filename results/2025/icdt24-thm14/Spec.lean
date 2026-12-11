import Problem
import Coding
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary

/-!
# Theorem 14 as a statement about finite structures

An instance (`Problem.Instance`: body `σ`, head `σ⋆`, trees `t`, `t⋆`) is
encoded by a finite structure of the relational vocabulary `Spec.L`:

* the universe has one element per node of each of the four trees (a node is
  named by its tree and its address, `Spec.Elem.node`) and one element per bit
  position `0, …, m - 1` (`Spec.Elem.pos`), where `m = Spec.maxBits I` is the
  largest bit length of a label or variable index of the instance;
* unary relations say to which tree a node belongs, which nodes are roots,
  which elements are bit positions, and, for pattern nodes, whether the label
  is a label of `Σ`, a node, tree or interval variable;
* the shape of each tree is given by the first-child and next-sibling
  relations; the bit positions are ordered by a successor relation;
* the number carried by a node (its label of `Σ`, or the index of its
  variable) is written in binary by the relation `bit`.

`Spec.problem` holds on the structures isomorphic to the encoding of a
yes-instance with any number `m ≥ Spec.maxBits I` of bit positions (positions
beyond those needed carry no bit). `Spec.wfSentence` is a first-order sentence
satisfied by all these encodings. `Spec.decoding` reads the instance off a
presented structure (roots, children in the order of `nextSibling`, bit
positions in the order of `succ`, numbers from their bits), computes the
element of the encoding that each element stands for, and keeps the instance
read if this map is an isomorphism onto its encoding; otherwise it returns a
fixed no-instance. Its recursions are written with `Coding.Budget.fix`.
-/

namespace Spec

open Problem

/-! ### Addresses of nodes in trees -/

section Trees

variable {α : Type}

/-- The subtree of `t` at an address. Addresses are lists of child indices,
innermost first: `[]` is the root, and `i :: p` is the `i`-th child (from `0`)
of the node at address `p`. -/
def subtreeAt (t : OTree α) (p : List ℕ) : Option (OTree α) :=
  p.foldr (fun i o => o.bind fun s => s.children[i]?) (some t)

@[simp] theorem subtreeAt_nil (t : OTree α) : subtreeAt t [] = some t := rfl

@[simp] theorem subtreeAt_cons (t : OTree α) (i : ℕ) (p : List ℕ) :
    subtreeAt t (i :: p) = (subtreeAt t p).bind fun s => s.children[i]? := rfl

mutual
  /-- The addresses of all nodes of a tree, in preorder. -/
  def addrs : OTree α → List (List ℕ)
    | .node _ cs => [] :: addrsList 0 cs

  /-- The addresses of all nodes of the trees of a list, the first tree being
  the `i`-th child of a common parent: an address `q` in the `j`-th tree of the
  list becomes `q ++ [i + j]`. -/
  def addrsList : ℕ → List (OTree α) → List (List ℕ)
    | _, [] => []
    | i, c :: cs => (addrs c).map (· ++ [i]) ++ addrsList (i + 1) cs
end

theorem subtreeAt_append (t : OTree α) (q r : List ℕ) :
    subtreeAt t (q ++ r) = (subtreeAt t r).bind fun s => subtreeAt s q := by
  induction q with
  | nil => cases h : subtreeAt t r <;> simp [subtreeAt_nil, h]
  | cons i q ih =>
    simp only [List.cons_append, subtreeAt_cons, ih, Option.bind_assoc]

theorem subtreeAt_snoc (a : α) (cs : List (OTree α)) (q : List ℕ) (i : ℕ) :
    subtreeAt (.node a cs) (q ++ [i]) = cs[i]?.bind fun c => subtreeAt c q := by
  rw [subtreeAt_append]
  simp [subtreeAt_nil, subtreeAt_cons, OTree.children]

theorem mem_addrsList (i : ℕ) (cs : List (OTree α)) (p : List ℕ) :
    p ∈ addrsList i cs ↔ ∃ q j c, p = q ++ [i + j] ∧ cs[j]? = some c ∧ q ∈ addrs c := by
  induction cs generalizing i with
  | nil => simp [addrsList]
  | cons c cs ih =>
    simp only [addrsList, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨q, hq, rfl⟩ | ⟨q, j, c', rfl, hj, hq⟩)
      · exact ⟨q, 0, c, by simp, by simp, hq⟩
      · exact ⟨q, j + 1, c', by simp [Nat.add_assoc, Nat.add_comm 1 j], by simpa using hj, hq⟩
    · rintro ⟨q, j, c', rfl, hj, hq⟩
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        exact Or.inl ⟨q, hq, by simp⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at hj
        exact Or.inr ⟨q, j, c', by simp [Nat.add_assoc, Nat.add_comm 1 j], hj, hq⟩

theorem mem_addrs : ∀ (t : OTree α) (p : List ℕ), p ∈ addrs t ↔ (subtreeAt t p).isSome
  | .node a cs, p => by
    rw [addrs, List.mem_cons, mem_addrsList]
    rcases List.eq_nil_or_concat p with rfl | ⟨q, j, rfl⟩
    · simp [subtreeAt_nil]
    · rw [List.concat_eq_append, subtreeAt_snoc]
      constructor
      · rintro (h | ⟨q', j', c, h, hc, hq⟩)
        · simp at h
        · rw [Nat.zero_add] at h
          obtain ⟨rfl, h⟩ := List.append_inj' h rfl
          obtain rfl : j = j' := by simpa using h
          have hmem : c ∈ cs := List.mem_of_getElem? hc
          have := List.sizeOf_lt_of_mem hmem
          rw [hc, Option.bind_some, ← mem_addrs c q]
          exact hq
      · intro h
        cases hc : cs[j]? with
        | none => simp [hc] at h
        | some c =>
          rw [hc, Option.bind_some] at h
          have hmem : c ∈ cs := List.mem_of_getElem? hc
          have := List.sizeOf_lt_of_mem hmem
          exact Or.inr ⟨q, j, c, by simp, hc, (mem_addrs c q).mpr h⟩
  termination_by t => sizeOf t

theorem nodup_addrsList (cs : List (OTree α)) (h : ∀ c ∈ cs, (addrs c).Nodup) (i : ℕ) :
    (addrsList i cs).Nodup := by
  induction cs generalizing i with
  | nil => simp [addrsList]
  | cons c cs ih =>
    rw [addrsList, List.nodup_append]
    refine ⟨(h c (by simp)).map (fun _ _ h => List.append_cancel_right h),
      ih (fun c' hc' => h c' (by simp [hc'])) (i + 1), ?_⟩
    intro x hx y hy hxy
    subst hxy
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q', j, c', h', -, -⟩ := (mem_addrsList _ _ _).mp hy
    obtain ⟨-, h'⟩ := List.append_inj' h' rfl
    simp at h'
    omega

theorem nodup_addrs : ∀ t : OTree α, (addrs t).Nodup
  | .node a cs => by
    rw [addrs, List.nodup_cons]
    refine ⟨fun h => ?_, nodup_addrsList cs (fun c hc => ?_) 0⟩
    · obtain ⟨q, j, c, h, -, -⟩ := (mem_addrsList _ _ _).mp h
      simp at h
    · have := List.sizeOf_lt_of_mem hc
      exact nodup_addrs c
  termination_by t => sizeOf t

mutual
  theorem length_addrs : ∀ t : OTree α, (addrs t).length = t.labels.length
    | .node a cs => by
      rw [addrs, OTree.labels, List.length_cons, List.length_cons, length_addrsList]

  theorem length_addrsList : ∀ (i : ℕ) (cs : List (OTree α)),
      (addrsList i cs).length = (OTree.labelsList cs).length
    | _, [] => rfl
    | i, c :: cs => by
      rw [addrsList, OTree.labelsList, List.length_append, List.length_append, List.length_map,
        length_addrs c, length_addrsList (i + 1) cs]
end

mutual
  theorem weight_eq (w : α → ℕ) : ∀ t : OTree α, t.weight w = (t.labels.map w).sum
    | .node a cs => by
      rw [OTree.weight, OTree.labels, List.map_cons, List.sum_cons, weightList_eq w cs]

  theorem weightList_eq (w : α → ℕ) :
      ∀ cs : List (OTree α), OTree.weightList w cs = ((OTree.labelsList cs).map w).sum
    | [] => rfl
    | c :: cs => by
      rw [OTree.weightList, OTree.labelsList, List.map_append, List.sum_append, weight_eq w c,
        weightList_eq w cs]
end

theorem labels_subset_labelsList {c : OTree α} {cs : List (OTree α)} (h : c ∈ cs) :
    c.labels ⊆ OTree.labelsList cs := by
  induction cs with
  | nil => simp at h
  | cons c' cs ih =>
    rw [OTree.labelsList]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.subset_append_left _ _
    · exact List.Subset.trans (ih h) (List.subset_append_right _ _)

theorem labels_subtreeAt {t s : OTree α} {p : List ℕ} (h : subtreeAt t p = some s) :
    s.labels ⊆ t.labels := by
  induction p generalizing s with
  | nil =>
    simp only [subtreeAt_nil, Option.some.injEq] at h
    subst h
    exact List.Subset.refl _
  | cons i p ih =>
    simp only [subtreeAt_cons] at h
    cases hp : subtreeAt t p with
    | none => simp [hp] at h
    | some s' =>
      rw [hp, Option.bind_some] at h
      obtain ⟨a, cs⟩ := s'
      have hs : s ∈ cs := List.mem_of_getElem? h
      refine List.Subset.trans ?_ (ih hp)
      rw [OTree.labels]
      exact List.Subset.trans (labels_subset_labelsList hs) (List.subset_cons_self _ _)

theorem label_mem_labels {t s : OTree α} {p : List ℕ} (h : subtreeAt t p = some s) :
    s.label ∈ t.labels := by
  apply labels_subtreeAt h
  obtain ⟨a, cs⟩ := s
  simp [OTree.labels, OTree.label]

/-- A tree is determined by the labels found at each address. -/
theorem ext_of_subtreeAt : ∀ (t t' : OTree α),
    (∀ p, (subtreeAt t p).map OTree.label = (subtreeAt t' p).map OTree.label) → t = t'
  | .node a cs, .node a' cs', H => by
    have h0 := H []
    simp only [subtreeAt_nil, Option.map_some, OTree.label, Option.some.injEq] at h0
    subst h0
    congr 1
    apply List.ext_getElem?
    intro i
    have hi : ∀ q, ((cs[i]?).bind fun c => subtreeAt c q).map OTree.label =
        ((cs'[i]?).bind fun c => subtreeAt c q).map OTree.label := by
      intro q
      rw [← subtreeAt_snoc, ← subtreeAt_snoc]
      exact H _
    cases hc : cs[i]? with
    | none =>
      cases hc' : cs'[i]? with
      | none => rfl
      | some c' =>
        have := hi []
        simp [hc, hc', subtreeAt_nil] at this
    | some c =>
      cases hc' : cs'[i]? with
      | none =>
        have := hi []
        simp [hc, hc', subtreeAt_nil] at this
      | some c' =>
        have hmem : c ∈ cs := List.mem_of_getElem? hc
        have := List.sizeOf_lt_of_mem hmem
        rw [ext_of_subtreeAt c c' fun q => by simpa [hc, hc'] using hi q]
  termination_by t => sizeOf t

end Trees

theorem foldr_max_le_sum : ∀ l : List ℕ, l.foldr max 0 ≤ l.sum
  | [] => le_rfl
  | a :: l => by
    simp only [List.foldr_cons, List.sum_cons]
    have := foldr_max_le_sum l
    omega

theorem le_foldr_max : ∀ {l : List ℕ} {a : ℕ}, a ∈ l → a ≤ l.foldr max 0
  | b :: l, a, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (le_foldr_max h).trans (le_max_right _ _)

theorem sum_le_length_mul (l : List ℕ) (M : ℕ) (h : ∀ a ∈ l, a ≤ M) : l.sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    rw [Nat.succ_mul]
    omega

theorem sum_map_one_add {β : Type} (l : List β) (f : β → ℕ) :
    (l.map fun x => 1 + f x).sum = l.length + (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    omega

/-! ### The vocabulary -/

/-- The vocabulary of instances. The universe consists of the nodes of the four
trees `σ`, `σ⋆`, `t`, `t⋆` and of bit positions; the number carried by a node
(a label of `Σ`, or the index of a variable) is written in binary over the bit
positions. -/
fo_language L with tp where
  /-- `body x`: `x` is a node of the body `σ`. -/
  body : 1
  /-- `head x`: `x` is a node of the head `σ⋆`. -/
  head : 1
  /-- `source x`: `x` is a node of the source tree `t`. -/
  source : 1
  /-- `target x`: `x` is a node of the target tree `t⋆`. -/
  target : 1
  /-- `root x`: the node `x` is the root of its tree. -/
  root : 1
  /-- `pos x`: `x` is a bit position. -/
  pos : 1
  /-- `lab x`: the pattern node `x` is labelled by a label of `Σ`. -/
  lab : 1
  /-- `nvar x`: the pattern node `x` is labelled by a node variable. -/
  nvar : 1
  /-- `tvar x`: the pattern node `x` is labelled by a tree variable. -/
  tvar : 1
  /-- `ivar x`: the pattern node `x` is labelled by an interval variable. -/
  ivar : 1
  /-- `firstChild x y`: `y` is the first (leftmost) child of `x`. -/
  firstChild : 2
  /-- `nextSibling x y`: `y` is the sibling immediately to the right of `x`. -/
  nextSibling : 2
  /-- `succ p q`: the bit position `q` is the successor of the bit position
  `p` (bit positions are `0, 1, …, m - 1`, in this order). -/
  succ : 2
  /-- `bit x p`: the number carried by the node `x` (its label of `Σ`, or
  the index of its variable) has a `1` at the bit position `p`. -/
  bit : 2

/-! ### The universe of an encoded instance -/

/-- The four trees of an instance. -/
inductive TreeKind : Type where
  | body
  | head
  | source
  | target
  deriving DecidableEq

/-- Raw universe elements: the node at an address of one of the four trees,
or the bit position `i`. -/
inductive Elem : Type where
  | node (k : TreeKind) (p : List ℕ)
  | pos (i : ℕ)
  deriving DecidableEq

/-- The number carried by a pattern label: the label of `Σ`, or the index of
the variable. -/
def labelIdx : PLabel → ℕ
  | .lab a => a
  | .nvar x => x
  | .tvar X => X
  | .ivar Z => Z

theorem PLabel.bits_eq (l : PLabel) : l.bits = Nat.size (labelIdx l) := by
  cases l <;> rfl

/-- The label of the node at address `p` of one of the trees of an instance
(`none` if there is no such node). The labels of the trees `t`, `t⋆` are labels
of `Σ`. -/
def labelAt (I : Instance) : TreeKind → List ℕ → Option PLabel
  | .body, p => (subtreeAt I.body p).map OTree.label
  | .head, p => (subtreeAt I.head p).map OTree.label
  | .source, p => (subtreeAt I.source p).map fun s => .lab s.label
  | .target, p => (subtreeAt I.target p).map fun s => .lab s.label

/-- The bit lengths of all labels and variable indices of an instance, one per
node. -/
def allBits (I : Instance) : List ℕ :=
  (I.body.labels ++ I.head.labels).map PLabel.bits ++
    (I.source.labels ++ I.target.labels).map Nat.size

/-- The number of bit positions of the encoding: the largest bit length of a
label or variable index. -/
def maxBits (I : Instance) : ℕ := (allBits I).foldr max 0

/-- The list of the universe elements of an instance, with `m` bit positions. -/
def elemList (I : Instance) (m : ℕ) : List Elem :=
  (addrs I.body).map (.node .body) ++ (addrs I.head).map (.node .head) ++
    (addrs I.source).map (.node .source) ++ (addrs I.target).map (.node .target) ++
    (List.range m).map .pos

theorem nodup_elemList (I : Instance) (m : ℕ) : (elemList I m).Nodup := by
  have hinj : ∀ k, Function.Injective (Elem.node k) := fun k _ _ h => by cases h; rfl
  unfold elemList
  refine List.Nodup.append (List.Nodup.append (List.Nodup.append (List.Nodup.append
    ((nodup_addrs _).map (hinj _)) ((nodup_addrs _).map (hinj _)) ?_)
    ((nodup_addrs _).map (hinj _)) ?_) ((nodup_addrs _).map (hinj _)) ?_)
    ((List.nodup_range).map fun _ _ h => by cases h; rfl) ?_ <;>
  · intro x hx hx'
    simp only [List.mem_append, List.mem_map] at hx hx'
    aesop

/-- The universe elements of an instance, with `m` bit positions. -/
def elems (I : Instance) (m : ℕ) : Finset Elem := ⟨elemList I m, nodup_elemList I m⟩

/-- Which raw elements belong to the universe: the nodes of the four trees,
and the bit positions below `m`. -/
def Elem.Valid (I : Instance) (m : ℕ) : Elem → Prop
  | .node k p => (labelAt I k p).isSome
  | .pos i => i < m

theorem mem_elems (I : Instance) (m : ℕ) (e : Elem) : e ∈ elems I m ↔ e.Valid I m := by
  change e ∈ elemList I m ↔ _
  cases e with
  | node k p =>
    cases k <;> simp [elemList, Elem.Valid, labelAt, mem_addrs]
  | pos i => simp [elemList, Elem.Valid]

/-- The universe of the encoding of an instance with `m` bit positions. -/
abbrev Univ (I : Instance) (m : ℕ) : Type := {e : Elem // e ∈ elems I m}

/-! ### The relations of an encoded instance -/

/-- `x` is a node of the tree `k`. -/
def Elem.inTree (k : TreeKind) : Elem → Bool
  | .node k' _ => k' == k
  | .pos _ => false

/-- `x` is the root of its tree. -/
def Elem.isRoot : Elem → Bool
  | .node _ [] => true
  | _ => false

/-- `x` is a bit position. -/
def Elem.isPos : Elem → Bool
  | .pos _ => true
  | .node _ _ => false

/-- The label of a node of one of the two patterns. -/
def patLabel (I : Instance) : Elem → Option PLabel
  | .node .body p => labelAt I .body p
  | .node .head p => labelAt I .head p
  | _ => none

/-- `x` is a pattern node whose label satisfies `f`. -/
def kindIs (I : Instance) (f : PLabel → Bool) (x : Elem) : Bool :=
  match patLabel I x with
  | some l => f l
  | none => false

/-- The label is a label of `Σ`. -/
def isLab : PLabel → Bool
  | .lab _ => true
  | _ => false

/-- The label is a node variable. -/
def isNVar : PLabel → Bool
  | .nvar _ => true
  | _ => false

/-- The label is a tree variable. -/
def isTVar : PLabel → Bool
  | .tvar _ => true
  | _ => false

/-- The label is an interval variable. -/
def isIVar : PLabel → Bool
  | .ivar _ => true
  | _ => false

/-- `y` is the first child of `x`. -/
def firstChildRaw : Elem → Elem → Bool
  | .node k p, .node k' q => k == k' && q == 0 :: p
  | _, _ => false

/-- `y` is the next sibling of `x`. -/
def nextSiblingRaw : Elem → Elem → Bool
  | .node k (i :: p), .node k' (j :: q) => k == k' && p == q && j == i + 1
  | _, _ => false

/-- `q` is the bit position following `p`. -/
def succRaw : Elem → Elem → Bool
  | .pos i, .pos j => j == i + 1
  | _, _ => false

/-- The number carried by the node `x` has a `1` at the bit position `q`. -/
def bitRaw (I : Instance) : Elem → Elem → Bool
  | .node k p, .pos i =>
    match labelAt I k p with
    | some l => (labelIdx l).testBit i
    | none => false
  | _, _ => false

/-- The relations of the encoding of `I`, on raw elements. -/
def relRaw (I : Instance) : ∀ {n : ℕ}, Spec.L.Relations n → (Fin n → Elem) → Bool
  | _, .body => fun x => (x 0).inTree .body
  | _, .head => fun x => (x 0).inTree .head
  | _, .source => fun x => (x 0).inTree .source
  | _, .target => fun x => (x 0).inTree .target
  | _, .root => fun x => (x 0).isRoot
  | _, .pos => fun x => (x 0).isPos
  | _, .lab => fun x => kindIs I isLab (x 0)
  | _, .nvar => fun x => kindIs I isNVar (x 0)
  | _, .tvar => fun x => kindIs I isTVar (x 0)
  | _, .ivar => fun x => kindIs I isIVar (x 0)
  | _, .firstChild => fun x => firstChildRaw (x 0) (x 1)
  | _, .nextSibling => fun x => nextSiblingRaw (x 0) (x 1)
  | _, .succ => fun x => succRaw (x 0) (x 1)
  | _, .bit => fun x => bitRaw I (x 0) (x 1)

/-- The structure on the universe of the encoding of `I` with `m` bit
positions. -/
instance strM (I : Instance) (m : ℕ) : Spec.L.Structure (Univ I m) where
  funMap f := isEmptyElim f
  RelMap R x := relRaw I R (fun j => (x j).1) = true

/-! ### Size bounds -/

/-- The number of nodes of the four trees of an instance. -/
def nodes (I : Instance) : ℕ :=
  I.body.labels.length + I.head.labels.length + I.source.labels.length +
    I.target.labels.length

theorem length_allBits (I : Instance) : (allBits I).length = nodes I := by
  simp [allBits, nodes]
  omega

theorem size_eq (I : Instance) : Problem.size I = nodes I + (allBits I).sum := by
  have hb : ∀ t : Pattern, t.weight (fun l => 1 + l.bits) =
      t.labels.length + (t.labels.map PLabel.bits).sum := fun t => by
    rw [weight_eq, sum_map_one_add]
  have hs : ∀ t : OTree ℕ, t.weight (fun a => 1 + Nat.size a) =
      t.labels.length + (t.labels.map Nat.size).sum := fun t => by
    rw [weight_eq, sum_map_one_add]
  simp only [Problem.size, hb, hs, nodes, allBits, List.map_append, List.sum_append]
  omega

theorem card_univ (I : Instance) (m : ℕ) : Nat.card (Univ I m) = nodes I + m := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  change (elemList I m).length = _
  simp [elemList, length_addrs, nodes]
  omega

theorem size_le_card (I : Instance) (m : ℕ) (hm : maxBits I ≤ m) :
    Problem.size I ≤ (Nat.card (Univ I m) + 1) ^ 2 := by
  rw [size_eq, card_univ]
  have h1 : (allBits I).sum ≤ nodes I * m := by
    rw [← length_allBits]
    exact sum_le_length_mul _ _ fun a ha => (le_foldr_max ha).trans hm
  have h2 : nodes I * m ≤ (nodes I + m) * (nodes I + m) :=
    Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  nlinarith

/-- The encoding: an instance `I` is encoded by the structure on `Univ I m`
with `m = maxBits I` bit positions. -/
def encoding : DescriptiveComplexity.Encoding Spec.L Instance where
  size := Problem.size
  Univ I := Univ I (maxBits I)
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool I {_} R x := relRaw I R (fun j => (x j).1)
  card_le := DescriptiveComplexity.Encoding.linear_bound (c := 1) fun I => by
    rw [card_univ, size_eq]
    have := foldr_max_le_sum (allBits I)
    simp only [maxBits]
    omega
  le_card := ⟨1, 2, fun I => by
    rw [one_mul]
    exact size_le_card I _ le_rfl⟩

theorem encoding_size : encoding.size = Problem.size := rfl

/-! ### Isomorphic encodings encode the same instance -/

section Iso

open FirstOrder Language Structure

variable {I J : Instance} {m m' : ℕ}

theorem subtreeAt_isSome_of_cons {α : Type} {t : OTree α} {i : ℕ} {q : List ℕ}
    (h : (subtreeAt t (i :: q)).isSome) : (subtreeAt t q).isSome := by
  simp only [subtreeAt_cons] at h
  cases hq : subtreeAt t q with
  | none => simp [hq] at h
  | some _ => rfl

theorem subtreeAt_isSome_of_succ {α : Type} {t : OTree α} {i : ℕ} {q : List ℕ}
    (h : (subtreeAt t ((i + 1) :: q)).isSome) : (subtreeAt t (i :: q)).isSome := by
  simp only [subtreeAt_cons] at h ⊢
  cases hq : subtreeAt t q with
  | none => simp [hq] at h
  | some s =>
    rw [hq] at h
    simp only [Option.bind_some, Option.isSome_iff_ne_none, ne_eq, List.getElem?_eq_none_iff,
      not_le] at h ⊢
    omega

theorem labelAt_isSome_iff (I : Instance) (k : TreeKind) (p : List ℕ) :
    (labelAt I k p).isSome ↔
      match k with
      | .body => (subtreeAt I.body p).isSome
      | .head => (subtreeAt I.head p).isSome
      | .source => (subtreeAt I.source p).isSome
      | .target => (subtreeAt I.target p).isSome := by
  cases k <;> simp [labelAt]

theorem labelAt_isSome_of_cons {k : TreeKind} {i : ℕ} {q : List ℕ}
    (h : (labelAt I k (i :: q)).isSome) : (labelAt I k q).isSome := by
  rw [labelAt_isSome_iff] at h ⊢
  cases k <;> exact subtreeAt_isSome_of_cons h

theorem labelAt_isSome_of_succ {k : TreeKind} {i : ℕ} {q : List ℕ}
    (h : (labelAt I k ((i + 1) :: q)).isSome) : (labelAt I k (i :: q)).isSome := by
  rw [labelAt_isSome_iff] at h ⊢
  cases k <;> exact subtreeAt_isSome_of_succ h

/-- The universe element of a node. -/
def nodePt (I : Instance) (m : ℕ) (k : TreeKind) (p : List ℕ) (h : (labelAt I k p).isSome) :
    Univ I m :=
  ⟨.node k p, (mem_elems _ _ _).mpr h⟩

/-- The universe element of a bit position. -/
def posPt (I : Instance) (m : ℕ) (i : ℕ) (h : i < m) : Univ I m :=
  ⟨.pos i, (mem_elems _ _ _).mpr h⟩

theorem relRaw_map (f : Univ I m ≃[Spec.L] Univ J m') {n : ℕ} (R : Spec.L.Relations n)
    (x : Fin n → Univ I m) :
    relRaw J R (fun j => (f (x j)).1) = relRaw I R (fun j => (x j).1) :=
  Bool.eq_iff_iff.mpr (f.map_rel R x)

/-- The unary relation symbol of the nodes of a tree. -/
def treeRel : TreeKind → Spec.L.Relations 1
  | .body => tpBody
  | .head => tpHead
  | .source => tpSource
  | .target => tpTarget

theorem relRaw_treeRel (k : TreeKind) (x : Fin 1 → Elem) :
    relRaw I (treeRel k) x = (x 0).inTree k := by
  cases k <;> rfl

theorem iso_node (f : Univ I m ≃[Spec.L] Univ J m') :
    ∀ (p : List ℕ) (k : TreeKind) (h : (labelAt I k p).isSome),
      (f (nodePt I m k p h)).1 = .node k p := by
  intro p
  induction p with
  | nil =>
    intro k h
    have h1 : ((f (nodePt I m k [] h)).1).inTree k = (Elem.node k []).inTree k := by
      have := relRaw_map f (treeRel k) ![nodePt I m k [] h]
      rwa [relRaw_treeRel, relRaw_treeRel] at this
    have h2 : ((f (nodePt I m k [] h)).1).isRoot = (Elem.node k []).isRoot :=
      relRaw_map f tpRoot ![nodePt I m k [] h]
    generalize (f (nodePt I m k [] h)).1 = y at h1 h2
    rcases y with ⟨k', _ | _⟩ | _ <;> simp_all [Elem.inTree, Elem.isRoot]
  | cons i q ih =>
    intro k
    induction i with
    | zero =>
      intro h
      have hq := labelAt_isSome_of_cons h
      have h1 : firstChildRaw (f (nodePt I m k q hq)).1 (f (nodePt I m k (0 :: q) h)).1 =
          firstChildRaw (.node k q) (.node k (0 :: q)) :=
        relRaw_map f tpFirstChild ![nodePt I m k q hq, nodePt I m k (0 :: q) h]
      rw [ih k hq] at h1
      generalize (f (nodePt I m k (0 :: q) h)).1 = y at h1
      rcases y with ⟨k', _ | _⟩ | _ <;> simp_all [firstChildRaw]
    | succ i ihi =>
      intro h
      have hq := labelAt_isSome_of_succ h
      have h1 : nextSiblingRaw (f (nodePt I m k (i :: q) hq)).1
            (f (nodePt I m k ((i + 1) :: q) h)).1 =
          nextSiblingRaw (.node k (i :: q)) (.node k ((i + 1) :: q)) :=
        relRaw_map f tpNextSibling ![nodePt I m k (i :: q) hq, nodePt I m k ((i + 1) :: q) h]
      rw [ihi hq] at h1
      generalize (f (nodePt I m k ((i + 1) :: q) h)).1 = y at h1
      rcases y with ⟨k', _ | _⟩ | _ <;> simp_all [nextSiblingRaw]

theorem iso_mem (f : Univ I m ≃[Spec.L] Univ J m') (x : Univ I m) : (f x).1.Valid J m' :=
  (mem_elems _ _ _).mp (f x).2

theorem iso_pos (f : Univ I m ≃[Spec.L] Univ J m') :
    ∀ (i : ℕ) (h : i < m), (f (posPt I m i h)).1 = .pos i := by
  intro i
  induction i with
  | zero =>
    intro h
    have h1 : ((f (posPt I m 0 h)).1).isPos = (Elem.pos 0).isPos :=
      relRaw_map f tpPos ![posPt I m 0 h]
    have hv := iso_mem f (posPt I m 0 h)
    generalize hy : (f (posPt I m 0 h)).1 = y at h1 hv
    rcases y with ⟨k', p'⟩ | (_ | j)
    · simp [Elem.isPos] at h1
    · rfl
    · exfalso
      have hj : j < m' := by simp only [Elem.Valid] at hv; omega
      have h2 : succRaw (f (f.symm (posPt J m' j hj))).1 (f (posPt I m 0 h)).1 =
          succRaw (f.symm (posPt J m' j hj)).1 (Elem.pos 0) :=
        relRaw_map f tpSucc ![f.symm (posPt J m' j hj), posPt I m 0 h]
      rw [hy, FirstOrder.Language.Equiv.apply_symm_apply] at h2
      generalize (f.symm (posPt J m' j hj)).1 = z at h2
      rcases z with ⟨_, _⟩ | _ <;> simp [succRaw, posPt] at h2
  | succ i ih =>
    intro h
    have h1 : succRaw (f (posPt I m i (by omega))).1 (f (posPt I m (i + 1) h)).1 =
        succRaw (.pos i) (.pos (i + 1)) :=
      relRaw_map f tpSucc ![posPt I m i (by omega), posPt I m (i + 1) h]
    rw [ih] at h1
    generalize (f (posPt I m (i + 1) h)).1 = y at h1
    rcases y with ⟨_, _⟩ | j <;> simp_all [succRaw]

theorem iso_valid (f : Univ I m ≃[Spec.L] Univ J m') {k : TreeKind} {p : List ℕ}
    (h : (labelAt I k p).isSome) : (labelAt J k p).isSome := by
  have := iso_mem f (nodePt I m k p h)
  rwa [iso_node f p k h] at this

theorem iso_le (f : Univ I m ≃[Spec.L] Univ J m') : m ≤ m' := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  · have := iso_mem f (posPt I m (m - 1) (by omega))
    rw [iso_pos f] at this
    simp only [Elem.Valid] at this
    omega

theorem size_labelIdx_le {k : TreeKind} {p : List ℕ} {l : PLabel} (h : labelAt I k p = some l) :
    Nat.size (labelIdx l) ≤ maxBits I := by
  apply le_foldr_max
  simp only [allBits, List.mem_append, List.mem_map]
  cases k <;> simp only [labelAt, Option.map_eq_some_iff] at h <;> obtain ⟨s, hs, rfl⟩ := h <;>
    have := label_mem_labels hs
  · exact Or.inl ⟨s.label, Or.inl this, PLabel.bits_eq _⟩
  · exact Or.inl ⟨s.label, Or.inr this, PLabel.bits_eq _⟩
  · exact Or.inr ⟨s.label, Or.inl this, rfl⟩
  · exact Or.inr ⟨s.label, Or.inr this, rfl⟩

theorem testBit_labelIdx {k : TreeKind} {p : List ℕ} {l : PLabel} (h : labelAt I k p = some l)
    {i : ℕ} (hi : maxBits I ≤ i) : (labelIdx l).testBit i = false :=
  Nat.testBit_eq_false_of_lt
    (lt_of_lt_of_le (Nat.size_le.mp (size_labelIdx_le h)) (Nat.pow_le_pow_right (by omega) hi))

theorem iso_labelAt (f : Univ I m ≃[Spec.L] Univ J m') (hI : maxBits I ≤ m)
    (hJ : maxBits J ≤ m') (k : TreeKind) (p : List ℕ) (h : (labelAt I k p).isSome) :
    labelAt I k p = labelAt J k p := by
  have h' := iso_valid f h
  have hm : m = m' := le_antisymm (iso_le f) (iso_le f.symm)
  subst hm
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.mp h'
  rw [hl, hl']
  -- the numbers agree
  have hidx : labelIdx l = labelIdx l' := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < m
    · have h1 : bitRaw J (f (nodePt I m k p h)).1 (f (posPt I m i hi)).1 =
          bitRaw I (.node k p) (.pos i) :=
        relRaw_map f tpBit ![nodePt I m k p h, posPt I m i hi]
      rw [iso_node, iso_pos] at h1
      simpa [bitRaw, hl, hl'] using h1.symm
    · rw [testBit_labelIdx hl (by omega), testBit_labelIdx hl' (by omega)]
  -- the kinds agree
  have hkind : ∀ (R : Spec.L.Relations 1) (g : PLabel → Bool),
      (∀ (I' : Instance) x, relRaw I' R x = kindIs I' g (x 0)) →
      kindIs J g (.node k p) = kindIs I g (.node k p) := by
    intro R g hR
    have h1 : kindIs J g (f (nodePt I m k p h)).1 = kindIs I g (.node k p) := by
      have := relRaw_map f R ![nodePt I m k p h]
      rwa [hR, hR] at this
    rwa [iso_node] at h1
  have hlab := hkind tpLab isLab fun _ _ => rfl
  have hnvar := hkind tpNvar isNVar fun _ _ => rfl
  have htvar := hkind tpTvar isTVar fun _ _ => rfl
  have hivar := hkind tpIvar isIVar fun _ _ => rfl
  cases k
  · simp only [kindIs, patLabel, hl, hl'] at hlab hnvar htvar hivar
    cases l <;> cases l' <;> simp_all [isLab, isNVar, isTVar, isIVar, labelIdx]
  · simp only [kindIs, patLabel, hl, hl'] at hlab hnvar htvar hivar
    cases l <;> cases l' <;> simp_all [isLab, isNVar, isTVar, isIVar, labelIdx]
  · simp only [labelAt, Option.map_eq_some_iff] at hl hl'
    obtain ⟨s, -, rfl⟩ := hl
    obtain ⟨s', -, rfl⟩ := hl'
    simpa [labelIdx] using hidx
  · simp only [labelAt, Option.map_eq_some_iff] at hl hl'
    obtain ⟨s, -, rfl⟩ := hl
    obtain ⟨s', -, rfl⟩ := hl'
    simpa [labelIdx] using hidx

/-- Two encodings (with enough bit positions) are isomorphic only if they
encode the same instance. -/
theorem eq_of_iso (f : Univ I m ≃[Spec.L] Univ J m') (hI : maxBits I ≤ m)
    (hJ : maxBits J ≤ m') : I = J := by
  have hall : ∀ k p, labelAt I k p = labelAt J k p := by
    intro k p
    by_cases h : (labelAt I k p).isSome
    · exact iso_labelAt f hI hJ k p h
    · have h' : ¬ (labelAt J k p).isSome := fun h' => h (iso_valid f.symm h')
      rw [Option.not_isSome_iff_eq_none] at h h'
      rw [h, h']
  have hnat : ∀ k (t t' : OTree ℕ),
      (∀ p, labelAt I k p = (subtreeAt t p).map (fun s => PLabel.lab s.label)) →
      (∀ p, labelAt J k p = (subtreeAt t' p).map (fun s => PLabel.lab s.label)) → t = t' := by
    intro k t t' ht ht'
    refine ext_of_subtreeAt _ _ fun p => ?_
    have := congrArg (Option.map labelIdx) (hall k p)
    rw [ht, ht'] at this
    simpa [Option.map_map, Function.comp_def, labelIdx] using this
  obtain ⟨b, hd, src, tgt⟩ := I
  obtain ⟨b', hd', src', tgt'⟩ := J
  have hb : b = b' := ext_of_subtreeAt _ _ fun p => hall .body p
  have hh : hd = hd' := ext_of_subtreeAt _ _ fun p => hall .head p
  have hs : src = src' := hnat .source _ _ (fun _ => rfl) (fun _ => rfl)
  have ht : tgt = tgt' := hnat .target _ _ (fun _ => rfl) (fun _ => rfl)
  subst hb hh hs ht
  rfl

end Iso

open FirstOrder Language Structure DescriptiveComplexity

/-! ### Well-formedness -/

/-- Every element is a node of one of the four trees or a bit position, and
of only one of them. -/
noncomputable def wfSorts : Spec.L.Sentence :=
  fo% ∀ x, (tpBody(x) ∨ tpHead(x) ∨ tpSource(x) ∨ tpTarget(x) ∨ tpPos(x)) ∧
    ¬ (tpBody(x) ∧ tpHead(x)) ∧ ¬ (tpBody(x) ∧ tpSource(x)) ∧ ¬ (tpBody(x) ∧ tpTarget(x)) ∧
    ¬ (tpBody(x) ∧ tpPos(x)) ∧ ¬ (tpHead(x) ∧ tpSource(x)) ∧ ¬ (tpHead(x) ∧ tpTarget(x)) ∧
    ¬ (tpHead(x) ∧ tpPos(x)) ∧ ¬ (tpSource(x) ∧ tpTarget(x)) ∧ ¬ (tpSource(x) ∧ tpPos(x)) ∧
    ¬ (tpTarget(x) ∧ tpPos(x))

/-- The first-child relation is a partial injective function between nodes of
the same tree. -/
noncomputable def wfFirstChild : Spec.L.Sentence :=
  fo% ∀ x y z, (tpFirstChild(x, y) →
      ((tpBody(x) ∧ tpBody(y)) ∨ (tpHead(x) ∧ tpHead(y)) ∨ (tpSource(x) ∧ tpSource(y)) ∨
        (tpTarget(x) ∧ tpTarget(y))) ∧ ¬ tpRoot(y)) ∧
    (tpFirstChild(x, y) ∧ tpFirstChild(x, z) → y ≐ z) ∧
    (tpFirstChild(x, z) ∧ tpFirstChild(y, z) → x ≐ y)

/-- Each of the four trees has exactly one root, and roots are nodes. -/
noncomputable def wfRoots : Spec.L.Sentence :=
  (fo% ∀ x, tpRoot(x) → ¬ tpPos(x)) ⊓
  (fo% ∃ x, (tpBody(x) ∧ tpRoot(x)) ∧ ∀ y, tpBody(y) ∧ tpRoot(y) → y ≐ x) ⊓
  (fo% ∃ x, (tpHead(x) ∧ tpRoot(x)) ∧ ∀ y, tpHead(y) ∧ tpRoot(y) → y ≐ x) ⊓
  (fo% ∃ x, (tpSource(x) ∧ tpRoot(x)) ∧ ∀ y, tpSource(y) ∧ tpRoot(y) → y ≐ x) ⊓
  (fo% ∃ x, (tpTarget(x) ∧ tpRoot(x)) ∧ ∀ y, tpTarget(y) ∧ tpRoot(y) → y ≐ x)

/-- Each node of a pattern has exactly one kind of label (`Σ`, node variable,
tree variable, interval variable); other elements have none. -/
noncomputable def wfKinds : Spec.L.Sentence :=
  fo% ∀ x, ((tpBody(x) ∨ tpHead(x)) → tpLab(x) ∨ tpNvar(x) ∨ tpTvar(x) ∨ tpIvar(x)) ∧
    (¬ (tpBody(x) ∨ tpHead(x)) → ¬ tpLab(x) ∧ ¬ tpNvar(x) ∧ ¬ tpTvar(x) ∧ ¬ tpIvar(x)) ∧
    ¬ (tpLab(x) ∧ tpNvar(x)) ∧ ¬ (tpLab(x) ∧ tpTvar(x)) ∧ ¬ (tpLab(x) ∧ tpIvar(x)) ∧
    ¬ (tpNvar(x) ∧ tpTvar(x)) ∧ ¬ (tpNvar(x) ∧ tpIvar(x)) ∧ ¬ (tpTvar(x) ∧ tpIvar(x))

/-- The next-sibling relation is a partial injective function between non-root
nodes of the same tree, and a first child has no previous sibling. -/
noncomputable def wfNextSibling : Spec.L.Sentence :=
  fo% ∀ x y z, (tpNextSibling(x, y) →
      ((tpBody(x) ∧ tpBody(y)) ∨ (tpHead(x) ∧ tpHead(y)) ∨ (tpSource(x) ∧ tpSource(y)) ∨
        (tpTarget(x) ∧ tpTarget(y))) ∧ ¬ tpRoot(x) ∧ ¬ tpRoot(y)) ∧
    (tpNextSibling(x, y) ∧ tpNextSibling(x, z) → y ≐ z) ∧
    (tpNextSibling(x, z) ∧ tpNextSibling(y, z) → x ≐ y) ∧
    ¬ (tpFirstChild(x, z) ∧ tpNextSibling(y, z))

/-- Every node other than a root is the first child or the next sibling of
some node. -/
noncomputable def wfParent : Spec.L.Sentence :=
  fo% ∀ y, (tpBody(y) ∨ tpHead(y) ∨ tpSource(y) ∨ tpTarget(y)) ∧ ¬ tpRoot(y) →
    ∃ x, tpFirstChild(x, y) ∨ tpNextSibling(x, y)

/-- The successor relation is a partial injective function on bit positions,
and at most one bit position has no predecessor. -/
noncomputable def wfSucc : Spec.L.Sentence :=
  (fo% ∀ p q r, (tpSucc(p, q) → tpPos(p) ∧ tpPos(q)) ∧
    (tpSucc(p, q) ∧ tpSucc(p, r) → q ≐ r) ∧ (tpSucc(p, r) ∧ tpSucc(q, r) → p ≐ q)) ⊓
  (fo% ∀ p q, (tpPos(p) ∧ tpPos(q) ∧ (∀ r, ¬ tpSucc(r, p)) ∧ (∀ r, ¬ tpSucc(r, q))) → p ≐ q)

/-- Bits relate nodes to bit positions. -/
noncomputable def wfBit : Spec.L.Sentence :=
  fo% ∀ x p, tpBit(x, p) → ¬ tpPos(x) ∧ tpPos(p)

/-- The well-formedness sentence: the conjunction of the clauses above. -/
noncomputable def wfSentence : Spec.L.Sentence :=
  wfSorts ⊓ wfRoots ⊓ wfKinds ⊓ wfFirstChild ⊓ wfNextSibling ⊓ wfParent ⊓ wfSucc ⊓ wfBit

/-- Well-formed structures. -/
noncomputable def wellFormed : DecisionProblem Spec.L := DecisionProblem.ofSentence wfSentence

theorem relMap_univ {I : Instance} {m n : ℕ} (R : Spec.L.Relations n) (x : Fin n → Univ I m) :
    RelMap R x ↔ relRaw I R (fun j => (x j).1) = true := Iff.rfl

/-- Simplification of the realization of a sentence. -/
macro "wf_simp" : tactic => `(tactic| simp only [Sentence.Realize, Formula.realize_iAlls,
  Formula.realize_iExs, Formula.realize_imp, Formula.realize_inf, Formula.realize_sup,
  Formula.realize_not, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal,
  Term.realize_var, Sum.elim_inr, Sum.elim_inl, relMap_univ])

section WF

variable (I : Instance) (m : ℕ)

theorem valid_of_mem {e : Elem} (h : e ∈ elems I m) : e.Valid I m := (mem_elems _ _ _).mp h

theorem root_mem (k : TreeKind) : Elem.node k [] ∈ elems I m := by
  rw [mem_elems]
  cases k <;> simp [Elem.Valid, labelAt, subtreeAt_nil]

theorem wf_sorts : Univ I m ⊨ wfSorts := by
  rw [wfSorts]; wf_simp
  intro i
  generalize i 0 = x
  obtain ⟨(⟨k, p⟩ | j), hx⟩ := x
  · cases k <;> simp [relRaw, Elem.inTree, Elem.isPos]
  · simp [relRaw, Elem.inTree, Elem.isPos]

theorem wf_roots : Univ I m ⊨ wfRoots := by
  have hex : ∀ k : TreeKind, ∃ i : Fin 1 → Univ I m, ((i 0).1.inTree k = true ∧
      (i 0).1.isRoot = true) ∧ ∀ j : Fin 1 → Univ I m,
        (j 0).1.inTree k = true ∧ (j 0).1.isRoot = true → j 0 = i 0 := by
    intro k
    refine ⟨fun _ => ⟨.node k [], root_mem I m k⟩, by simp [Elem.inTree, Elem.isRoot], ?_⟩
    intro j
    generalize j 0 = y
    obtain ⟨(⟨k', _ | _⟩ | j), hy⟩ := y <;> simp [Elem.inTree, Elem.isRoot]
  rw [wfRoots]; wf_simp
  refine ⟨⟨⟨⟨?_, hex .body⟩, hex .head⟩, hex .source⟩, hex .target⟩
  intro i
  generalize i 0 = x
  obtain ⟨(⟨k, (_ | _)⟩ | j), hx⟩ := x <;> simp [relRaw, Elem.isRoot, Elem.isPos]

theorem wf_kinds : Univ I m ⊨ wfKinds := by
  rw [wfKinds]; wf_simp
  intro i
  generalize i 0 = x
  obtain ⟨(⟨k, p⟩ | j), hx⟩ := x
  · have hv := valid_of_mem I m hx
    simp only [Elem.Valid] at hv
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hv
    cases k <;> cases l <;>
      simp [relRaw, Elem.inTree, kindIs, patLabel, hl, isLab, isNVar, isTVar, isIVar]
  · simp [relRaw, Elem.inTree, kindIs, patLabel]

theorem wf_firstChild : Univ I m ⊨ wfFirstChild := by
  rw [wfFirstChild]; wf_simp
  intro i
  generalize i 0 = x, i 1 = y, i 2 = z
  obtain ⟨(⟨k, p⟩ | j), hx⟩ := x <;> obtain ⟨(⟨k', p'⟩ | j'), hy⟩ := y <;>
    obtain ⟨(⟨k'', p''⟩ | j''), hz⟩ := z <;>
    simp [relRaw, Elem.inTree, Elem.isRoot, firstChildRaw]
  all_goals (cases k <;> aesop (add norm simp Elem.isRoot))

theorem wf_nextSibling : Univ I m ⊨ wfNextSibling := by
  rw [wfNextSibling]; wf_simp
  intro i
  generalize i 0 = x, i 1 = y, i 2 = z
  obtain ⟨(⟨k, (_ | ⟨a, p⟩)⟩ | j), hx⟩ := x <;> obtain ⟨(⟨k', (_ | ⟨a', p'⟩)⟩ | j'), hy⟩ := y <;>
    obtain ⟨(⟨k'', (_ | ⟨a'', p''⟩)⟩ | j''), hz⟩ := z <;>
    simp [relRaw, Elem.inTree, Elem.isRoot, firstChildRaw, nextSiblingRaw]
  all_goals (cases k <;> aesop)

theorem wf_parent : Univ I m ⊨ wfParent := by
  rw [wfParent]; wf_simp
  intro i
  generalize i 0 = y
  obtain ⟨(⟨k, (_ | ⟨a, q⟩)⟩ | j), hy⟩ := y
  · simp [relRaw, Elem.isRoot]
  · intro _
    have hv := valid_of_mem I m hy
    simp only [Elem.Valid] at hv
    cases a with
    | zero =>
      refine ⟨fun _ => ⟨.node k q, (mem_elems _ _ _).mpr (labelAt_isSome_of_cons hv)⟩, ?_⟩
      simp [relRaw, firstChildRaw]
    | succ a =>
      refine ⟨fun _ => ⟨.node k (a :: q), (mem_elems _ _ _).mpr (labelAt_isSome_of_succ hv)⟩, ?_⟩
      simp [relRaw, firstChildRaw, nextSiblingRaw]
  · simp [relRaw, Elem.inTree]

theorem wf_succ : Univ I m ⊨ wfSucc := by
  rw [wfSucc]; wf_simp
  refine ⟨?_, ?_⟩
  · intro i
    generalize i 0 = x, i 1 = y, i 2 = z
    obtain ⟨(⟨k, p⟩ | j), hx⟩ := x <;> obtain ⟨(⟨k', p'⟩ | j'), hy⟩ := y <;>
      obtain ⟨(⟨k'', p''⟩ | j''), hz⟩ := z <;>
      simp [relRaw, Elem.isPos, succRaw]
    omega
  · have hfirst : ∀ (x : Univ I m), x.1.isPos = true →
        (∀ r : Fin 1 → Univ I m, ¬ succRaw (r 0).1 x.1 = true) → x.1 = .pos 0 := by
      intro x hx hr
      obtain ⟨(⟨k, p⟩ | (_ | j)), hx'⟩ := x
      · simp [Elem.isPos] at hx
      · rfl
      · exfalso
        have hv := valid_of_mem I m hx'
        simp only [Elem.Valid] at hv
        exact hr (fun _ => ⟨.pos j, (mem_elems _ _ _).mpr (by simp only [Elem.Valid]; omega)⟩)
          (by simp [succRaw])
    intro i ⟨h0, h1, h2, h3⟩
    exact Subtype.ext ((hfirst _ h0 h2).trans (hfirst _ h1 h3).symm)

theorem wf_bit : Univ I m ⊨ wfBit := by
  rw [wfBit]; wf_simp
  intro i
  generalize i 0 = x, i 1 = y
  obtain ⟨(⟨k, p⟩ | j), hx⟩ := x <;> obtain ⟨(⟨k', p'⟩ | j'), hy⟩ := y <;>
    simp [relRaw, Elem.isPos, bitRaw]

theorem wellFormed_univ : wellFormed (Univ I m) := by
  simp only [wellFormed, DecisionProblem.ofSentence_holds, wfSentence, Sentence.Realize,
    Formula.realize_inf]
  exact ⟨⟨⟨⟨⟨⟨⟨wf_sorts I m, wf_roots I m⟩, wf_kinds I m⟩, wf_firstChild I m⟩,
    wf_nextSibling I m⟩, wf_parent I m⟩, wf_succ I m⟩, wf_bit I m⟩

end WF

/-! ### The problem on finite structures -/

/-- The problem: the structure is isomorphic to the encoding, with at least as
many bit positions as needed, of a yes-instance. -/
def problem : DecisionProblem Spec.L where
  Holds A _ := ∃ (I : Instance) (m : ℕ), maxBits I ≤ m ∧ IsYes I ∧ Nonempty (A ≃[Spec.L] Univ I m)
  iso_invariant e :=
    ⟨fun ⟨I, m, h1, h2, ⟨g⟩⟩ => ⟨I, m, h1, h2, ⟨g.comp e.symm⟩⟩,
      fun ⟨I, m, h1, h2, ⟨g⟩⟩ => ⟨I, m, h1, h2, ⟨g.comp e⟩⟩⟩

theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := by
  intro I
  constructor
  · intro h
    exact ⟨wellFormed_univ I (maxBits I), I, maxBits I, le_rfl, h,
      ⟨FirstOrder.Language.Equiv.refl Spec.L (Univ I (maxBits I))⟩⟩
  · rintro ⟨-, J, m, hJ, hy, ⟨g⟩⟩
    have g' : Univ I (maxBits I) ≃[Spec.L] Univ J m := g
    rw [eq_of_iso g' le_rfl hJ]
    exact hy


/-! ### The decoding

The decoder reads the instance off the presented structure: it finds the
root of each tree, the bit positions in the order of `succ`, the children of
each node in the order of `nextSibling`, and the number carried by each node
from its bits. It then computes, for each element, the element of the
encoding it should stand for (its tree and its address, or its bit
position), and checks that this map is an isomorphism onto the encoding of
the instance read. If the check fails, the decoder returns a fixed
no-instance. -/

section Decode

open Coding

variable (S : FinPresentation Spec.L)

/-- A unary relation of a presented structure, on an element. -/
def r1 (R : Spec.L.Relations 1) (x : Fin S.card) : Bool := S.relBool R ![x]

/-- A binary relation of a presented structure, on a pair of elements. -/
def r2 (R : Spec.L.Relations 2) (x y : Fin S.card) : Bool := S.relBool R ![x, y]

/-- The first element (in the order of `Fin S.card`) satisfying `P`. -/
def findEl (P : Fin S.card → Bool) : Option (Fin S.card) := (List.finRange S.card).find? P

/-- The chain `x, y₁, y₂, …` where each element is in relation `R` with the
next one (the first such element), until an element has no successor. -/
def chainFix (R : Spec.L.Relations 2) : Fin S.card → Budget (List (Fin S.card)) :=
  Budget.fix fun rec x =>
    match findEl S (fun y => r2 S R x y) with
    | none => pure [x]
    | some y => do
      let r ← rec y
      pure (x :: r)

/-- The first bit position: a bit position with no predecessor. -/
def isFirstPos (x : Fin S.card) : Bool :=
  r1 S tpPos x && !(List.finRange S.card).any (fun y => r2 S tpSucc y x)

/-- The bit positions, in the order of `succ`. -/
def positions : List (Fin S.card) :=
  match findEl S (isFirstPos S) with
  | none => []
  | some p => ((chainFix S tpSucc p).run S.card).getD []

/-- The number written in binary by the `bit` relation at an element, the
`i`-th bit position carrying the bit of weight `2 ^ i`. -/
def numOf (x : Fin S.card) : ℕ :=
  (positions S).foldr (fun p acc => 2 * acc + (r2 S tpBit x p).toNat) 0

/-- The pattern label of an element: its kind and its number. -/
def plabelOf (x : Fin S.card) : PLabel :=
  if r1 S tpLab x then .lab (numOf S x)
  else if r1 S tpNvar x then .nvar (numOf S x)
  else if r1 S tpTvar x then .tvar (numOf S x)
  else .ivar (numOf S x)

/-- The children of an element: its first child, then the chain of next
siblings. -/
def childrenOf (x : Fin S.card) : List (Fin S.card) :=
  match findEl S (fun y => r2 S tpFirstChild x y) with
  | none => []
  | some y => ((chainFix S tpNextSibling y).run S.card).getD []

/-- The tree below an element, labelled by `lbl`. -/
def buildFix {α : Type} (lbl : Fin S.card → α) : Fin S.card → Budget (OTree α) :=
  Budget.fix fun rec x => do
    let ts ← (childrenOf S x).mapM rec
    pure (.node (lbl x) ts)

/-- The root of one of the four trees. -/
def treeRoot (k : TreeKind) : Option (Fin S.card) :=
  findEl S fun x => r1 S (treeRel k) x && r1 S tpRoot x

/-- One of the four trees, labelled by `lbl`. -/
def buildTree {α : Type} (lbl : Fin S.card → α) (k : TreeKind) : Option (OTree α) :=
  (treeRoot S k).bind fun r => (buildFix S lbl r).run S.card

/-- The instance read off a presented structure. -/
def decodeInst : Option Instance := do
  let b ← buildTree S (plabelOf S) .body
  let h ← buildTree S (plabelOf S) .head
  let s ← buildTree S (numOf S) .source
  let t ← buildTree S (numOf S) .target
  pure ⟨b, h, s, t⟩

/-- The address of a node, read upwards: a root has address `[]`, a first
child has address `0 :: p` where `p` is the address of its parent, and the
next sibling of a node of address `i :: p` has address `(i + 1) :: p`. -/
def addrFix : Fin S.card → Budget (List ℕ) :=
  Budget.fix fun rec x =>
    if r1 S tpRoot x then pure []
    else
      match findEl S (fun y => r2 S tpFirstChild y x) with
      | some y => do
        let a ← rec y
        pure (0 :: a)
      | none =>
        match findEl S (fun y => r2 S tpNextSibling y x) with
        | some y => do
          let a ← rec y
          match a with
          | i :: q => pure ((i + 1) :: q)
          | [] => Budget.fail
        | none => Budget.fail

/-- The tree an element is a node of. -/
def kindOf (x : Fin S.card) : Option TreeKind :=
  if r1 S tpBody x then some .body
  else if r1 S tpHead x then some .head
  else if r1 S tpSource x then some .source
  else if r1 S tpTarget x then some .target
  else none

/-- The element of the encoding that an element stands for: a bit position
with its index in the order of `succ`, or a node with its tree and address. -/
def elemOf (x : Fin S.card) : Option Elem :=
  if r1 S tpPos x then some (.pos ((positions S).idxOf x))
  else (kindOf S x).bind fun k => ((addrFix S x).run (S.card * S.card + 1)).map (Elem.node k)

end Decode

/-- The labels of a tree, in preorder. -/
def labelsFix {α : Type} : OTree α → Coding.Budget (List α) :=
  Coding.Budget.fix fun rec t =>
    match t with
    | .node a cs => do
      let ls ← cs.mapM rec
      pure (a :: ls.flatten)

/-- The labels of the four trees of an instance (those of `t`, `t⋆` as labels
of `Σ`), computed on the budget `B`. -/
def allLabels (I : Instance) (B : ℕ) : Option (List PLabel) := do
  let b ← (labelsFix I.body).run B
  let h ← (labelsFix I.head).run B
  let s ← (labelsFix I.source).run B
  let t ← (labelsFix I.target).run B
  pure (b ++ h ++ s.map .lab ++ t.map .lab)

/-- Whether an element belongs to the encoding of `I` with `m` bit positions. -/
def validB (I : Instance) (m : ℕ) : Elem → Bool
  | .node k p => (labelAt I k p).isSome
  | .pos i => decide (i < m)

instance (n : ℕ) : DecidableEq (Spec.L.Relations n) := inferInstanceAs (DecidableEq (LRel n))

/-- The unary relation symbols. -/
def rels1 : List (Spec.L.Relations 1) :=
  [tpBody, tpHead, tpSource, tpTarget, tpRoot, tpPos, tpLab, tpNvar, tpTvar, tpIvar]

/-- The binary relation symbols. -/
def rels2 : List (Spec.L.Relations 2) := [tpFirstChild, tpNextSibling, tpSucc, tpBit]

/-- Whether `elemOf S` is an isomorphism from the presented structure onto the
encoding of `I` with `m` bit positions, whose labels have at most `m` bits:
every element stands for an element of the encoding, distinct elements for
distinct ones, the encoding has no more elements than the structure, and the
relations agree. -/
def isoCheck (S : FinPresentation Spec.L) (I : Instance) (m : ℕ) : Bool :=
  let e : Fin S.card → Elem := fun x => (elemOf S x).getD (.pos m)
  (List.finRange S.card).all (fun x => (elemOf S x).any (validB I m)) &&
  (List.finRange S.card).all (fun x => (List.finRange S.card).all fun y => x == y || e x != e y) &&
  (match allLabels I S.card with
   | some ls => decide (ls.length + m ≤ S.card) && ls.all (fun l => decide (Nat.size (labelIdx l) ≤ m))
   | none => false) &&
  rels1.all (fun R => (List.finRange S.card).all fun x => S.relBool R ![x] == relRaw I R ![e x]) &&
  rels2.all (fun R => (List.finRange S.card).all fun x => (List.finRange S.card).all fun y =>
    S.relBool R ![x, y] == relRaw I R ![e x, e y])

/-- A fixed no-instance: its head has a variable that does not occur in its
body. -/
def noInstance : Instance :=
  ⟨.node (.lab 0) [], .node (.nvar 0) [], .node 0 [], .node 0 []⟩

theorem not_isYes_noInstance : ¬ IsYes noInstance := by
  rintro ⟨-, -, h, -⟩
  have := h (.nvar 0) (by simp [noInstance, OTree.labels, OTree.labelsList]) trivial
  simp [noInstance, OTree.labels, OTree.labelsList] at this

/-- The decoder: the instance read off the structure if the check succeeds,
and `noInstance` otherwise. -/
def decode (S : FinPresentation Spec.L) : Instance :=
  match decodeInst S with
  | some I => if isoCheck S I (positions S).length then I else noInstance
  | none => noInstance

/-! ### Computations on a budget -/

section Budgets

open Coding

variable {α β γ : Type}

theorem run_fix_of {F : (α → Budget β) → α → Budget β} {a : α} {v : β} {c B : ℕ}
    (h : ∀ d b, b ≤ d → c ≤ b → (Budget.fixAux F d a).raw b = some (v, b - c))
    (hc : c ≤ B) : (Budget.fix F a).run B = some v :=
  Budget.run_eq_some.mpr ⟨B - c, by rw [Budget.raw_fix]; exact h B B le_rfl hc⟩

theorem fixAux_partial {F : (α → Budget β) → α → Budget β} (P : α → β → Prop)
    (hF : ∀ (rec : α → Budget β) a b v b',
      (∀ a' b v b', (rec a').raw b = some (v, b') → P a' v) →
        (F rec a).raw b = some (v, b') → P a v) :
    ∀ d a b v b', (Budget.fixAux F d a).raw b = some (v, b') → P a v := by
  intro d
  induction d with
  | zero => intro a b v b' h; simp at h
  | succ d ih =>
    intro a b v b' h
    cases b with
    | zero => simp at h
    | succ b =>
      rw [Budget.raw_fixAux_succ] at h
      exact hF _ a b v b' (fun a' b v b' h' => ih a' b v b' h') h

theorem run_fix_partial {F : (α → Budget β) → α → Budget β} (P : α → β → Prop)
    (hF : ∀ (rec : α → Budget β) a b v b',
      (∀ a' b v b', (rec a').raw b = some (v, b') → P a' v) →
        (F rec a).raw b = some (v, b') → P a v)
    {a : α} {B : ℕ} {v : β} (h : (Budget.fix F a).run B = some v) : P a v := by
  obtain ⟨m, hm⟩ := Budget.run_eq_some.mp h
  rw [Budget.raw_fix] at hm
  exact fixAux_partial P hF _ _ _ _ _ hm

theorem mapM_raw_forall₂ {f : β → Budget γ} (cost : γ → ℕ) (D : ℕ) {ys : List β} {ts : List γ}
    (h : List.Forall₂ (fun y t => ∀ b ≤ D, cost t ≤ b → (f y).raw b = some (t, b - cost t))
      ys ts) :
    ∀ b ≤ D, (ts.map cost).sum ≤ b → (ys.mapM f).raw b = some (ts, b - (ts.map cost).sum) := by
  induction h with
  | nil => intro b _ _; simp [List.mapM_nil]
  | @cons y t ys ts hyt _ ih =>
    intro b hb hc
    simp only [List.map_cons, List.sum_cons] at hc
    rw [List.mapM_cons]
    simp only [Budget.raw_bind, hyt b hb (by omega)]
    rw [ih (b - cost t) (by omega) (by omega)]
    simp only [Budget.raw_pure, List.map_cons, List.sum_cons, Option.some.injEq, Prod.mk.injEq,
      true_and]
    omega

theorem mapM_partial {f : β → Budget γ} (spec : β → γ) :
    ∀ (l : List β), (∀ y ∈ l, ∀ b v b', (f y).raw b = some (v, b') → v = spec y) →
      ∀ b vs b', (l.mapM f).raw b = some (vs, b') → vs = l.map spec
  | [], _, b, vs, b', h => by
    simp only [List.mapM_nil, Budget.raw_pure, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.1]
  | y :: l, hf, b, vs, b', h => by
    rw [List.mapM_cons] at h
    simp only [Budget.raw_bind] at h
    split at h
    · simp at h
    · rename_i v b1 h1
      split at h
      · simp at h
      · rename_i ws b2 h2
        simp only [Budget.raw_pure, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, hf y (by simp) _ _ _ h1,
          mapM_partial spec l (fun y hy => hf y (by simp [hy])) _ _ _ h2, List.map_cons]

end Budgets

/-! ### Labels of a tree on a budget -/

section LabelsFix

open Coding

variable {α : Type}

/-- The recursion of `labelsFix`. -/
def labelsF (rec : OTree α → Budget (List α)) (t : OTree α) : Budget (List α) :=
  match t with
  | .node a cs => do
    let ls ← cs.mapM rec
    pure (a :: ls.flatten)

theorem labelsFix_eq : (labelsFix : OTree α → Budget (List α)) = Budget.fix labelsF := rfl

theorem labelsList_eq_flatten : ∀ cs : List (OTree α),
    OTree.labelsList cs = (cs.map OTree.labels).flatten
  | [] => rfl
  | c :: cs => by rw [OTree.labelsList, labelsList_eq_flatten cs]; simp

theorem labelsFix_total : ∀ (t : OTree α) (d b : ℕ), b ≤ d → t.labels.length ≤ b →
    (Budget.fixAux labelsF d t).raw b = some (t.labels, b - t.labels.length)
  | .node a cs, d, b, hbd, hb => by
    have hlen : (OTree.labels (.node a cs)).length =
        1 + ((cs.map OTree.labels).map List.length).sum := by
      rw [OTree.labels, labelsList_eq_flatten, List.length_cons, List.length_flatten]; omega
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [Budget.raw_fixAux_succ]
    have key := mapM_raw_forall₂ (f := Budget.fixAux labelsF d) List.length d
      (ys := cs) (ts := cs.map OTree.labels) (by
        rw [List.forall₂_map_right_iff, List.forall₂_same]
        intro c hc b' hb' hc'
        have := List.sizeOf_lt_of_mem hc
        exact labelsFix_total c d b' hb' hc') b (by omega) (by omega)
    show (do let ls ← cs.mapM (Budget.fixAux labelsF d); pure (a :: ls.flatten) :
      Budget (List α)).raw b = _
    simp only [Budget.raw_bind, key, Budget.raw_pure]
    rw [hlen, OTree.labels, labelsList_eq_flatten]
    congr 2
    omega
  termination_by t => sizeOf t

theorem labelsFix_run {t : OTree α} {B : ℕ} (h : t.labels.length ≤ B) :
    (labelsFix t).run B = some t.labels :=
  run_fix_of (fun d b hbd hb => labelsFix_total t d b hbd hb) h

theorem labelsFix_partial {t : OTree α} {B : ℕ} {ls : List α}
    (h : (labelsFix t).run B = some ls) : ls = t.labels :=
  run_fix_partial (F := labelsF) (fun t v => v = t.labels) (fun rec t b v b' hrec h => by
    obtain ⟨a, cs⟩ := t
    change (do let ls ← cs.mapM rec; pure (a :: ls.flatten) : Budget (List α)).raw b =
      some (v, b') at h
    simp only [Budget.raw_bind] at h
    split at h
    · simp at h
    · rename_i ls b1 hls
      simp only [Budget.raw_pure, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, mapM_partial OTree.labels cs (fun y _ b v b' h => hrec y b v b' h) _ _ _ hls,
        OTree.labels, labelsList_eq_flatten]) h

end LabelsFix

/-- The labels of the four trees of an instance, those of `t`, `t⋆` as labels
of `Σ`. -/
def allLabelsSpec (I : Instance) : List PLabel :=
  I.body.labels ++ I.head.labels ++ I.source.labels.map .lab ++ I.target.labels.map .lab

theorem allLabels_partial {I : Instance} {B : ℕ} {ls : List PLabel}
    (h : allLabels I B = some ls) : ls = allLabelsSpec I := by
  simp only [allLabels, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨b, hb, h', hh, s, hs, t, ht, rfl⟩ := h
  rw [labelsFix_partial hb, labelsFix_partial hh, labelsFix_partial hs, labelsFix_partial ht]
  rfl

theorem length_allLabelsSpec (I : Instance) : (allLabelsSpec I).length = nodes I := by
  simp [allLabelsSpec, nodes]
  omega

theorem foldr_max_le_of {l : List ℕ} {m : ℕ} (h : ∀ a ∈ l, a ≤ m) : l.foldr max 0 ≤ m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons]
    exact max_le (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem maxBits_le_of_allLabelsSpec {I : Instance} {m : ℕ}
    (h : ∀ l ∈ allLabelsSpec I, Nat.size (labelIdx l) ≤ m) : maxBits I ≤ m := by
  unfold maxBits
  suffices hall : ∀ a ∈ allBits I, a ≤ m from foldr_max_le_of hall
  intro a ha
  simp only [allBits, List.mem_append, List.mem_map] at ha
  rcases ha with ⟨l, hl, rfl⟩ | ⟨a', ha', rfl⟩
  · rw [PLabel.bits_eq]
    exact h l (by simp only [allLabelsSpec, List.mem_append] at hl ⊢; tauto)
  · have := h (.lab a') (by
      simp only [allLabelsSpec, List.mem_append, List.mem_map] at ha' ⊢
      rcases ha' with ha' | ha'
      · exact Or.inl (Or.inr ⟨a', ha', rfl⟩)
      · exact Or.inr ⟨a', ha', rfl⟩)
    simpa [labelIdx] using this

theorem validB_iff (I : Instance) (m : ℕ) (e : Elem) : validB I m e = true ↔ e.Valid I m := by
  cases e <;> simp [validB, Elem.Valid]

theorem mem_rels1 : ∀ R : Spec.L.Relations 1, R ∈ rels1 := by
  intro R; cases R <;> unfold rels1 <;>
    repeat (first | exact List.mem_cons_self .. | apply List.mem_cons_of_mem)

theorem mem_rels2 : ∀ R : Spec.L.Relations 2, R ∈ rels2 := by
  intro R; cases R <;> unfold rels2 <;>
    repeat (first | exact List.mem_cons_self .. | apply List.mem_cons_of_mem)

/-! ### Soundness of the check -/

theorem relRaw_agree {S : FinPresentation Spec.L} {I : Instance} (e : Fin S.card → Elem)
    (h1 : ∀ R : Spec.L.Relations 1, ∀ x, S.relBool R ![x] = relRaw I R ![e x])
    (h2 : ∀ R : Spec.L.Relations 2, ∀ x y, S.relBool R ![x, y] = relRaw I R ![e x, e y]) :
    ∀ (n : ℕ) (R : Spec.L.Relations n) (x : Fin n → Fin S.card),
      S.relBool R x = relRaw I R (fun j => e (x j)) := by
  intro n R x
  cases R <;>
  first
  | (have hx : x = ![x 0] := by funext j; fin_cases j; rfl
     rw [hx]; exact h1 _ (x 0))
  | (have hx : x = ![x 0, x 1] := by funext j; fin_cases j <;> rfl
     rw [hx]; exact h2 _ (x 0) (x 1))

theorem isoCheck_sound {S : FinPresentation Spec.L} {I : Instance} {m : ℕ}
    (h : isoCheck S I m = true) :
    Nonempty (Fin S.card ≃[Spec.L] Univ I m) ∧ maxBits I ≤ m := by
  simp only [isoCheck, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hv, hinj⟩, hl⟩, hr1⟩, hr2⟩ := h
  set e : Fin S.card → Elem := fun x => (elemOf S x).getD (.pos m) with he
  have hval : ∀ x, (e x).Valid I m := by
    intro x
    have := hv x
    rw [Option.any_eq_true] at this
    obtain ⟨v, hx, hv'⟩ := this
    simp only [he, hx, Option.getD_some]
    exact (validB_iff _ _ _).mp hv'
  have hinj' : Function.Injective e := by
    intro x y hxy
    rcases hinj x y with h | h
    · exact h
    · exact absurd hxy h
  obtain ⟨ls, hls, hlen, hbits⟩ : ∃ ls, allLabels I S.card = some ls ∧
      ls.length + m ≤ S.card ∧ ∀ l ∈ ls, Nat.size (labelIdx l) ≤ m := by
    revert hl
    cases allLabels I S.card with
    | none => simp
    | some ls =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      exact fun ⟨h1, h2⟩ => ⟨ls, rfl, h1, h2⟩
  rw [allLabels_partial hls] at hlen hbits
  refine ⟨?_, maxBits_le_of_allLabelsSpec hbits⟩
  let f : Fin S.card → Univ I m := fun x => ⟨e x, (mem_elems _ _ _).mpr (hval x)⟩
  have hf : Function.Injective f := fun x y hxy => hinj' (congrArg Subtype.val hxy)
  have hcard : Fintype.card (Univ I m) = nodes I + m := by
    rw [← Nat.card_eq_fintype_card, card_univ]
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hf, le_antisymm (Fintype.card_le_of_injective f hf) ?_⟩
    rw [hcard, Fintype.card_fin, ← length_allLabelsSpec]
    exact hlen
  have hagree := relRaw_agree e (fun R x => hr1 R (mem_rels1 R) x)
    (fun R x y => hr2 R (mem_rels2 R) x y)
  let eqv : Fin S.card ≃ Univ I m := Equiv.ofBijective f hbij
  refine ⟨{ toEquiv := eqv, map_fun' := fun f => isEmptyElim f, map_rel' := ?_ }⟩
  intro n R x
  change relRaw I R (fun j => e (x j)) = true ↔ S.relBool R x = true
  rw [hagree n R x]

/-! ### Completeness of the check on encodings -/

section Raw

variable (I : Instance)

@[simp] theorem relRaw_root (e : Elem) : relRaw I tpRoot ![e] = e.isRoot := rfl
@[simp] theorem relRaw_pos (e : Elem) : relRaw I tpPos ![e] = e.isPos := rfl
@[simp] theorem relRaw_body (e : Elem) : relRaw I tpBody ![e] = e.inTree .body := rfl
@[simp] theorem relRaw_head (e : Elem) : relRaw I tpHead ![e] = e.inTree .head := rfl
@[simp] theorem relRaw_source (e : Elem) : relRaw I tpSource ![e] = e.inTree .source := rfl
@[simp] theorem relRaw_target (e : Elem) : relRaw I tpTarget ![e] = e.inTree .target := rfl
@[simp] theorem relRaw_lab (e : Elem) : relRaw I tpLab ![e] = kindIs I isLab e := rfl
@[simp] theorem relRaw_nvar (e : Elem) : relRaw I tpNvar ![e] = kindIs I isNVar e := rfl
@[simp] theorem relRaw_tvar (e : Elem) : relRaw I tpTvar ![e] = kindIs I isTVar e := rfl
@[simp] theorem relRaw_ivar (e : Elem) : relRaw I tpIvar ![e] = kindIs I isIVar e := rfl
@[simp] theorem relRaw_firstChild (a b : Elem) :
    relRaw I tpFirstChild ![a, b] = firstChildRaw a b := rfl
@[simp] theorem relRaw_nextSibling (a b : Elem) :
    relRaw I tpNextSibling ![a, b] = nextSiblingRaw a b := rfl
@[simp] theorem relRaw_succ (a b : Elem) : relRaw I tpSucc ![a, b] = succRaw a b := rfl
@[simp] theorem relRaw_bit (a b : Elem) : relRaw I tpBit ![a, b] = bitRaw I a b := rfl

theorem relRaw_treeRel' (k : TreeKind) (e : Elem) : relRaw I (treeRel k) ![e] = e.inTree k := by
  cases k <;> rfl

end Raw

theorem firstChildRaw_node_iff (k : TreeKind) (p : List ℕ) (e : Elem) :
    firstChildRaw (.node k p) e = true ↔ e = .node k (0 :: p) := by
  rcases e with ⟨k', q⟩ | j <;> simp [firstChildRaw]
  aesop

theorem firstChildRaw_zero_iff (e : Elem) (k : TreeKind) (q : List ℕ) :
    firstChildRaw e (.node k (0 :: q)) = true ↔ e = .node k q := by
  rcases e with ⟨k', q'⟩ | j <;> simp [firstChildRaw]
  aesop

theorem firstChildRaw_succ (e : Elem) (k : TreeKind) (i : ℕ) (q : List ℕ) :
    firstChildRaw e (.node k ((i + 1) :: q)) = false := by
  rcases e with ⟨k', q'⟩ | j <;> simp [firstChildRaw]

theorem nextSiblingRaw_node_iff (k : TreeKind) (i : ℕ) (p : List ℕ) (e : Elem) :
    nextSiblingRaw (.node k (i :: p)) e = true ↔ e = .node k ((i + 1) :: p) := by
  rcases e with ⟨k', _ | ⟨j, q⟩⟩ | j <;> simp [nextSiblingRaw]
  aesop

theorem nextSiblingRaw_succ_iff (e : Elem) (k : TreeKind) (i : ℕ) (q : List ℕ) :
    nextSiblingRaw e (.node k ((i + 1) :: q)) = true ↔ e = .node k (i :: q) := by
  rcases e with ⟨k', _ | ⟨j, q'⟩⟩ | j <;> simp [nextSiblingRaw]
  aesop

theorem succRaw_pos_iff (i : ℕ) (e : Elem) : succRaw (.pos i) e = true ↔ e = .pos (i + 1) := by
  rcases e with ⟨k', q⟩ | j <;> simp [succRaw]

theorem succRaw_zero (e : Elem) : succRaw e (.pos 0) = false := by
  rcases e with ⟨k', q⟩ | j <;> simp [succRaw]

theorem succRaw_succ_iff (e : Elem) (i : ℕ) : succRaw e (.pos (i + 1)) = true ↔ e = .pos i := by
  rcases e with ⟨k', q⟩ | j <;> simp [succRaw]
  omega

theorem foldr_testBit (a : ℕ) : ∀ t j, a < 2 ^ (j + t) →
    (List.range' j t).foldr (fun i acc => 2 * acc + (a.testBit i).toNat) 0 = a / 2 ^ j := by
  intro t
  induction t with
  | zero => intro j h; simp at h; simp [Nat.div_eq_of_lt h]
  | succ t ih =>
    intro j h
    rw [List.range'_succ, List.foldr_cons, ih (j + 1) (by rwa [show j + 1 + t = j + (t + 1) by omega]),
      Nat.testBit_eq_decide_div_mod_eq, pow_succ, ← Nat.div_div_eq_div_mul]
    have := Nat.div_add_mod (a / 2 ^ j) 2
    rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ j) with h2 | h2 <;> simp [h2] at this ⊢ <;> omega

section Complete

open Coding

variable (S : FinPresentation Spec.L)

/-- The recursion of `chainFix`. -/
def chainF (R : Spec.L.Relations 2) (rec : Fin S.card → Budget (List (Fin S.card)))
    (x : Fin S.card) : Budget (List (Fin S.card)) :=
  match findEl S (fun y => r2 S R x y) with
  | none => pure [x]
  | some y => do
    let r ← rec y
    pure (x :: r)

theorem chainFix_eq (R : Spec.L.Relations 2) : chainFix S R = Budget.fix (chainF S R) := rfl

/-- The recursion of `buildFix`. -/
def buildF {α : Type} (lbl : Fin S.card → α) (rec : Fin S.card → Budget (OTree α))
    (x : Fin S.card) : Budget (OTree α) := do
  let ts ← (childrenOf S x).mapM rec
  pure (.node (lbl x) ts)

theorem buildFix_eq {α : Type} (lbl : Fin S.card → α) :
    buildFix S lbl = Budget.fix (buildF S lbl) := rfl

/-- The recursion of `addrFix`. -/
def addrF (rec : Fin S.card → Budget (List ℕ)) (x : Fin S.card) : Budget (List ℕ) :=
  if r1 S tpRoot x then pure []
  else
    match findEl S (fun y => r2 S tpFirstChild y x) with
    | some y => do
      let a ← rec y
      pure (0 :: a)
    | none =>
      match findEl S (fun y => r2 S tpNextSibling y x) with
      | some y => do
        let a ← rec y
        match a with
        | i :: q => pure ((i + 1) :: q)
        | [] => Budget.fail
      | none => Budget.fail

theorem addrFix_eq : addrFix S = Budget.fix (addrF S) := rfl

theorem findEl_eq_some {P : Fin S.card → Bool} {y : Fin S.card} (hy : P y = true)
    (hu : ∀ z, P z = true → z = y) : findEl S P = some y := by
  unfold findEl
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨y, List.mem_finRange y, hy⟩)
  rw [hz, hu z (List.find?_some hz)]

theorem findEl_eq_none {P : Fin S.card → Bool} (h : ∀ z, P z = false) : findEl S P = none :=
  List.find?_eq_none.mpr (fun z _ => by simp [h z])

variable {S} {J : Instance} {m : ℕ} (g : Fin S.card ≃[Spec.L] Univ J m)

include g in
theorem relBool_eq {n : ℕ} (R : Spec.L.Relations n) (x : Fin n → Fin S.card) :
    S.relBool R x = relRaw J R (fun j => (g (x j)).1) :=
  (Bool.eq_iff_iff.mpr (g.map_rel R x)).symm

theorem r1_eq (R : Spec.L.Relations 1) (x : Fin S.card) : r1 S R x = relRaw J R ![(g x).1] := by
  unfold r1
  rw [relBool_eq g]
  congr 1
  funext j
  fin_cases j
  rfl

theorem r2_eq (R : Spec.L.Relations 2) (x y : Fin S.card) :
    r2 S R x y = relRaw J R ![(g x).1, (g y).1] := by
  unfold r2
  rw [relBool_eq g]
  congr 1
  funext j
  fin_cases j <;> rfl

theorem valid_g (x : Fin S.card) : (g x).1.Valid J m := (mem_elems _ _ _).mp (g x).2

theorem g_inj {x y : Fin S.card} (h : (g x).1 = (g y).1) : x = y :=
  g.injective (Subtype.ext h)

theorem exists_pre {e : Elem} (h : e.Valid J m) : ∃ y : Fin S.card, (g y).1 = e :=
  ⟨g.symm ⟨e, (mem_elems _ _ _).mpr h⟩, by simp⟩

include g in
theorem card_eq : S.card = nodes J + m := by
  have := Nat.card_congr g.toEquiv
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, card_univ] at this
  exact this

include g in
theorem le_card_of_injOn (E : ℕ → Elem) (c : ℕ) (hE : ∀ i < c, (E i).Valid J m)
    (hinj : ∀ i j, i < c → j < c → E i = E j → i = j) : c ≤ S.card := by
  have := Nat.card_le_card_of_injective
    (fun i : Fin c => (⟨E i, (mem_elems _ _ _).mpr (hE i i.2)⟩ : Univ J m))
    (fun i j h => Fin.ext (hinj i j i.2 j.2 (congrArg Subtype.val h)))
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, card_univ, ← card_eq g] at this
  exact this

theorem chain_spec (R : Spec.L.Relations 2) (E : ℕ → Elem) (c : ℕ)
    (hE : ∀ i < c, (E i).Valid J m)
    (hR : ∀ i < c, ∀ y : Fin S.card,
      relRaw J R ![E i, (g y).1] = true ↔ (i + 1 < c ∧ (g y).1 = E (i + 1))) :
    ∀ t j (x : Fin S.card), j + t = c → j < c → (g x).1 = E j → ∀ d b, b ≤ d → t ≤ b →
      ∃ ys, (Budget.fixAux (chainF S R) d x).raw b = some (ys, b - t) ∧
        ys.map (fun y => (g y).1) = (List.range' j t).map E := by
  intro t
  induction t with
  | zero => intro j x h1 h2; omega
  | succ t ih =>
    intro j x hjt hj hx d b hbd htb
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [Budget.raw_fixAux_succ]
    have hr : ∀ y, r2 S R x y = true ↔ (j + 1 < c ∧ (g y).1 = E (j + 1)) := by
      intro y; rw [r2_eq g, hx]; exact hR j hj y
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have hn : findEl S (fun y => r2 S R x y) = none :=
        findEl_eq_none S fun z => by
          cases h : r2 S R x z
          · rfl
          · exact absurd ((hr z).mp h).1 (by omega)
      refine ⟨[x], ?_, ?_⟩
      · simp only [chainF, hn, Budget.raw_pure]
        simp
      · simp [hx]
    · obtain ⟨y, hy⟩ := exists_pre g (hE (j + 1) (by omega))
      have hs : findEl S (fun y => r2 S R x y) = some y :=
        findEl_eq_some S ((hr y).mpr ⟨by omega, hy⟩)
          fun z hz => g_inj g (((hr z).mp hz).2.trans hy.symm)
      obtain ⟨ys, hys, hmap⟩ := ih (j + 1) y (by omega) (by omega) hy d b (by omega) (by omega)
      refine ⟨x :: ys, ?_, ?_⟩
      · simp only [chainF, hs, Budget.raw_bind, hys, Budget.raw_pure]
        congr 2
        omega
      · simp [List.range'_succ, hmap, hx]

theorem chain_run (R : Spec.L.Relations 2) (E : ℕ → Elem) (c : ℕ)
    (hE : ∀ i < c, (E i).Valid J m)
    (hR : ∀ i < c, ∀ y : Fin S.card,
      relRaw J R ![E i, (g y).1] = true ↔ (i + 1 < c ∧ (g y).1 = E (i + 1)))
    (j : ℕ) (x : Fin S.card) (hj : j < c) (hx : (g x).1 = E j) (hc : c ≤ S.card) :
    ∃ ys, (chainFix S R x).run S.card = some ys ∧
      ys.map (fun y => (g y).1) = (List.range' j (c - j)).map E := by
  obtain ⟨ys, h, hmap⟩ := chain_spec g R E c hE hR (c - j) j x (by omega) hj hx S.card S.card
    le_rfl (by omega)
  exact ⟨ys, Budget.run_eq_some.mpr ⟨_, by rw [chainFix_eq, Budget.raw_fix]; exact h⟩, hmap⟩

theorem pos_lt (x : Fin S.card) (i : ℕ) (h : (g x).1 = .pos i) : i < m := by
  have := valid_g g x
  rw [h] at this
  exact this

theorem positions_spec : (positions S).map (fun y => (g y).1) = (List.range m).map Elem.pos := by
  unfold positions
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have hn : findEl S (isFirstPos S) = none := findEl_eq_none S fun z => by
      have : r1 S tpPos z = false := by
        rw [r1_eq g, relRaw_pos]
        rcases hz : (g z).1 with ⟨k, p⟩ | i
        · rfl
        · have := pos_lt g z i hz; omega
      simp [isFirstPos, this]
    have : List.range m = [] := by simp [hm]
    rw [hn, this]
    rfl
  · obtain ⟨y0, hy0⟩ := exists_pre g (show (Elem.pos 0).Valid J m from hm)
    have hfirst : findEl S (isFirstPos S) = some y0 := by
      apply findEl_eq_some
      · simp only [isFirstPos, r1_eq g, relRaw_pos, hy0, r2_eq g, relRaw_succ, succRaw_zero,
          Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
          List.any_eq_false]
        simp [Elem.isPos]
      · intro z hz
        simp only [isFirstPos, r1_eq g, relRaw_pos, r2_eq g, relRaw_succ, Bool.and_eq_true,
          Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, List.mem_finRange,
          true_implies, Bool.not_eq_true] at hz
        obtain ⟨h1, h2⟩ := hz
        rcases hzz : (g z).1 with ⟨k, p⟩ | (_ | i)
        · rw [hzz] at h1; simp [Elem.isPos] at h1
        · exact g_inj g (hzz.trans hy0.symm)
        · exfalso
          obtain ⟨y, hy⟩ := exists_pre g (show (Elem.pos i).Valid J m from
            by have := pos_lt g z _ hzz; simp only [Elem.Valid]; omega)
          have := h2 y
          rw [hzz, hy] at this
          simp [succRaw] at this
    rw [hfirst]
    dsimp only
    obtain ⟨ys, hrun, hmap⟩ := chain_run g tpSucc Elem.pos m (fun i hi => hi)
      (fun i hi y => by
        rw [relRaw_succ, succRaw_pos_iff]
        constructor
        · intro h; exact ⟨pos_lt g y _ h, h⟩
        · exact fun h => h.2) 0 y0 hm hy0 (by rw [card_eq g]; omega)
    rw [hrun, Option.getD_some, hmap, List.range_eq_range', Nat.sub_zero]

include g in
theorem length_positions : (positions S).length = m := by
  have := congrArg List.length (positions_spec g)
  simpa using this

theorem numOf_spec (hJ : maxBits J ≤ m) {x : Fin S.card} {k : TreeKind} {p : List ℕ}
    {l : PLabel} (hx : (g x).1 = .node k p) (hl : labelAt J k p = some l) :
    numOf S x = labelIdx l := by
  have hfold : ∀ ys : List (Fin S.card),
      ys.foldr (fun q acc => 2 * acc + (r2 S tpBit x q).toNat) 0 =
        (ys.map (fun y => (g y).1)).foldr
          (fun e acc => 2 * acc + (bitRaw J (.node k p) e).toNat) 0 := by
    intro ys
    rw [List.foldr_map]
    congr
    funext q acc
    rw [r2_eq g, hx, relRaw_bit]
  have hlt : labelIdx l < 2 ^ (0 + m) := by
    rw [Nat.zero_add]
    exact Nat.size_le.mp ((size_labelIdx_le hl).trans hJ)
  unfold numOf
  rw [hfold, positions_spec g, List.foldr_map]
  simp only [bitRaw, hl]
  rw [List.range_eq_range', foldr_testBit _ m 0 hlt, pow_zero, Nat.div_one]

theorem plabelOf_spec (hJ : maxBits J ≤ m) {x : Fin S.card} {k : TreeKind} {p : List ℕ}
    {l : PLabel} (hk : k = .body ∨ k = .head) (hx : (g x).1 = .node k p)
    (hl : labelAt J k p = some l) : plabelOf S x = l := by
  have hpat : patLabel J (.node k p) = some l := by
    rcases hk with rfl | rfl <;> exact hl
  have hnum := numOf_spec g hJ hx hl
  unfold plabelOf
  simp only [r1_eq g, relRaw_lab, relRaw_nvar, relRaw_tvar, hx, kindIs, hpat, hnum]
  cases l <;> simp [isLab, isNVar, isTVar, labelIdx]

theorem childrenOf_spec {α : Type} {k : TreeKind} {T : OTree α}
    (hT : ∀ q, (labelAt J k q).isSome = (subtreeAt T q).isSome)
    {x : Fin S.card} {p : List ℕ} {s : OTree α} (hx : (g x).1 = .node k p)
    (hs : subtreeAt T p = some s) :
    (childrenOf S x).map (fun y => (g y).1) =
      (List.range s.children.length).map (fun i => Elem.node k (i :: p)) := by
  have hvalid : ∀ i, (Elem.node k (i :: p)).Valid J m ↔ i < s.children.length := by
    intro i
    simp only [Elem.Valid, hT, subtreeAt_cons, hs, Option.bind_some]
    simp
  unfold childrenOf
  rcases Nat.eq_zero_or_pos s.children.length with hc | hc
  · have hn : findEl S (fun y => r2 S tpFirstChild x y) = none := findEl_eq_none S fun z => by
      cases h : r2 S tpFirstChild x z
      · rfl
      · rw [r2_eq g, hx, relRaw_firstChild, firstChildRaw_node_iff] at h
        have := (hvalid 0).mp (h ▸ valid_g g z)
        omega
    rw [hn, hc]
    rfl
  · obtain ⟨y0, hy0⟩ := exists_pre g ((hvalid 0).mpr hc)
    have hf : findEl S (fun y => r2 S tpFirstChild x y) = some y0 := by
      apply findEl_eq_some
      · rw [r2_eq g, hx, relRaw_firstChild, firstChildRaw_node_iff, hy0]
      · intro z hz
        rw [r2_eq g, hx, relRaw_firstChild, firstChildRaw_node_iff] at hz
        exact g_inj g (hz.trans hy0.symm)
    rw [hf]
    dsimp only
    obtain ⟨ys, hrun, hmap⟩ := chain_run g tpNextSibling (fun i => Elem.node k (i :: p))
      s.children.length (fun i hi => (hvalid i).mpr hi)
      (fun i hi y => by
        rw [relRaw_nextSibling, nextSiblingRaw_node_iff]
        constructor
        · intro h; exact ⟨(hvalid _).mp (h ▸ valid_g g y), h⟩
        · exact fun h => h.2) 0 y0 hc hy0
      (le_card_of_injOn g _ _ (fun i hi => (hvalid i).mpr hi) (fun i j _ _ h => by
        simpa using h))
    rw [hrun, Option.getD_some, hmap, List.range_eq_range', Nat.sub_zero]

theorem buildFix_spec {α : Type} {k : TreeKind} {T : OTree α}
    (hT : ∀ q, (labelAt J k q).isSome = (subtreeAt T q).isSome) (lbl : Fin S.card → α)
    (hl : ∀ y q t, (g y).1 = .node k q → subtreeAt T q = some t → lbl y = t.label) :
    ∀ (s : OTree α) (x : Fin S.card) (p : List ℕ), (g x).1 = .node k p →
      subtreeAt T p = some s → ∀ d b, b ≤ d → s.labels.length ≤ b →
        (Budget.fixAux (buildF S lbl) d x).raw b = some (s, b - s.labels.length)
  | .node a cs, x, p, hx, hs, d, b, hbd, hb => by
    have hlen : (OTree.labels (.node a cs)).length =
        1 + (cs.map fun t => t.labels.length).sum := by
      rw [OTree.labels, labelsList_eq_flatten, List.length_cons, List.length_flatten,
        List.map_map]
      simp only [Function.comp_def]
      omega
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [Budget.raw_fixAux_succ]
    have hch := childrenOf_spec g hT hx hs
    simp only [OTree.children] at hch
    have hylen : (childrenOf S x).length = cs.length := by
      simpa using congrArg List.length hch
    have hyi : ∀ i (h : i < (childrenOf S x).length),
        (g (childrenOf S x)[i]).1 = .node k (i :: p) := by
      intro i h
      have := List.getElem_of_eq hch (by simpa using h)
      simpa using this
    have key := mapM_raw_forall₂ (f := Budget.fixAux (buildF S lbl) d)
      (fun t => t.labels.length) d (ys := childrenOf S x) (ts := cs) (by
        rw [List.forall₂_iff_get]
        refine ⟨hylen, fun i h1 h2 b' hb' hc' => ?_⟩
        simp only [List.get_eq_getElem]
        have hmem := List.sizeOf_lt_of_mem (List.getElem_mem h2)
        exact buildFix_spec hT lbl hl cs[i] _ (i :: p) (hyi i h1)
          (by simp [subtreeAt_cons, hs, OTree.children]) d b' hb' hc') b (by omega) (by omega)
    rw [show buildF S lbl (Budget.fixAux (buildF S lbl) d) x =
      ((childrenOf S x).mapM (Budget.fixAux (buildF S lbl) d) >>=
        fun ts => pure (OTree.node (lbl x) ts)) from rfl]
    simp only [Budget.raw_bind, key, Budget.raw_pure]
    rw [hl x p _ hx hs, hlen]
    simp only [OTree.label, Option.some.injEq, Prod.mk.injEq, true_and]
    omega
  termination_by s => sizeOf s

theorem treeRoot_spec (k : TreeKind) : ∃ r, treeRoot S k = some r ∧ (g r).1 = .node k [] := by
  have hiff : ∀ e : Elem, (e.inTree k && e.isRoot) = true ↔ e = .node k [] := by
    intro e
    rcases e with ⟨k', _ | ⟨i, q⟩⟩ | j <;> simp [Elem.inTree, Elem.isRoot]
  obtain ⟨r, hr⟩ := exists_pre g (e := .node k [])
    ((mem_elems _ _ _).mp (root_mem J m k))
  refine ⟨r, ?_, hr⟩
  apply findEl_eq_some
  · rw [r1_eq g, r1_eq g, relRaw_treeRel', relRaw_root, hr]; simp [Elem.inTree, Elem.isRoot]
  · intro z hz
    rw [r1_eq g, r1_eq g, relRaw_treeRel', relRaw_root, hiff] at hz
    exact g_inj g (hz.trans hr.symm)

theorem buildTree_spec {α : Type} {k : TreeKind} {T : OTree α}
    (hT : ∀ q, (labelAt J k q).isSome = (subtreeAt T q).isSome) (lbl : Fin S.card → α)
    (hl : ∀ y q t, (g y).1 = .node k q → subtreeAt T q = some t → lbl y = t.label)
    (hlen : T.labels.length ≤ S.card) : buildTree S lbl k = some T := by
  obtain ⟨r, hr, hgr⟩ := treeRoot_spec g k
  unfold buildTree
  rw [hr, Option.bind_some, buildFix_eq]
  exact run_fix_of (fun d b hbd hb => buildFix_spec g hT lbl hl T r [] hgr rfl d b hbd hb) hlen

/-- The cost of `addrFix` on a node of address `p`. -/
def acost (p : List ℕ) : ℕ := 1 + (p.map (· + 1)).sum

theorem addrFix_spec (k : TreeKind) : ∀ (p : List ℕ) (x : Fin S.card), (g x).1 = .node k p →
    ∀ d b, b ≤ d → acost p ≤ b →
      (Budget.fixAux (addrF S) d x).raw b = some (p, b - acost p) := by
  intro p
  induction p with
  | nil =>
    intro x hx d b hbd hb
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by simp [acost] at hb; omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by simp [acost] at hb; omega⟩
    rw [Budget.raw_fixAux_succ]
    have : r1 S tpRoot x = true := by rw [r1_eq g, relRaw_root, hx]; rfl
    simp [addrF, this, acost]
  | cons i q ihq =>
    induction i with
    | zero =>
      intro x hx d b hbd hb
      have hc : acost (0 :: q) = acost q + 1 := by simp [acost]; omega
      obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      rw [Budget.raw_fixAux_succ]
      have hroot : r1 S tpRoot x = false := by rw [r1_eq g, relRaw_root, hx]; rfl
      have hv : (Elem.node k q).Valid J m := by
        have := valid_g g x
        rw [hx] at this
        exact labelAt_isSome_of_cons this
      obtain ⟨y, hy⟩ := exists_pre g hv
      have hf : findEl S (fun y => r2 S tpFirstChild y x) = some y := by
        apply findEl_eq_some
        · rw [r2_eq g, hx, hy, relRaw_firstChild, firstChildRaw_zero_iff]
        · intro z hz
          rw [r2_eq g, hx, relRaw_firstChild, firstChildRaw_zero_iff] at hz
          exact g_inj g (hz.trans hy.symm)
      simp only [addrF, hroot, hf, Bool.false_eq_true, ↓reduceIte, Budget.raw_bind,
        ihq y hy d b (by omega) (by omega), Budget.raw_pure, hc]
      congr 2
      omega
    | succ i ih =>
      intro x hx d b hbd hb
      have hc : acost ((i + 1) :: q) = acost (i :: q) + 1 := by simp [acost]; omega
      obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      rw [Budget.raw_fixAux_succ]
      have hroot : r1 S tpRoot x = false := by rw [r1_eq g, relRaw_root, hx]; rfl
      have hv : (Elem.node k (i :: q)).Valid J m := by
        have := valid_g g x
        rw [hx] at this
        exact labelAt_isSome_of_succ this
      obtain ⟨y, hy⟩ := exists_pre g hv
      have hn : findEl S (fun y => r2 S tpFirstChild y x) = none := findEl_eq_none S fun z => by
        rw [r2_eq g, hx, relRaw_firstChild, firstChildRaw_succ]
      have hf : findEl S (fun y => r2 S tpNextSibling y x) = some y := by
        apply findEl_eq_some
        · rw [r2_eq g, hx, hy, relRaw_nextSibling, nextSiblingRaw_succ_iff]
        · intro z hz
          rw [r2_eq g, hx, relRaw_nextSibling, nextSiblingRaw_succ_iff] at hz
          exact g_inj g (hz.trans hy.symm)
      simp only [addrF, hroot, hn, hf, Bool.false_eq_true, ↓reduceIte, Budget.raw_bind,
        ih y hy d b (by omega) (by omega), Budget.raw_pure, hc]
      congr 2
      omega

theorem labelAt_drop {k : TreeKind} {p : List ℕ} (h : (labelAt J k p).isSome) :
    ∀ i, (labelAt J k (p.drop i)).isSome := by
  intro i
  induction i generalizing p with
  | zero => simpa using h
  | succ i ih =>
    cases p with
    | nil => simpa using h
    | cons j p => exact ih (labelAt_isSome_of_cons h)

theorem labelAt_lower {k : TreeKind} {i : ℕ} {q : List ℕ} (h : (labelAt J k (i :: q)).isSome) :
    ∀ j ≤ i, (labelAt J k (j :: q)).isSome := by
  induction i with
  | zero => intro j hj; obtain rfl : j = 0 := by omega
            exact h
  | succ i ih =>
    intro j hj
    rcases Nat.lt_or_ge j (i + 1) with hj' | hj'
    · exact ih (labelAt_isSome_of_succ h) j (by omega)
    · obtain rfl : j = i + 1 := by omega
      exact h

include g in
theorem acost_le {k : TreeKind} {p : List ℕ} (h : (labelAt J k p).isSome) :
    acost p ≤ S.card * S.card + 1 := by
  have hlen : p.length + 1 ≤ S.card :=
    le_card_of_injOn g (fun i => .node k (p.drop i)) (p.length + 1)
      (fun i _ => labelAt_drop h i) (fun i j hi hj hij => by
        simp only [Elem.node.injEq] at hij
        have := congrArg List.length hij.2
        simp only [List.length_drop] at this
        omega)
  have hidx : ∀ j ∈ p, j + 1 ≤ S.card := by
    intro j hj
    obtain ⟨l1, q, rfl⟩ := List.append_of_mem hj
    have hq : (labelAt J k (j :: q)).isSome := by simpa using labelAt_drop h l1.length
    exact le_card_of_injOn g (fun i => .node k (i :: q)) (j + 1)
      (fun i hi => labelAt_lower hq i (by omega)) (fun i j _ _ hij => by simpa using hij)
  have hsum := sum_le_length_mul (p.map (· + 1)) S.card (by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    exact hidx j hj)
  rw [List.length_map] at hsum
  have : p.length * S.card ≤ S.card * S.card := Nat.mul_le_mul_right _ (by omega)
  unfold acost
  omega

theorem elemOf_spec (x : Fin S.card) : elemOf S x = some (g x).1 := by
  unfold elemOf
  rcases hx : (g x).1 with ⟨k, p⟩ | i
  · have hpos : r1 S tpPos x = false := by rw [r1_eq g, relRaw_pos, hx]; rfl
    have hkind : kindOf S x = some k := by
      cases k <;> simp [kindOf, r1_eq g, hx, Elem.inTree]
    have hv : (labelAt J k p).isSome := by
      have := valid_g g x
      rw [hx] at this
      exact this
    have hrun : (addrFix S x).run (S.card * S.card + 1) = some p := by
      rw [addrFix_eq]
      exact run_fix_of (fun d b hbd hb => addrFix_spec g k p x hx d b hbd hb) (acost_le g hv)
    simp [hpos, hkind, hrun]
  · have hpos : r1 S tpPos x = true := by rw [r1_eq g, relRaw_pos, hx]; rfl
    have hi := pos_lt g x i hx
    have hmap := positions_spec g
    have hlen := length_positions g
    have hnd : (positions S).Nodup := by
      apply List.Nodup.of_map (fun y => (g y).1)
      rw [hmap]
      exact List.nodup_range.map fun _ _ h => by cases h; rfl
    have hget : (positions S)[i]'(by omega) = x := by
      apply g_inj g
      rw [hx]
      have := List.getElem_of_eq hmap (i := i) (by simp; omega)
      simpa using this
    simp only [hpos, ↓reduceIte]
    rw [← hget, hnd.idxOf_getElem]

include g in
theorem allLabels_spec : allLabels J S.card = some (allLabelsSpec J) := by
  have hn := card_eq g
  simp only [nodes] at hn
  simp only [allLabels, labelsFix_run (show J.body.labels.length ≤ S.card by omega),
    labelsFix_run (show J.head.labels.length ≤ S.card by omega),
    labelsFix_run (show J.source.labels.length ≤ S.card by omega),
    labelsFix_run (show J.target.labels.length ≤ S.card by omega)]
  rfl

include g in
theorem decodeInst_spec (hJ : maxBits J ≤ m) : decodeInst S = some J := by
  have hn := card_eq g
  simp only [nodes] at hn
  have hb : buildTree S (plabelOf S) .body = some J.body :=
    buildTree_spec g (fun q => by simp [labelAt]) _ (fun y q t hy ht =>
      plabelOf_spec g hJ (Or.inl rfl) hy (by simp [labelAt, ht])) (by omega)
  have hh : buildTree S (plabelOf S) .head = some J.head :=
    buildTree_spec g (fun q => by simp [labelAt]) _ (fun y q t hy ht =>
      plabelOf_spec g hJ (Or.inr rfl) hy (by simp [labelAt, ht])) (by omega)
  have hs : buildTree S (numOf S) .source = some J.source :=
    buildTree_spec g (fun q => by simp [labelAt]) _ (fun y q t hy ht =>
      (numOf_spec g hJ hy (l := .lab t.label) (by simp [labelAt, ht])).trans rfl) (by omega)
  have ht : buildTree S (numOf S) .target = some J.target :=
    buildTree_spec g (fun q => by simp [labelAt]) _ (fun y q t hy ht =>
      (numOf_spec g hJ hy (l := .lab t.label) (by simp [labelAt, ht])).trans rfl) (by omega)
  simp only [decodeInst, hb, hh, hs, ht]
  rfl

include g in
theorem isoCheck_complete (hJ : maxBits J ≤ m) : isoCheck S J m = true := by
  have he : ∀ x, (elemOf S x).getD (.pos m) = (g x).1 := fun x => by rw [elemOf_spec g]; rfl
  simp only [isoCheck, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, he, allLabels_spec g]
  refine ⟨⟨⟨⟨fun x => ?_, fun x y => ?_⟩, ?_⟩, fun R _ x => ?_⟩, fun R _ x y => ?_⟩
  · rw [elemOf_spec g]
    simp [validB_iff, valid_g g x]
  · by_cases h : x = y
    · exact Or.inl h
    · exact Or.inr fun h' => h (g_inj g h')
  · have hn := card_eq g
    simp only [decide_eq_true_eq]
    refine ⟨by rw [length_allLabelsSpec]; omega, fun l hl => ?_⟩
    refine le_trans (le_foldr_max ?_) hJ
    simp only [allLabelsSpec, List.mem_append, List.mem_map] at hl
    simp only [allBits, List.mem_append, List.mem_map]
    rcases hl with ((hl | hl) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
    · exact Or.inl ⟨l, Or.inl hl, PLabel.bits_eq l⟩
    · exact Or.inl ⟨l, Or.inr hl, PLabel.bits_eq l⟩
    · exact Or.inr ⟨a, Or.inl ha, rfl⟩
    · exact Or.inr ⟨a, Or.inr ha, rfl⟩
  · exact r1_eq g R x
  · exact r2_eq g R x y

end Complete

theorem decode_sound (S : FinPresentation Spec.L) :
    IsYes (decode S) ↔ problem (Fin S.card) := by
  have hcomplete : problem (Fin S.card) →
      ∃ I, decodeInst S = some I ∧ isoCheck S I (positions S).length = true := by
    rintro ⟨J, m, hJ, -, ⟨g⟩⟩
    refine ⟨J, decodeInst_spec g hJ, ?_⟩
    rw [length_positions g]
    exact isoCheck_complete g hJ
  unfold decode
  split
  · rename_i I hI
    split
    · rename_i hc
      obtain ⟨⟨f⟩, hm⟩ := isoCheck_sound hc
      constructor
      · exact fun hy => ⟨I, _, hm, hy, ⟨f⟩⟩
      · rintro ⟨J, m', hJ, hy, ⟨g'⟩⟩
        rw [eq_of_iso (g'.comp f.symm) hm hJ]
        exact hy
    · rename_i hc
      refine ⟨fun h => absurd h not_isYes_noInstance, fun hp => ?_⟩
      obtain ⟨I', hI', hc'⟩ := hcomplete hp
      rw [hI] at hI'
      cases hI'
      exact absurd hc' hc
  · rename_i hI
    refine ⟨fun h => absurd h not_isYes_noInstance, fun hp => ?_⟩
    obtain ⟨I', hI', -⟩ := hcomplete hp
    rw [hI] at hI'
    cases hI'

/-- The decoding of structures into instances. -/
def decoding : Decoding Spec.L wellFormed Problem.IsYes problem where
  dec S := some (decode S)
  sound S I h := by
    obtain rfl : decode S = I := Option.some_injective _ h
    exact decode_sound S
  total _ _ _ := rfl

end Spec

/-- Theorem 14: testing whether a tree pattern transformation with interval
variables, each occurring at most once in the body and at most once in the
head, transforms a tree into a tree is NP-hard. -/
def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)
