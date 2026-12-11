import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Difference
import DescriptiveComplexity.Syntax

/-!
# ⪯^cod-specialization-verification on finite structures

The decision problems of `Problem` (Corollary 4.15, item 2, of ten Cate, Kolaitis, Lutz,
"Query Repairs", ICDT 2025), restated over finite relational structures with the
`DescriptiveComplexity` library.

An instance is a finite labelled tree:

* a root node, whose children are, in this order, the query `q`, the positive examples,
  the negative examples, and the candidate `q'`;
* a CQ node (`qry` or `cand`) has as children its answer variables (number nodes), then
  its body atoms (atom nodes);
* an example node (`pos` or `neg`) has as children the values of its tuple (number
  nodes), then its facts (atom nodes);
* an atom node has as children its relation name, then its arguments (number nodes);
* a number node has as children its binary digits (bit nodes), least significant first,
  with no leading zero (the number `0` is the single digit `0`).

The universe of the encoded structure is the set of nodes; `child x p` says that `x` is
a child of `p`, `lt x y` that `x` and `y` are children of the same node with `x` before
`y`; one unary relation per kind of node, and `one x` for the digits equal to `1`.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-! ## The vocabulary -/

/-- The kinds of nodes of an encoded instance. -/
inductive Kind
  /-- The root node of the instance. -/
  | root
  /-- The node of the input query `q`. -/
  | qry
  /-- The node of the candidate query `q'`. -/
  | cand
  /-- The node of a positive example. -/
  | pos
  /-- The node of a negative example. -/
  | neg
  /-- The node of an atom of a CQ, or of a fact of an example. -/
  | atom
  /-- The node of an occurrence of a number (relation name, variable, or value). -/
  | num
  /-- A binary digit of a number. -/
  | bit
  deriving DecidableEq, Repr

instance : Fintype Kind :=
  ⟨⟨[Kind.root, .qry, .cand, .pos, .neg, .atom, .num, .bit], by decide⟩,
    fun k => by cases k <;> decide⟩

/-- The relation symbols, indexed by arity. -/
inductive Rel : ℕ → Type
  /-- `kind k x`: the node `x` has kind `k`. -/
  | kind : Kind → Rel 1
  /-- `one x`: the digit `x` is `1`. -/
  | one : Rel 1
  /-- `child x p`: the node `x` is a child of the node `p`. -/
  | child : Rel 2
  /-- `lt x y`: `x` and `y` are children of the same node, `x` before `y`. -/
  | lt : Rel 2
  deriving DecidableEq

/-- The relational vocabulary of encoded instances. -/
abbrev Lang : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

/-- The vocabulary of the problem for the bound `N` (the same for every bound). -/
abbrev L (_ : Problem.Param) : FirstOrder.Language.{0, 0} := Lang

instance : Lang.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

instance (q : Problem.Param) : (L q).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The symbol `kind k`. -/
def kindSym (k : Kind) : Lang.Relations 1 := Rel.kind k
/-- The symbol `one`. -/
def oneSym : Lang.Relations 1 := Rel.one
/-- The symbol `child`. -/
def childSym : Lang.Relations 2 := Rel.child
/-- The symbol `lt`. -/
def ltSym : Lang.Relations 2 := Rel.lt

section Predicates

variable {A : Type} [Lang.Structure A]

/-- The node `a` has kind `k`. -/
def KindR (k : Kind) (a : A) : Prop := RelMap (kindSym k) ![a]

/-- The digit `a` is `1`. -/
def OneR (a : A) : Prop := RelMap oneSym ![a]

/-- The node `a` is a child of the node `p`. -/
def ChildR (a p : A) : Prop := RelMap childSym ![a, p]

/-- The node `a` comes before its sibling `b`. -/
def LtR (a b : A) : Prop := RelMap ltSym ![a, b]

/-- The node `a` has kind `k` and no other kind, and is marked `one` exactly when
`b = true`. -/
def HasLabel (a : A) (k : Kind) (b : Bool) : Prop :=
  (∀ k', KindR k' a ↔ k' = k) ∧ (OneR a ↔ b = true)

end Predicates

/-! ## Labelled trees -/

/-- A finite tree whose nodes carry a kind and a bit, with an ordered list of children. -/
inductive T
  /-- A node with its kind, its bit (meaningful for digits only) and its children. -/
  | node : Kind → Bool → List T → T

namespace T

/-- The kind of the root of a tree. -/
def kind : T → Kind
  | node k _ _ => k

/-- The bit of the root of a tree. -/
def val : T → Bool
  | node _ b _ => b

/-- The children of the root of a tree. -/
def children : T → List T
  | node _ _ cs => cs

@[simp] theorem kind_node (k : Kind) (b : Bool) (cs : List T) : (node k b cs).kind = k := rfl
@[simp] theorem val_node (k : Kind) (b : Bool) (cs : List T) : (node k b cs).val = b := rfl
@[simp] theorem children_node (k : Kind) (b : Bool) (cs : List T) :
    (node k b cs).children = cs := rfl

end T

/-! ## Reading a tree off a structure -/

section Read

variable {A : Type} [Lang.Structure A]

/-- `ReadTree a t`: the subtree of the structure rooted at the element `a` is `t`. The
node `a` has the label of `t`, and its children, listed in the order `lt`, are read as
the children of `t`. -/
inductive ReadTree : A → T → Prop
  | mk {a : A} {k : Kind} {b : Bool} {cs : List T} (g : Fin cs.length → A) :
      HasLabel a k b → (∀ c, ChildR c a ↔ ∃ i, g i = c) →
      (∀ i j, i < j ↔ LtR (g i) (g j)) → (∀ i, ReadTree (g i) cs[i]) →
      ReadTree a (.node k b cs)

omit [Lang.Structure A] in
/-- Two listings of the same set, both increasing and decreasing exactly as an order
relation `R`, coincide. -/
theorem listing_unique {n m : ℕ} {P : A → Prop} {R : A → A → Prop}
    (g : Fin n → A) (g' : Fin m → A) (hg : ∀ c, P c ↔ ∃ i, g i = c)
    (hg' : ∀ c, P c ↔ ∃ i, g' i = c) (og : ∀ i j, i < j ↔ R (g i) (g j))
    (og' : ∀ i j, i < j ↔ R (g' i) (g' j)) :
    ∃ h : n = m, ∀ i, g' (Fin.cast h i) = g i := by
  have inj : ∀ {k : ℕ} (f : Fin k → A), (∀ i j, i < j ↔ R (f i) (f j)) →
      Function.Injective f := by
    intro k f hf i j hij
    rcases lt_trichotomy i j with h | h | h
    · have := (hf i j).mp h
      rw [hij] at this
      exact absurd ((hf j j).mpr this) (lt_irrefl _)
    · exact h
    · have := (hf j i).mp h
      rw [hij] at this
      exact absurd ((hf j j).mpr this) (lt_irrefl _)
  have ex : ∀ i, ∃ j, g' j = g i := fun i => (hg' (g i)).mp ((hg (g i)).mpr ⟨i, rfl⟩)
  choose σ hσ using ex
  have mono : StrictMono σ := by
    intro i j hij
    have h := (og i j).mp hij
    rw [← hσ i, ← hσ j] at h
    exact (og' _ _).mpr h
  have surj : Function.Surjective σ := by
    intro j
    obtain ⟨i, hi⟩ := (hg (g' j)).mp ((hg' (g' j)).mpr ⟨j, rfl⟩)
    exact ⟨i, inj g' og' ((hσ i).trans hi)⟩
  have hnm : n = m := by
    simpa using Fintype.card_congr (Equiv.ofBijective σ ⟨mono.injective, surj⟩)
  refine ⟨hnm, fun i => ?_⟩
  have hcast : StrictMono (Fin.cast hnm) := fun a b h => h
  have heq : σ = Fin.cast hnm :=
    (StrictMono.range_inj_of_wellFoundedLT mono hcast).mp (by
      rw [surj.range_eq]
      exact (Set.range_eq_univ.mpr fun j => ⟨Fin.cast hnm.symm j, by simp⟩).symm)
  rw [← hσ i, heq]

/-- The tree read at an element is unique. -/
theorem ReadTree.unique {a : A} {t : T} (h : ReadTree a t) : ∀ t', ReadTree a t' → t = t' := by
  induction h with
  | @mk a k b cs g hl hc ho _ ih =>
    intro t' h'
    obtain ⟨g', hl', hc', ho', hr'⟩ := h'
    rename_i k' b' cs'
    have hk : k = k' := ((hl'.1 k).mp ((hl.1 k).mpr rfl))
    have hb : b = b' := by
      cases b <;> cases b'
      · rfl
      · exact absurd (hl.2.mp (hl'.2.mpr rfl)) (by simp)
      · exact absurd (hl'.2.mp (hl.2.mpr rfl)) (by simp)
      · rfl
    obtain ⟨hn, hgg⟩ := listing_unique g g' hc hc' ho ho'
    subst hk hb
    congr 1
    apply List.ext_getElem hn
    intro i h1 h2
    have := ih ⟨i, h1⟩ _ (by
      have := hr' (Fin.cast hn ⟨i, h1⟩)
      rw [hgg] at this
      exact this)
    simpa using this

/-- An isomorphism carries the tree read at an element to its image. -/
theorem ReadTree.map {B : Type} [Lang.Structure B] (e : A ≃[Lang] B) {a : A} {t : T}
    (h : ReadTree a t) : ReadTree (e a) t := by
  induction h with
  | @mk a k b cs g hl hc ho _ ih =>
    refine ReadTree.mk (fun i => e (g i)) ⟨fun k' => ?_, ?_⟩ (fun c => ?_) (fun i j => ?_) ih
    · rw [KindR, ← relMap_equiv₁ e]
      exact hl.1 k'
    · rw [OneR, ← relMap_equiv₁ e]
      exact hl.2
    · have := hc (e.symm c)
      rw [ChildR, relMap_equiv₂ e, Language.Equiv.apply_symm_apply] at this
      rw [ChildR, this]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i, by rw [hi]; simp⟩
      · rintro ⟨i, hi⟩
        exact ⟨i, by rw [← hi]; simp⟩
    · rw [ho i j, LtR, LtR, relMap_equiv₂ e]

end Read

/-! ## Concrete instances as trees -/

/-- The binary digits of a number, least significant first, without leading zero; the
number `0` has the single digit `0`. There are `Problem.numSize n` of them. -/
def bitsOf (n : ℕ) : List Bool := if n = 0 then [false] else n.bits

/-- The number written by a list of binary digits, least significant first. -/
def bitsVal (l : List Bool) : ℕ := l.foldr (fun b acc => Nat.bit b acc) 0

/-- The tree of a number: a `num` node whose children are its digits. -/
def numT (n : ℕ) : T := .node .num false ((bitsOf n).map fun b => .node .bit b [])

/-- The tree of an atom or a fact: an `atom` node whose children are the numbers of its
relation name and of its arguments, in this order. -/
def atomT (a : Problem.Atom) : T := .node .atom false ((a.rel :: a.args).map numT)

/-- The tree of a CQ, as a node of kind `k` (`qry` or `cand`): its answer variables,
then its body atoms. -/
def cqT (k : Kind) (q : Problem.CQ) : T :=
  .node k false (q.answer.map numT ++ q.body.map atomT)

/-- The tree of a data example, as a node of kind `k` (`pos` or `neg`): the values of
its tuple, then its facts. -/
def exT (k : Kind) (e : Problem.DataExample) : T :=
  .node k false (e.tuple.map numT ++ e.facts.map atomT)

/-- The tree of an instance: a `root` node whose children are the query, the positive
examples, the negative examples, and the candidate, in this order. -/
def toTree (x : Problem.Instance) : T :=
  .node .root false
    ([cqT .qry x.query] ++ x.pos.map (exT .pos) ++ x.neg.map (exT .neg) ++
      [cqT .cand x.candidate])

/-- The number read from the digits below a `num` node. -/
def numOf (t : T) : ℕ := bitsVal (t.children.map T.val)

/-- The numbers read from the `num` nodes of a list of nodes. -/
def numsOf (cs : List T) : List ℕ := (cs.filter fun c => c.kind == .num).map numOf

/-- The atom read from an `atom` node: its first number is the relation name, the others
are the arguments. -/
def atomOf (t : T) : Problem.Atom :=
  ⟨(numsOf t.children).headD 0, (numsOf t.children).tail⟩

/-- The atoms read from the `atom` nodes of a list of nodes. -/
def atomsOf (cs : List T) : List Problem.Atom :=
  (cs.filter fun c => c.kind == .atom).map atomOf

/-- The CQ read from a CQ node. -/
def cqOf (t : T) : Problem.CQ := ⟨numsOf t.children, atomsOf t.children⟩

/-- The data example read from an example node. -/
def exOf (t : T) : Problem.DataExample := ⟨atomsOf t.children, numsOf t.children⟩

/-- The instance read from a root node: the first child of kind `qry` is the query, the
first of kind `cand` the candidate, and the children of kinds `pos` and `neg` the
examples. -/
def ofTree (t : T) : Problem.Instance where
  query := cqOf ((t.children.find? fun c => c.kind == .qry).getD (.node .qry false []))
  pos := (t.children.filter fun c => c.kind == .pos).map exOf
  neg := (t.children.filter fun c => c.kind == .neg).map exOf
  candidate := cqOf ((t.children.find? fun c => c.kind == .cand).getD (.node .cand false []))

theorem bitsVal_bits (n : ℕ) : bitsVal n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => simp [bitsVal]
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · obtain ⟨rfl, rfl⟩ := h
      simp [bitsVal]
    · rw [Nat.bits_append_bit _ _ (fun hn => by cases b <;> simp_all)]
      simp only [bitsVal, List.foldr_cons] at ih ⊢
      rw [ih]

theorem bitsVal_bitsOf (n : ℕ) : bitsVal (bitsOf n) = n := by
  unfold bitsOf
  split_ifs with h
  · subst h; rfl
  · exact bitsVal_bits n

theorem numOf_numT (n : ℕ) : numOf (numT n) = n := by
  simp [numOf, numT, List.map_map, Function.comp_def, bitsVal_bitsOf]

theorem numsOf_append (l l' : List T) : numsOf (l ++ l') = numsOf l ++ numsOf l' := by
  simp [numsOf]

theorem atomsOf_append (l l' : List T) : atomsOf (l ++ l') = atomsOf l ++ atomsOf l' := by
  simp [atomsOf]

@[simp] theorem kind_numT (n : ℕ) : (numT n).kind = .num := rfl
@[simp] theorem kind_atomT (a : Problem.Atom) : (atomT a).kind = .atom := rfl
@[simp] theorem kind_cqT (k : Kind) (q : Problem.CQ) : (cqT k q).kind = k := rfl
@[simp] theorem kind_exT (k : Kind) (e : Problem.DataExample) : (exT k e).kind = k := rfl

theorem numsOf_numT (l : List ℕ) : numsOf (l.map numT) = l := by
  simp [numsOf, List.filter_map, Function.comp_def, numOf_numT]

theorem atomsOf_numT (l : List ℕ) : atomsOf (l.map numT) = [] := by
  simp [atomsOf, List.filter_map, Function.comp_def]

theorem numsOf_atomT (l : List Problem.Atom) : numsOf (l.map atomT) = [] := by
  simp [numsOf, List.filter_map, Function.comp_def]

theorem atomOf_atomT (a : Problem.Atom) : atomOf (atomT a) = a := by
  simp only [atomOf, atomT, T.children_node]
  rw [numsOf_numT]
  rfl

theorem atomsOf_atomT (l : List Problem.Atom) : atomsOf (l.map atomT) = l := by
  simp [atomsOf, List.filter_map, Function.comp_def, atomOf_atomT]

theorem cqOf_cqT (k : Kind) (q : Problem.CQ) : cqOf (cqT k q) = q := by
  simp only [cqOf, cqT, T.children_node, numsOf_append, atomsOf_append, numsOf_numT,
    numsOf_atomT, atomsOf_numT, atomsOf_atomT, List.append_nil, List.nil_append]

theorem exOf_exT (k : Kind) (e : Problem.DataExample) : exOf (exT k e) = e := by
  simp only [exOf, exT, T.children_node, numsOf_append, atomsOf_append, numsOf_numT,
    numsOf_atomT, atomsOf_numT, atomsOf_atomT, List.append_nil, List.nil_append]

theorem find?_false {α : Type*} (l : List α) : l.find? (fun _ => false) = none := by
  simp [List.find?_eq_none]

theorem ofTree_toTree (x : Problem.Instance) : ofTree (toTree x) = x := by
  obtain ⟨q, p, n, c⟩ := x
  have h1 : (Kind.pos == Kind.cand) = false := rfl
  have h2 : (Kind.neg == Kind.cand) = false := rfl
  simp [ofTree, toTree, List.find?_append, List.filter_map, Function.comp_def,
    cqOf_cqT, exOf_exT, h1, h2, find?_false]

/-! ## The decision problem -/

/-- The structure is a yes-instance: some element of kind `root` carries a tree whose
instance is a yes-instance. -/
def Holds (N : Problem.Param) (A : Type) [Lang.Structure A] : Prop :=
  ∃ (a : A) (t : T), ReadTree a t ∧ t.kind = .root ∧ Problem.IsYes N (ofTree t)

theorem holds_of_equiv (N : Problem.Param) {A B : Type} [Lang.Structure A] [Lang.Structure B]
    (e : A ≃[Lang] B) : Holds N A → Holds N B := by
  rintro ⟨a, t, h, hk, hy⟩
  exact ⟨e a, t, h.map e, hk, hy⟩

/-- ⪯^cod-specialization-verification with at most `N` examples, on finite structures. -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds := fun A _ => Holds q A
  iso_invariant := fun e => ⟨holds_of_equiv q e, holds_of_equiv q e.symm⟩

/-! ## The structure of a tree

The nodes of a tree are named by their *reversed addresses*: the empty list is the root,
and `i :: p` is the `i`-th child (from `0`) of the node `p`. -/

namespace T

/-- The subtree at a reversed address, if there is one. -/
def getR (t : T) : List ℕ → Option T
  | [] => some t
  | i :: p => (t.getR p).bind fun s => s.children[i]?

theorem sizeOf_lt (k : Kind) (b : Bool) (cs : List T) {c : T} (h : c ∈ cs) :
    sizeOf c < sizeOf (node k b cs) := by
  have := List.sizeOf_lt_of_mem h
  simp only [node.sizeOf_spec]
  omega

theorem map_finRange_getElem {α β : Type*} (cs : List α) (f : α → β) :
    (List.finRange cs.length).map (fun i => f cs[i]) = cs.map f := by
  rw [← List.ofFn_eq_map]
  apply List.ext_getElem <;> simp

/-- The reversed addresses of all nodes of a tree. -/
def addrs : T → List (List ℕ)
  | node _ _ cs =>
    [] :: (List.finRange cs.length).flatMap fun i => (cs[i].addrs).map (· ++ [i.val])
termination_by t => t
decreasing_by apply sizeOf_lt; simp

theorem addrs_node (k : Kind) (b : Bool) (cs : List T) :
    (node k b cs).addrs =
      [] :: (List.finRange cs.length).flatMap fun i => (cs[i].addrs).map (· ++ [i.val]) := by
  rw [addrs]

theorem getR_append_single (t : T) (i : ℕ) :
    ∀ q, t.getR (q ++ [i]) = (t.children[i]?).bind fun s => s.getR q
  | [] => by simp [getR]
  | j :: q => by
    simp only [List.cons_append, getR, getR_append_single t i q, Option.bind_assoc]

theorem mem_addrs : ∀ (t : T) (a : List ℕ), a ∈ t.addrs ↔ (t.getR a).isSome
  | node k b cs, a => by
    rw [addrs_node]
    rcases List.eq_nil_or_concat' a with rfl | ⟨q, i, rfl⟩
    · simp [getR]
    · simp only [List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
        getR_append_single, children_node]
      constructor
      · rintro (h | ⟨j, r, hr, he⟩)
        · simp at h
        · obtain ⟨rfl, h2⟩ := List.append_inj' he rfl
          simp only [List.cons.injEq, and_true] at h2
          subst h2
          rw [List.getElem?_eq_getElem j.2]
          simpa using (mem_addrs cs[j] r).mp hr
      · intro h
        have hi : i < cs.length := by
          by_contra hc
          rw [List.getElem?_eq_none (by omega)] at h
          simp at h
        rw [List.getElem?_eq_getElem hi] at h
        exact Or.inr ⟨⟨i, hi⟩, q, (mem_addrs cs[i] q).mpr (by simpa using h), rfl⟩
termination_by t => t
decreasing_by all_goals (apply sizeOf_lt; simp)

theorem nodup_addrs : ∀ t : T, t.addrs.Nodup
  | node k b cs => by
    rw [addrs_node]
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · simp
    · refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
      · exact (nodup_addrs cs[i]).map fun x y h => List.append_cancel_right h
      · refine (List.nodup_finRange _).pairwise_of_forall_ne fun i _ j _ hij => ?_
        simp only [Function.onFun, List.disjoint_left, List.mem_map]
        rintro _ ⟨x, _, rfl⟩ ⟨y, _, he⟩
        have h2 := (List.append_inj' he rfl).2
        simp only [List.cons.injEq, and_true] at h2
        exact hij (Fin.ext h2.symm)
termination_by t => t
decreasing_by apply sizeOf_lt; simp

/-- The number of nodes of a tree. -/
def count (t : T) : ℕ := t.addrs.length

theorem count_node (k : Kind) (b : Bool) (cs : List T) :
    (node k b cs).count = 1 + (cs.map count).sum := by
  rw [count, addrs_node, List.length_cons, List.length_flatMap]
  have : (List.map (fun i : Fin cs.length => ((cs[i].addrs).map (· ++ [i.val])).length)
      (List.finRange cs.length)) = cs.map count := by
    simpa [count] using map_finRange_getElem cs count
  rw [this]; omega

end T

/-- The nodes of a tree, as a type: the reversed addresses at which there is a node. -/
def U (t : T) : Type := {a : List ℕ // (t.getR a).isSome}

instance (t : T) : DecidableEq (U t) :=
  inferInstanceAs (DecidableEq {a : List ℕ // (t.getR a).isSome})

/-- The nodes of a tree, enumerated by `T.addrs`. -/
instance U.fintype (t : T) : Fintype (U t) :=
  Fintype.subtype t.addrs.toFinset fun a => by simp [T.mem_addrs]

theorem card_U (t : T) : Fintype.card (U t) = t.count := by
  have h := @Fintype.card_of_subtype (List ℕ) (fun a => (t.getR a).isSome)
    t.addrs.toFinset (fun a => by simp [T.mem_addrs]) (U.fintype t)
  exact h.trans (List.toFinset_card_of_nodup (T.nodup_addrs t))

/-- The subtree at a node. -/
def U.label {t : T} (u : U t) : T := (t.getR u.1).get u.2

theorem U.getR_eq {t : T} (u : U t) : t.getR u.1 = some u.label := by
  simp [U.label]

/-- The relations of the structure of a tree, as computations. -/
def treeRel (t : T) : ∀ {n}, Rel n → (Fin n → U t) → Bool
  | _, .kind k, x => (x 0).label.kind == k
  | _, .one, x => (x 0).label.val
  | _, .child, x =>
    match (x 0).1 with
    | _ :: p => p == (x 1).1
    | [] => false
  | _, .lt, x =>
    match (x 0).1, (x 1).1 with
    | i :: p, j :: p' => p == p' && decide (i < j)
    | _, _ => false

/-- The structure of a tree: its nodes, with `kind`, `one`, `child` and `lt`. -/
instance treeStr (t : T) : Lang.Structure (U t) where
  funMap f := isEmptyElim f
  RelMap R x := treeRel t R x = true

section TreeStr

variable {t : T}

theorem kindR_U (k : Kind) (u : U t) : KindR k u ↔ u.label.kind = k := by
  change treeRel t (Rel.kind k) ![u] = true ↔ _
  simp [treeRel]

theorem oneR_U (u : U t) : OneR u ↔ u.label.val = true := by
  change treeRel t Rel.one ![u] = true ↔ _
  simp [treeRel]

theorem childR_U (c u : U t) : ChildR c u ↔ ∃ i, c.1 = i :: u.1 := by
  change treeRel t Rel.child ![c, u] = true ↔ _
  simp only [treeRel, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases c with ⟨_ | ⟨i, p⟩, hc⟩
  · simp
  · simp

theorem ltR_U (c d : U t) :
    LtR c d ↔ ∃ p i j, c.1 = i :: p ∧ d.1 = j :: p ∧ i < j := by
  change treeRel t Rel.lt ![c, d] = true ↔ _
  simp only [treeRel, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases c with ⟨_ | ⟨i, p⟩, hc⟩ <;> rcases d with ⟨_ | ⟨j, p'⟩, hd⟩
  · simp
  · simp
  · simp
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.cons.injEq]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨p, i, j, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨q, i', j', ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, h⟩
      exact ⟨rfl, h⟩

/-- The child `i :: u` of a node `u`. -/
def U.child (u : U t) (i : Fin u.label.children.length) : U t :=
  ⟨i.1 :: u.1, by simp [T.getR, u.getR_eq]⟩

theorem U.label_child (u : U t) (i : Fin u.label.children.length) :
    (u.child i).label = u.label.children[i] := by
  have h : t.getR (i.1 :: u.1) = some u.label.children[i] := by
    simp [T.getR, u.getR_eq]
  have := (u.child i).getR_eq
  change t.getR (i.1 :: u.1) = _ at this
  rw [h] at this
  exact (Option.some.inj this).symm

theorem U.lt_length_of_cons (u c : U t) {i : ℕ} (h : c.1 = i :: u.1) :
    i < u.label.children.length := by
  have hc := c.2
  rw [h] at hc
  simp only [T.getR, u.getR_eq, Option.bind_some] at hc
  by_contra hi
  rw [List.getElem?_eq_none (by omega)] at hc
  simp at hc

/-- Every node of the structure of a tree carries its subtree. -/
theorem readTree_U : ∀ (s : T) (u : U t), u.label = s → ReadTree u s
  | .node k b cs, u, hu => by
    have hlen : u.label.children.length = cs.length := by rw [hu]; rfl
    let g : Fin cs.length → U t := fun i => u.child (Fin.cast hlen.symm i)
    have hg : ∀ i, (g i).label = cs[i] := by
      intro i
      simp only [g, U.label_child]
      simp [hu]
    refine ReadTree.mk g ⟨fun k' => ?_, ?_⟩ (fun c => ?_) (fun i j => ?_) (fun i => ?_)
    · rw [kindR_U, hu]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    · rw [oneR_U, hu]; rfl
    · rw [childR_U]
      constructor
      · rintro ⟨i, hi⟩
        have hi' := hlen ▸ U.lt_length_of_cons u c hi
        exact ⟨⟨i, hi'⟩, Subtype.ext hi.symm⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i, rfl⟩
    · rw [ltR_U]
      constructor
      · intro h
        exact ⟨u.1, i, j, rfl, rfl, h⟩
      · rintro ⟨p, i', j', h1, h2, h⟩
        simp only [g, U.child, List.cons.injEq, Fin.val_cast] at h1 h2
        rw [Fin.lt_def, h1.1, h2.1]
        exact h
    · exact readTree_U cs[i] (g i) (hg i)
termination_by s => s
decreasing_by apply T.sizeOf_lt; simp

/-- The root of the structure of a tree. -/
def U.root (t : T) : U t := ⟨[], rfl⟩

theorem U.label_root (t : T) : (U.root t).label = t := by
  have := (U.root t).getR_eq
  change some t = _ at this
  exact (Option.some.inj this).symm

end TreeStr

/-! ## Well-formedness -/

/-- The kinds a child of a node of kind `k` may have: the children of the root are the
query, the candidate and the examples; those of a CQ or an example are numbers and
atoms; those of an atom are numbers; those of a number are digits. -/
def Allowed : Kind → Kind → Bool
  | .root, .qry | .root, .cand | .root, .pos | .root, .neg => true
  | .qry, .num | .qry, .atom | .cand, .num | .cand, .atom => true
  | .pos, .num | .pos, .atom | .neg, .num | .neg, .atom => true
  | .atom, .num | .num, .bit => true
  | _, _ => false

/-- The order of kinds among siblings: the query, then the positive examples, the
negative examples, and the candidate; numbers before atoms. -/
def rank : Kind → ℕ
  | .pos => 1
  | .neg => 2
  | .cand => 3
  | .atom => 1
  | _ => 0

/-- The well-formedness condition, as a property of structures (the sentence
`wfSentence` expresses it): the structure is the tree of an instance. -/
structure WF (A : Type) [Lang.Structure A] : Prop where
  /-- Every element has a kind. -/
  kind_ex : ∀ a : A, ∃ k, KindR k a
  /-- Every element has at most one kind. -/
  kind_uniq : ∀ (a : A) k k', KindR k a → KindR k' a → k = k'
  /-- Only digits are marked `one`. -/
  one_bit : ∀ a : A, OneR a → KindR .bit a
  /-- The kind of a child is allowed by the kind of its parent (`Allowed`). -/
  child_ok : ∀ (a p : A) k k', ChildR a p → KindR k p → KindR k' a → Allowed k k' = true
  /-- Every element but the root has a parent. -/
  has_parent : ∀ a : A, ¬ KindR .root a → ∃ p, ChildR a p
  /-- Every element has at most one parent. -/
  parent_uniq : ∀ a p p' : A, ChildR a p → ChildR a p' → p = p'
  /-- There is exactly one root, one query node and one candidate node. -/
  unique : ∀ k ∈ [Kind.root, .qry, .cand], ∃ a : A, KindR k a ∧ ∀ b, KindR k b → b = a
  /-- `lt` only relates siblings. -/
  lt_sib : ∀ a b : A, LtR a b → ∃ p, ChildR a p ∧ ChildR b p
  /-- `lt` is irreflexive. -/
  lt_irrefl : ∀ a : A, ¬ LtR a a
  /-- `lt` is transitive. -/
  lt_trans : ∀ a b c : A, LtR a b → LtR b c → LtR a c
  /-- `lt` is total on the children of each node. -/
  lt_total : ∀ a b p : A, ChildR a p → ChildR b p → a = b ∨ LtR a b ∨ LtR b a
  /-- Siblings come in the order of the ranks of their kinds (`rank`). -/
  prec : ∀ (a b p : A) k k', ChildR a p → ChildR b p → KindR k a → KindR k' b →
    rank k < rank k' → LtR a b
  /-- Atoms (relation name) and numbers (digits) have at least one child. -/
  has_child : ∀ k ∈ [Kind.atom, .num], ∀ a : A, KindR k a → ∃ c, ChildR c a
  /-- No leading zero: the last digit of a number with at least two digits is `1`. -/
  msb : ∀ n b b' : A, KindR .num n → ChildR b n → ChildR b' n → b ≠ b' →
    (∀ c, ChildR c n → ¬ LtR b c) → OneR b

/-- The local conditions at a node of the tree of an instance. -/
def LocalOK (k : Kind) (b : Bool) (cs : List T) : Prop :=
  (b = true → k = .bit) ∧ (∀ c ∈ cs, Allowed k c.kind = true) ∧
  cs.Pairwise (fun c d => rank c.kind ≤ rank d.kind) ∧
  ((k = .atom ∨ k = .num) → cs ≠ []) ∧
  (k = .num → 2 ≤ cs.length → cs.getLast?.map T.val = some true) ∧
  (k = .root → cs.countP (fun c => c.kind == .qry) = 1 ∧ cs.countP (fun c => c.kind == .cand) = 1)

/-- Every node satisfies the local conditions. -/
inductive Good : T → Prop
  | mk {k : Kind} {b : Bool} {cs : List T} : LocalOK k b cs → (∀ c ∈ cs, Good c) →
      Good (.node k b cs)

theorem Good.local {k : Kind} {b : Bool} {cs : List T} (h : Good (.node k b cs)) :
    LocalOK k b cs := by
  cases h with | mk h _ => exact h

theorem Good.child {k : Kind} {b : Bool} {cs : List T} (h : Good (.node k b cs)) :
    ∀ c ∈ cs, Good c := by
  cases h with | mk _ h => exact h

theorem Good.loc {s : T} (h : Good s) : LocalOK s.kind s.val s.children := by
  cases h with | mk h _ => exact h

theorem Good.getR {t : T} (h : Good t) : ∀ (a : List ℕ) (s : T), t.getR a = some s → Good s
  | [], s, hs => by
    simp only [T.getR, Option.some.injEq] at hs
    exact hs ▸ h
  | i :: p, s, hs => by
    simp only [T.getR] at hs
    obtain ⟨s', h1, h2⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨k, b, cs⟩ := s'
    have := Good.getR h p _ h1
    exact this.child s (List.mem_of_getElem? h2)

theorem idx_unique {α : Type*} (p : α → Bool) :
    ∀ (l : List α), l.countP p ≤ 1 → ∀ i j (hi : i < l.length) (hj : j < l.length),
      p l[i] = true → p l[j] = true → i = j
  | [], _, i, _, hi, _, _, _ => by simp at hi
  | a :: l, h, i, j, hi, hj, pi, pj => by
    rw [List.countP_cons] at h
    rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at pi pj
      have : 0 < l.countP p := List.countP_pos_iff.mpr ⟨_, List.getElem_mem _, pj⟩
      rw [ite_eq_left_iff.mpr (fun h' => absurd pi h')] at h; omega
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at pi pj
      have : 0 < l.countP p := List.countP_pos_iff.mpr ⟨_, List.getElem_mem _, pi⟩
      rw [ite_eq_left_iff.mpr (fun h' => absurd pj h')] at h; omega
    · simp only [List.getElem_cons_succ] at pi pj
      have := idx_unique p l (by split_ifs at h <;> omega) i j (by simpa using hi)
        (by simpa using hj) pi pj
      rw [this]

section TreeWF

variable {t : T}

theorem U.good (hg : Good t) (u : U t) : Good u.label := hg.getR u.1 _ u.getR_eq

/-- The parent of a non-root node. -/
def U.parent (u : U t) (p : List ℕ) (i : ℕ) (h : u.1 = i :: p) : U t :=
  ⟨p, by
    have := u.2
    rw [h] at this
    simp only [T.getR] at this
    cases hp : t.getR p with
    | none => rw [hp] at this; simp at this
    | some _ => rfl⟩

theorem U.eq_child (u c : U t) {i : ℕ} (h : c.1 = i :: u.1) :
    ∃ hi : i < u.label.children.length, c = u.child ⟨i, hi⟩ :=
  ⟨U.lt_length_of_cons u c h, Subtype.ext h⟩

theorem U.label_of_cons (u c : U t) {i : ℕ} (h : c.1 = i :: u.1) :
    ∃ hi : i < u.label.children.length, c.label = u.label.children[i] := by
  obtain ⟨hi, rfl⟩ := U.eq_child u c h
  exact ⟨hi, U.label_child u _⟩

theorem U.allowed (hg : Good t) (u c : U t) {i : ℕ} (h : c.1 = i :: u.1) :
    Allowed u.label.kind c.label.kind = true := by
  obtain ⟨hi, hc⟩ := U.label_of_cons u c h
  rw [hc]
  exact (U.good hg u).loc.2.1 _ (List.getElem_mem _)

theorem U.eq_root (hg : Good t) (u : U t) (hu : u.label.kind = .root) : u = U.root t := by
  rcases hu1 : u.1 with _ | ⟨i, p⟩
  · exact Subtype.ext hu1
  · have := U.allowed hg (u.parent p i hu1) u hu1
    rw [hu] at this
    cases h : (u.parent p i hu1).label.kind <;> simp_all [Allowed]

theorem U.parent_root (hg : Good t) (ht : t.kind = .root) (u : U t) {k : Kind}
    (hk : u.label.kind = k) (hkr : k ≠ .root)
    (hroot : ∀ k', Allowed k' k = true → k' = .root) :
    ∃ i, u.1 = [i] := by
  rcases hu1 : u.1 with _ | ⟨i, p⟩
  · exfalso
    have : u = U.root t := Subtype.ext hu1
    subst this
    rw [U.label_root] at hk
    exact hkr (hk ▸ ht)
  · have h1 := U.allowed hg (u.parent p i hu1) u hu1
    rw [hk] at h1
    have h2 := U.eq_root hg _ (hroot _ h1)
    have : p = [] := congrArg Subtype.val h2
    exact ⟨i, by rw [this]⟩

theorem U.childR_child (u : U t) (i : Fin u.label.children.length) : ChildR (u.child i) u :=
  (childR_U _ _).mpr ⟨i.1, rfl⟩

theorem U.exists_child_of_count (u : U t) (k : Kind)
    (h : u.label.children.countP (fun c => c.kind == k) = 1) :
    ∃ c : U t, ChildR c u ∧ c.label.kind = k := by
  obtain ⟨c, hc, hk⟩ := List.countP_pos_iff.mp (h ▸ Nat.one_pos)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  exact ⟨u.child ⟨i, hi⟩, U.childR_child u _, by rw [U.label_child]; simpa using hk⟩

/-- The structure of a good tree with a root of kind `root` is well-formed. -/
theorem wf_U (hg : Good t) (ht : t.kind = .root) : WF (U t) where
  kind_ex a := ⟨a.label.kind, (kindR_U _ _).mpr rfl⟩
  kind_uniq a k k' h h' := by
    rw [kindR_U] at h h'
    exact h.symm.trans h'
  one_bit a h := by
    rw [oneR_U] at h
    rw [kindR_U]
    exact (U.good hg a).loc.1 h
  child_ok a p k k' h hk hk' := by
    rw [kindR_U] at hk hk'
    obtain ⟨i, hi⟩ := (childR_U _ _).mp h
    rw [← hk, ← hk']
    exact U.allowed hg p a hi
  has_parent a h := by
    rcases ha : a.1 with _ | ⟨i, p⟩
    · exfalso
      have : a = U.root t := Subtype.ext ha
      subst this
      exact h ((kindR_U _ _).mpr (by rw [U.label_root, ht]))
    · exact ⟨a.parent p i ha, (childR_U _ _).mpr ⟨i, ha⟩⟩
  parent_uniq a p p' h h' := by
    obtain ⟨i, hi⟩ := (childR_U _ _).mp h
    obtain ⟨i', hi'⟩ := (childR_U _ _).mp h'
    rw [hi] at hi'
    exact Subtype.ext (List.cons.inj hi').2
  unique k hk := by
    have hroot := (U.good hg (U.root t)).loc.2.2.2.2.2
    rw [U.label_root, ht] at hroot
    obtain ⟨hq, hc⟩ := hroot rfl
    have key : ∀ k, k ≠ .root → (∀ k', Allowed k' k = true → k' = .root) →
        t.children.countP (fun c => c.kind == k) = 1 →
        ∃ a : U t, KindR k a ∧ ∀ b, KindR k b → b = a := by
      intro k hkr hal hcount
      have hcount' : (U.root t).label.children.countP (fun c => c.kind == k) = 1 := by
        rw [U.label_root]; exact hcount
      obtain ⟨c, _, hck⟩ := U.exists_child_of_count (U.root t) k hcount'
      refine ⟨c, (kindR_U _ _).mpr hck, fun b hb => ?_⟩
      rw [kindR_U] at hb
      obtain ⟨i, hi⟩ := U.parent_root hg ht b hb hkr hal
      obtain ⟨j, hj⟩ := U.parent_root hg ht c hck hkr hal
      obtain ⟨hi', hbl⟩ := U.label_of_cons (U.root t) b (i := i) hi
      obtain ⟨hj', hcl⟩ := U.label_of_cons (U.root t) c (i := j) hj
      simp only [U.label_root] at hbl hcl hi' hj'
      have := idx_unique (fun c => c.kind == k) t.children (by omega) i j hi' hj'
        (by simp [← hbl, hb]) (by simp [← hcl, hck])
      subst this
      exact Subtype.ext (hi.trans hj.symm)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · refine ⟨U.root t, (kindR_U _ _).mpr (by rw [U.label_root, ht]), fun b hb => ?_⟩
      exact U.eq_root hg b ((kindR_U _ _).mp hb)
    · exact key .qry (by decide) (fun k' h => by cases k' <;> simp_all [Allowed]) hq
    · exact key .cand (by decide) (fun k' h => by cases k' <;> simp_all [Allowed]) hc
  lt_sib a b h := by
    obtain ⟨p, i, j, hi, hj, _⟩ := (ltR_U _ _).mp h
    exact ⟨a.parent p i hi, (childR_U _ _).mpr ⟨i, hi⟩, (childR_U _ _).mpr ⟨j, hj⟩⟩
  lt_irrefl a h := by
    obtain ⟨p, i, j, hi, hj, hij⟩ := (ltR_U _ _).mp h
    rw [hi] at hj
    have := (List.cons.inj hj).1
    omega
  lt_trans a b c h h' := by
    obtain ⟨p, i, j, hi, hj, hij⟩ := (ltR_U _ _).mp h
    obtain ⟨p', j', k, hj', hk, hjk⟩ := (ltR_U _ _).mp h'
    rw [hj] at hj'
    obtain ⟨rfl, rfl⟩ := List.cons.inj hj'
    exact (ltR_U _ _).mpr ⟨p, i, k, hi, hk, by omega⟩
  lt_total a b p h h' := by
    obtain ⟨i, hi⟩ := (childR_U _ _).mp h
    obtain ⟨j, hj⟩ := (childR_U _ _).mp h'
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact Or.inr (Or.inl ((ltR_U _ _).mpr ⟨p.1, i, j, hi, hj, hij⟩))
    · exact Or.inl (Subtype.ext (hi.trans hj.symm))
    · exact Or.inr (Or.inr ((ltR_U _ _).mpr ⟨p.1, j, i, hj, hi, hij⟩))
  prec a b p k k' h h' hk hk' hr := by
    obtain ⟨i, hi⟩ := (childR_U _ _).mp h
    obtain ⟨j, hj⟩ := (childR_U _ _).mp h'
    rw [kindR_U] at hk hk'
    obtain ⟨hi', hal⟩ := U.label_of_cons p a hi
    obtain ⟨hj', hbl⟩ := U.label_of_cons p b hj
    have hpw := List.pairwise_iff_getElem.mp (U.good hg p).loc.2.2.1
    refine (ltR_U _ _).mpr ⟨p.1, i, j, hi, hj, ?_⟩
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hij
    · rw [hal] at hk; rw [hbl] at hk'
      rw [hk] at hk'; subst hk'; omega
    · have := hpw j i hj' hi' hij
      rw [← hal, ← hbl, hk, hk'] at this
      omega
  has_child k hk a ha := by
    rw [kindR_U] at ha
    have hne := (U.good hg a).loc.2.2.2.1 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> simp [ha])
    have h0 : 0 < a.label.children.length := List.length_pos_iff.mpr hne
    exact ⟨a.child ⟨0, h0⟩, U.childR_child a _⟩
  msb n b b' hn h h' hne hmax := by
    rw [kindR_U] at hn
    obtain ⟨i, hi⟩ := (childR_U _ _).mp h
    obtain ⟨i', hi'⟩ := (childR_U _ _).mp h'
    obtain ⟨hil, hbl⟩ := U.label_of_cons n b hi
    have hil' := U.lt_length_of_cons n b' hi'
    have hii' : i ≠ i' := fun e => hne (Subtype.ext (by rw [hi, hi', e]))
    set m := n.label.children.length with hm
    have hlast : i = m - 1 := by
      by_contra hne'
      have hlt : m - 1 < m := by omega
      exact hmax (n.child ⟨m - 1, hlt⟩) (U.childR_child n _)
        ((ltR_U _ _).mpr ⟨n.1, i, m - 1, hi, rfl, by omega⟩)
    have h2 : 2 ≤ m := by omega
    have := (U.good hg n).loc.2.2.2.2.1 hn h2
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [oneR_U, hbl]
    subst hlast
    exact this

end TreeWF

/-! ## The trees of instances are good -/

theorem bits_getLast (n : ℕ) (hn : n ≠ 0) : n.bits.getLast? = some true := by
  induction n using Nat.binaryRec with
  | zero => exact absurd rfl hn
  | bit b n ih =>
    have hb : n = 0 → b = true := fun h => by
      subst h; cases b
      · exact absurd rfl hn
      · rfl
    rw [Nat.bits_append_bit _ _ hb]
    by_cases h0 : n = 0
    · subst h0; simp [hb rfl]
    · rw [List.getLast?_cons, ih h0]
      rfl

theorem bitsOf_ne_nil (n : ℕ) : bitsOf n ≠ [] := by
  unfold bitsOf
  split_ifs with h
  · simp
  · intro he
    have := Nat.size_eq_bits_len n
    rw [he] at this
    have := Nat.size_pos.mpr (Nat.pos_of_ne_zero h)
    simp_all

theorem length_bitsOf (n : ℕ) : (bitsOf n).length = Problem.numSize n := by
  unfold bitsOf Problem.numSize
  split_ifs with h
  · subst h; simp
  · rw [Nat.size_eq_bits_len]
    have := Nat.size_pos.mpr (Nat.pos_of_ne_zero h)
    omega

theorem good_numT (n : ℕ) : Good (numT n) := by
  refine Good.mk ⟨by simp, ?_, ?_, fun _ => by simpa using bitsOf_ne_nil n, fun _ h2 => ?_,
    by simp⟩ ?_
  · intro c hc
    simp only [List.mem_map] at hc
    obtain ⟨b, _, rfl⟩ := hc
    rfl
  · rw [List.pairwise_map]
    exact List.Pairwise.imp (fun _ => le_refl 0) (List.pairwise_of_forall fun _ _ => trivial)
  · simp only [List.length_map] at h2
    unfold bitsOf at h2 ⊢
    split_ifs with h
    · simp [h] at h2
    · rw [List.getLast?_map, bits_getLast n h]
      rfl
  · simp only [List.mem_map]
    rintro _ ⟨b, _, rfl⟩
    exact Good.mk ⟨fun _ => rfl, by simp, by simp, by simp, by simp, by simp⟩ (by simp)

theorem good_atomT (a : Problem.Atom) : Good (atomT a) := by
  refine Good.mk ⟨by simp, ?_, ?_, fun _ => by simp, by simp, by simp⟩ ?_
  · simp [Allowed]
  · rw [List.pairwise_map]
    exact List.Pairwise.imp (fun _ => le_refl 0) (List.pairwise_of_forall fun _ _ => trivial)
  · simp only [List.mem_map]
    rintro _ ⟨n, _, rfl⟩
    exact good_numT n

theorem good_block (k : Kind) (hk : k = .qry ∨ k = .cand ∨ k = .pos ∨ k = .neg)
    (l : List ℕ) (l' : List Problem.Atom) :
    Good (.node k false (l.map numT ++ l'.map atomT)) := by
  refine Good.mk ⟨by simp, ?_, ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ ?_
  · intro c hc
    simp only [List.mem_append, List.mem_map] at hc
    rcases hc with ⟨n, _, rfl⟩ | ⟨a, _, rfl⟩ <;> rcases hk with rfl | rfl | rfl | rfl <;> rfl
  · rw [List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨List.pairwise_of_forall fun _ _ => le_refl _,
      List.pairwise_of_forall fun _ _ => le_refl _, ?_⟩
    simp [rank]
  · rcases hk with rfl | rfl | rfl | rfl <;> simp at h
  · rcases hk with rfl | rfl | rfl | rfl <;> simp at h
  · rcases hk with rfl | rfl | rfl | rfl <;> simp at h
  · intro c hc
    simp only [List.mem_append, List.mem_map] at hc
    rcases hc with ⟨n, _, rfl⟩ | ⟨a, _, rfl⟩
    · exact good_numT n
    · exact good_atomT a

theorem good_toTree (x : Problem.Instance) : Good (toTree x) := by
  refine Good.mk ⟨by simp, ?_, ?_, fun h => by simp at h, fun h => by simp at h, fun _ => ?_⟩ ?_
  · intro c hc
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hc
    rcases hc with ((rfl | ⟨e, _, rfl⟩) | ⟨e, _, rfl⟩) | rfl <;> rfl
  · simp only [List.pairwise_append, List.pairwise_map, List.mem_append, List.mem_map,
      List.mem_singleton]
    refine ⟨⟨⟨by simp, List.pairwise_of_forall fun _ _ => le_refl _, ?_⟩,
      List.pairwise_of_forall fun _ _ => le_refl _, ?_⟩, by simp, ?_⟩
    · rintro _ rfl _ ⟨e, _, rfl⟩; simp [rank]
    · rintro _ (rfl | ⟨e, _, rfl⟩) _ ⟨e', _, rfl⟩ <;> simp [rank]
    · rintro _ ((rfl | ⟨e, _, rfl⟩) | ⟨e, _, rfl⟩) _ rfl <;> simp [rank]
  · have h1 : (Kind.pos == Kind.qry) = false := rfl
    have h2 : (Kind.neg == Kind.qry) = false := rfl
    have h3 : (Kind.pos == Kind.cand) = false := rfl
    have h4 : (Kind.neg == Kind.cand) = false := rfl
    simp [List.countP_append, List.countP_map, Function.comp_def, h1, h2, h3, h4]
  · intro c hc
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hc
    rcases hc with ((rfl | ⟨e, _, rfl⟩) | ⟨e, _, rfl⟩) | rfl
    · exact good_block .qry (by simp) _ _
    · exact good_block .pos (by simp) _ _
    · exact good_block .neg (by simp) _ _
    · exact good_block .cand (by simp) _ _

/-! ## The well-formedness sentence -/

section Sentence

/-- The conjunct of `wfSentence` for `WF.kind_ex`. -/
noncomputable def wfKindEx : Lang.Sentence := fo% ∀ x, ⋁ k : Kind, (kindSym k)(x)

/-- The conjunct of `wfSentence` for `WF.kind_uniq`. -/
noncomputable def wfKindUniq : Lang.Sentence :=
  fo% ∀ x, ⋀ kk : {kk : Kind × Kind // kk.1 ≠ kk.2},
    ¬ ((kindSym kk.1.1)(x) ∧ (kindSym kk.1.2)(x))

/-- The conjunct of `wfSentence` for `WF.one_bit`. -/
noncomputable def wfOneBit : Lang.Sentence := fo% ∀ x, oneSym(x) → (kindSym .bit)(x)

/-- The conjunct of `wfSentence` for `WF.child_ok`. -/
noncomputable def wfChildOk : Lang.Sentence :=
  fo% ∀ x p, ⋀ kk : {kk : Kind × Kind // Allowed kk.1 kk.2 = false},
    ¬ (childSym(x, p) ∧ (kindSym kk.1.1)(p) ∧ (kindSym kk.1.2)(x))

/-- The conjunct of `wfSentence` for `WF.has_parent`. -/
noncomputable def wfHasParent : Lang.Sentence :=
  fo% ∀ x, ¬ (kindSym .root)(x) → ∃ p, childSym(x, p)

/-- The conjunct of `wfSentence` for `WF.parent_uniq`. -/
noncomputable def wfParentUniq : Lang.Sentence :=
  fo% ∀ x p p', childSym(x, p) ∧ childSym(x, p') → p ≐ p'

/-- The conjunct of `wfSentence` for `WF.unique`. -/
noncomputable def wfUnique : Lang.Sentence :=
  fo% ⋀ k : {k : Kind // k ∈ [Kind.root, .qry, .cand]},
    ∃ x, (kindSym k.1)(x) ∧ ∀ y, (kindSym k.1)(y) → y ≐ x

/-- The conjunct of `wfSentence` for `WF.lt_sib`. -/
noncomputable def wfLtSib : Lang.Sentence :=
  fo% ∀ x y, ltSym(x, y) → ∃ p, childSym(x, p) ∧ childSym(y, p)

/-- The conjunct of `wfSentence` for `WF.lt_irrefl`. -/
noncomputable def wfLtIrrefl : Lang.Sentence := fo% ∀ x, ¬ ltSym(x, x)

/-- The conjunct of `wfSentence` for `WF.lt_trans`. -/
noncomputable def wfLtTrans : Lang.Sentence :=
  fo% ∀ x y z, ltSym(x, y) ∧ ltSym(y, z) → ltSym(x, z)

/-- The conjunct of `wfSentence` for `WF.lt_total`. -/
noncomputable def wfLtTotal : Lang.Sentence :=
  fo% ∀ x y p, childSym(x, p) ∧ childSym(y, p) → x ≐ y ∨ ltSym(x, y) ∨ ltSym(y, x)

/-- The conjunct of `wfSentence` for `WF.prec`. -/
noncomputable def wfPrec : Lang.Sentence :=
  fo% ∀ x y p, ⋀ kk : {kk : Kind × Kind // rank kk.1 < rank kk.2},
    childSym(x, p) ∧ childSym(y, p) ∧ (kindSym kk.1.1)(x) ∧ (kindSym kk.1.2)(y) → ltSym(x, y)

/-- The conjunct of `wfSentence` for `WF.has_child`. -/
noncomputable def wfHasChild : Lang.Sentence :=
  fo% ⋀ k : {k : Kind // k ∈ [Kind.atom, .num]}, ∀ x, (kindSym k.1)(x) → ∃ c, childSym(c, x)

/-- The conjunct of `wfSentence` for `WF.msb`. -/
noncomputable def wfMsb : Lang.Sentence :=
  fo% ∀ n b b', (kindSym .num)(n) ∧ childSym(b, n) ∧ childSym(b', n) ∧ ¬ b ≐ b' ∧
    (∀ c, childSym(c, n) → ¬ ltSym(b, c)) → oneSym(b)

/-- The well-formedness sentence: the conjunction of the clauses above. -/
noncomputable def wfSentence' : Lang.Sentence :=
  wfKindEx ⊓ wfKindUniq ⊓ wfOneBit ⊓ wfChildOk ⊓ wfHasParent ⊓ wfParentUniq ⊓ wfUnique ⊓
    wfLtSib ⊓ wfLtIrrefl ⊓ wfLtTrans ⊓ wfLtTotal ⊓ wfPrec ⊓ wfHasChild ⊓ wfMsb

theorem cons_two {α : Type*} {n : ℕ} (a b c : α) (f : Fin n → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c f)) : Fin (n + 3) → α) 2 = c := rfl

variable {A : Type} [Lang.Structure A]

theorem realize_wfSentence' : A ⊨ wfSentence' ↔ WF A := by
  simp only [wfSentence', wfKindEx, wfKindUniq, wfOneBit, wfChildOk, wfHasParent, wfParentUniq,
    wfUnique, wfLtSib, wfLtIrrefl, wfLtTrans, wfLtTotal, wfPrec, wfHasChild, wfMsb,
    Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_sup, Formula.realize_iInf, Formula.realize_iSup,
    Formula.realize_not, Formula.realize_rel₂, Formula.realize_rel₁, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, cons_two,
    and_imp, Subtype.forall, Prod.forall]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩
    exact
      { kind_ex := h1
        kind_uniq := fun a k k' hk hk' => by
          by_contra hne
          exact h2 a k k' hne ⟨hk, hk'⟩
        one_bit := h3
        child_ok := fun a p k k' hc hk hk' => by
          by_contra hne
          exact h4 a p k k' (by simpa using hne) ⟨hc, hk, hk'⟩
        has_parent := h5
        parent_uniq := h6
        unique := h7
        lt_sib := h8
        lt_irrefl := h9
        lt_trans := h10
        lt_total := h11
        prec := fun a b p k k' hc hc' hk hk' hr => h12 a b p k k' hr hc hc' hk hk'
        has_child := h13
        msb := h14 }
  · intro w
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w.kind_ex, fun a k k' hne h => hne (w.kind_uniq a k k' h.1 h.2)⟩,
      w.one_bit⟩, fun a p k k' hal h => ?_⟩, w.has_parent⟩, w.parent_uniq⟩, w.unique⟩,
      w.lt_sib⟩, w.lt_irrefl⟩, w.lt_trans⟩, w.lt_total⟩,
      fun a b p k k' hr hc hc' hk hk' => w.prec a b p k k' hc hc' hk hk' hr⟩, w.has_child⟩,
      w.msb⟩
    have := w.child_ok a p k k' h.1 h.2.1 h.2.2
    rw [hal] at this
    exact absurd this (by simp)

end Sentence

/-! ## Deciding well-formedness on presented structures -/

/-- `WF`, as a conjunction. -/
abbrev WFConj (A : Type) [Lang.Structure A] : Prop :=
  (∀ a : A, ∃ k, KindR k a) ∧
  (∀ (a : A) k k', KindR k a → KindR k' a → k = k') ∧
  (∀ a : A, OneR a → KindR .bit a) ∧
  (∀ (a p : A) k k', ChildR a p → KindR k p → KindR k' a → Allowed k k' = true) ∧
  (∀ a : A, ¬ KindR .root a → ∃ p, ChildR a p) ∧
  (∀ a p p' : A, ChildR a p → ChildR a p' → p = p') ∧
  (∀ k ∈ [Kind.root, .qry, .cand], ∃ a : A, KindR k a ∧ ∀ b, KindR k b → b = a) ∧
  (∀ a b : A, LtR a b → ∃ p, ChildR a p ∧ ChildR b p) ∧
  (∀ a : A, ¬ LtR a a) ∧
  (∀ a b c : A, LtR a b → LtR b c → LtR a c) ∧
  (∀ a b p : A, ChildR a p → ChildR b p → a = b ∨ LtR a b ∨ LtR b a) ∧
  (∀ (a b p : A) k k', ChildR a p → ChildR b p → KindR k a → KindR k' b →
    rank k < rank k' → LtR a b) ∧
  (∀ k ∈ [Kind.atom, .num], ∀ a : A, KindR k a → ∃ c, ChildR c a) ∧
  (∀ n b b' : A, KindR .num n → ChildR b n → ChildR b' n → b ≠ b' →
    (∀ c, ChildR c n → ¬ LtR b c) → OneR b)

theorem wf_iff_conj (A : Type) [Lang.Structure A] : WF A ↔ WFConj A :=
  ⟨fun w => ⟨w.1, w.2, w.3, w.4, w.5, w.6, w.7, w.8, w.9, w.10, w.11, w.12, w.13, w.14⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩⟩

section Decoder

variable (S : FinPresentation Lang)

instance (k : Kind) (x : Fin S.card) : Decidable (KindR k x) :=
  inferInstanceAs (Decidable (S.relBool (kindSym k) ![x] = true))

instance (x : Fin S.card) : Decidable (OneR x) :=
  inferInstanceAs (Decidable (S.relBool oneSym ![x] = true))

instance (x y : Fin S.card) : Decidable (ChildR x y) :=
  inferInstanceAs (Decidable (S.relBool childSym ![x, y] = true))

instance (x y : Fin S.card) : Decidable (LtR x y) :=
  inferInstanceAs (Decidable (S.relBool ltSym ![x, y] = true))

set_option synthInstance.maxSize 2048 in
instance decWF : Decidable (WF (Fin S.card)) :=
  decidable_of_iff _ (wf_iff_conj (Fin S.card)).symm

/-- All kinds. -/
def allKinds : List Kind := [.root, .qry, .cand, .pos, .neg, .atom, .num, .bit]

/-- The kind of an element of a presented structure (its first kind). -/
def dKind (x : Fin S.card) : Kind :=
  (allKinds.find? fun k => S.relBool (kindSym k) ![x]).getD .root

/-- The bit of an element of a presented structure. -/
def dOne (x : Fin S.card) : Bool := S.relBool oneSym ![x]

/-- The number of children of `x` before `c`. -/
def dRank (x c : Fin S.card) : ℕ :=
  (Finset.univ.filter fun d => S.relBool childSym ![d, x] = true ∧
    S.relBool ltSym ![d, c] = true).card

/-- The children of `x`, in the order `lt`. -/
def dKids (x : Fin S.card) : List (Fin S.card) :=
  ((List.finRange S.card).filter fun c => S.relBool childSym ![c, x]).mergeSort
    fun c d => decide (dRank S x c ≤ dRank S x d)

/-- The tree read at `x`, down to depth `f`. The decoder uses its non-recursive unfolding
at depth 5, `dRead5`; this form is used in proofs only. -/
def dRead : ℕ → Fin S.card → T
  | 0, x => .node (dKind S x) (dOne S x) []
  | f + 1, x => .node (dKind S x) (dOne S x) ((dKids S x).map (dRead f))

/-- The tree read at `x`, down to depth `0`: the node alone. -/
def dRead0 (x : Fin S.card) : T := .node (dKind S x) (dOne S x) []

/-- The tree read at `x`, down to depth `1`. -/
def dRead1 (x : Fin S.card) : T := .node (dKind S x) (dOne S x) ((dKids S x).map (dRead0 S))

/-- The tree read at `x`, down to depth `2`. -/
def dRead2 (x : Fin S.card) : T := .node (dKind S x) (dOne S x) ((dKids S x).map (dRead1 S))

/-- The tree read at `x`, down to depth `3`. -/
def dRead3 (x : Fin S.card) : T := .node (dKind S x) (dOne S x) ((dKids S x).map (dRead2 S))

/-- The tree read at `x`, down to depth `4`. -/
def dRead4 (x : Fin S.card) : T := .node (dKind S x) (dOne S x) ((dKids S x).map (dRead3 S))

/-- The tree read at `x`, down to depth `5`. -/
def dRead5 (x : Fin S.card) : T := .node (dKind S x) (dOne S x) ((dKids S x).map (dRead4 S))

theorem dRead5_eq (x : Fin S.card) : dRead5 S x = dRead S 5 x := by
  have h0 : dRead0 S = dRead S 0 := funext fun _ => rfl
  have h1 : dRead1 S = dRead S 1 := funext fun _ => by simp only [dRead1, dRead, h0]
  have h2 : dRead2 S = dRead S 2 := funext fun _ => by simp only [dRead2, dRead, h1]
  have h3 : dRead3 S = dRead S 3 := funext fun _ => by simp only [dRead3, dRead, h2]
  have h4 : dRead4 S = dRead S 4 := funext fun _ => by simp only [dRead4, dRead, h3]
  simp only [dRead5, dRead, h4]

/-- The first element of kind `root`. -/
def dRoot : Option (Fin S.card) :=
  (List.finRange S.card).find? fun x => S.relBool (kindSym .root) ![x]

/-- The decoder: on a well-formed presented structure, the instance of the tree read at
its root, down to depth 5 (the height of the tree of an instance); `none` otherwise. -/
def decode : Option Problem.Instance :=
  if WF (Fin S.card) then (dRoot S).map fun r => ofTree (dRead5 S r) else none

/-- The height of the nodes of each kind. -/
def lev : Kind → ℕ
  | .root => 4
  | .qry | .cand | .pos | .neg => 3
  | .atom => 2
  | .num => 1
  | .bit => 0

theorem lev_lt {k k' : Kind} (h : Allowed k k' = true) : lev k' < lev k := by
  cases k <;> cases k' <;> simp_all [Allowed, lev]

variable {S}

theorem dKind_spec (w : WF (Fin S.card)) (x : Fin S.card) :
    HasLabel x (dKind S x) (dOne S x) := by
  refine ⟨fun k' => ?_, Iff.rfl⟩
  obtain ⟨k, hk⟩ := w.kind_ex x
  have hsome : (allKinds.find? fun k => S.relBool (kindSym k) ![x]).isSome := by
    rw [List.find?_isSome]
    exact ⟨k, by cases k <;> simp [allKinds], hk⟩
  obtain ⟨k₀, hk₀⟩ := Option.isSome_iff_exists.mp hsome
  have h₀ : KindR k₀ x := by
    have := List.find?_some hk₀
    exact this
  have hd : dKind S x = k₀ := by simp [dKind, hk₀]
  rw [hd]
  exact ⟨fun h => w.kind_uniq x _ _ h h₀, fun h => h ▸ h₀⟩

theorem mem_dKids (x c : Fin S.card) : c ∈ dKids S x ↔ ChildR c x := by
  simp only [dKids, List.mem_mergeSort, List.mem_filter, List.mem_finRange, true_and]
  rfl

theorem dRank_lt (w : WF (Fin S.card)) {x c d : Fin S.card} (hc : ChildR c x)
    (h : LtR c d) : dRank S x c < dRank S x d := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨c, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hc, h⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      exact fun _ h' => w.lt_irrefl c h'
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨he.1, w.lt_trans e c d he.2 h⟩

theorem dKids_order (w : WF (Fin S.card)) (x : Fin S.card) (i j : Fin (dKids S x).length) :
    i < j ↔ LtR (dKids S x)[i] (dKids S x)[j] := by
  have hnd : (dKids S x).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr ((List.nodup_finRange _).filter _)
  have hsort := List.pairwise_iff_getElem.mp (List.pairwise_mergeSort
    (le := fun c d => decide (dRank S x c ≤ dRank S x d))
    (fun a b c h h' => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    ((List.finRange S.card).filter fun c => S.relBool childSym ![c, x]))
  have hch : ∀ k : Fin (dKids S x).length, ChildR (dKids S x)[k] x :=
    fun k => (mem_dKids x _).mp (List.getElem_mem _)
  have fwd : ∀ i j : Fin (dKids S x).length, i < j → LtR (dKids S x)[i] (dKids S x)[j] := by
    intro i j hij
    have hne : (dKids S x)[i] ≠ (dKids S x)[j] := fun he =>
      absurd (Fin.ext ((hnd.getElem_inj_iff).mp he)) (ne_of_lt hij)
    rcases w.lt_total _ _ x (hch i) (hch j) with he | h | h
    · exact absurd he hne
    · exact h
    · have h1 := dRank_lt w (hch j) h
      have h2 := hsort i j i.2 j.2 hij
      simp only [decide_eq_true_eq] at h2
      change dRank S x (dKids S x)[i] ≤ dRank S x (dKids S x)[j] at h2
      omega
  refine ⟨fwd i j, fun h => ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact hij
  · exact absurd h (w.lt_irrefl _)
  · exact absurd (w.lt_trans _ _ _ h (fwd j i hij)) (w.lt_irrefl _)

theorem dRead_spec (w : WF (Fin S.card)) :
    ∀ (f : ℕ) (x : Fin S.card), lev (dKind S x) < f → ReadTree x (dRead S f x)
  | 0, x, h => absurd h (Nat.not_lt_zero _)
  | f + 1, x, h => by
    simp only [dRead]
    have hlen : ((dKids S x).map (dRead S f)).length = (dKids S x).length := by simp
    refine ReadTree.mk (fun i => (dKids S x)[Fin.cast hlen i]) (dKind_spec w x)
      (fun c => ?_) (fun i j => ?_) (fun i => ?_)
    · rw [← mem_dKids, List.mem_iff_getElem]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨Fin.cast hlen.symm ⟨k, hk⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨_, _, rfl⟩
    · exact (Fin.cast_lt_cast hlen).symm.trans (dKids_order w x _ _)
    · have key : ∀ y ∈ dKids S x, ReadTree y (dRead S f y) := by
        intro y hy
        apply dRead_spec w f
        have := lev_lt (w.child_ok y x _ _ ((mem_dKids x y).mp hy)
          ((dKind_spec w x).1 _ |>.mpr rfl) ((dKind_spec w y).1 _ |>.mpr rfl))
        omega
      simp only [List.getElem_map, Fin.getElem_fin, Fin.val_cast]
      exact key _ (List.getElem_mem _)

end Decoder

theorem ReadTree.kindR {A : Type} [Lang.Structure A] {a : A} {t : T} (h : ReadTree a t) :
    KindR t.kind a := by
  cases h with
  | mk g hl _ _ _ => exact (hl.1 _).mpr rfl

/-! ## Sizes -/

theorem numSize_pos (n : ℕ) : 1 ≤ Problem.numSize n := le_max_left _ _

theorem count_numT (n : ℕ) : (numT n).count = 1 + Problem.numSize n := by
  have hb : ∀ b, (T.node .bit b []).count = 1 := fun b => by rw [T.count_node]; simp
  rw [numT, T.count_node, List.map_map]
  simp [Function.comp_def, hb, length_bitsOf]

theorem sum_bound {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x ∧ g x ≤ 2 * f x) :
    (l.map f).sum ≤ (l.map g).sum ∧ (l.map g).sum ≤ 2 * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun x hx => h x (by simp [hx])
    simp only [List.map_cons, List.sum_cons]
    omega

theorem bound_numT (n : ℕ) :
    Problem.numSize n ≤ (numT n).count ∧ (numT n).count ≤ 2 * Problem.numSize n := by
  have := numSize_pos n
  rw [count_numT]; omega

theorem bound_atomT (a : Problem.Atom) :
    Problem.atomSize a ≤ (atomT a).count ∧ (atomT a).count ≤ 2 * Problem.atomSize a := by
  have h1 := sum_bound a.args _ _ fun n _ => bound_numT n
  have h2 := bound_numT a.rel
  rw [atomT, T.count_node, List.map_map]
  simp only [List.map_cons, List.sum_cons, Function.comp_def, Problem.atomSize] at h1 h2 ⊢
  omega

theorem count_block (k : Kind) (l : List ℕ) (l' : List Problem.Atom) :
    (T.node k false (l.map numT ++ l'.map atomT)).count =
      1 + (l.map fun n => (numT n).count).sum + (l'.map fun a => (atomT a).count).sum := by
  rw [T.count_node, List.map_append, List.sum_append, List.map_map, List.map_map]
  simp only [Function.comp_def]
  omega

theorem bound_cqT (k : Kind) (q : Problem.CQ) :
    Problem.cqSize q ≤ (cqT k q).count ∧ (cqT k q).count ≤ 2 * Problem.cqSize q := by
  have h1 := sum_bound q.answer _ _ fun n _ => bound_numT n
  have h2 := sum_bound q.body _ _ fun a _ => bound_atomT a
  rw [cqT, count_block, Problem.cqSize]
  omega

theorem bound_exT (k : Kind) (e : Problem.DataExample) :
    Problem.exampleSize e ≤ (exT k e).count ∧ (exT k e).count ≤ 2 * Problem.exampleSize e := by
  have h1 := sum_bound e.tuple _ _ fun n _ => bound_numT n
  have h2 := sum_bound e.facts _ _ fun a _ => bound_atomT a
  rw [exT, count_block, Problem.exampleSize]
  omega

theorem bound_toTree (x : Problem.Instance) :
    Problem.size x ≤ (toTree x).count ∧ (toTree x).count ≤ 2 * Problem.size x + 1 := by
  have h1 := bound_cqT .qry x.query
  have h2 := sum_bound x.pos _ _ fun e _ => bound_exT .pos e
  have h3 := sum_bound x.neg _ _ fun e _ => bound_exT .neg e
  have h4 := bound_cqT .cand x.candidate
  rw [toTree, T.count_node]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.map_map, Function.comp_def, Problem.size] at h2 h3 ⊢
  omega

/-! ## The bundle -/

/-- The well-formedness sentence: the structure is the tree of an instance. -/
noncomputable def wfSentence (q : Problem.Param) : (L q).Sentence := wfSentence'

/-- The well-formed structures. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

/-- The relations of the encoding of an instance: those of the structure of its tree. -/
def encRel (x : Problem.Instance) {n : ℕ} (R : Lang.Relations n)
    (v : Fin n → U (toTree x)) : Bool :=
  treeRel (toTree x) R v

/-- The encoding of an instance: the structure of its tree, whose elements are the nodes. -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ := fun x => U (toTree x)
  deceq := fun _ => inferInstance
  fintype := fun x => U.fintype (toTree x)
  relBool := fun x {_} R v => encRel x R v
  card_le := Encoding.linear_bound (c := 2) fun x => by
    have := (bound_toTree x).2
    rw [Nat.card_eq_fintype_card, card_U]
    omega
  le_card := Encoding.linear_bound (c := 1) fun x => by
    have := (bound_toTree x).1
    rw [Nat.card_eq_fintype_card, card_U]
    omega

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

theorem holds_U (N : Problem.Param) (x : Problem.Instance) :
    Holds N (U (toTree x)) ↔ Problem.IsYes N x := by
  constructor
  · rintro ⟨a, t, h, hk, hy⟩
    have ht : t = a.label := (readTree_U _ a rfl).unique t h |>.symm
    subst ht
    have ha := U.eq_root (good_toTree x) a hk
    subst ha
    rwa [U.label_root, ofTree_toTree] at hy
  · intro hy
    exact ⟨U.root _, toTree x, readTree_U _ _ (U.label_root _), rfl,
      by rw [ofTree_toTree]; exact hy⟩

theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  intro x
  have hw : WF (U (toTree x)) := wf_U (good_toTree x) rfl
  exact ((holds_U q x).symm.trans ⟨fun h => ⟨realize_wfSentence'.mpr hw, h⟩, And.right⟩)

theorem lev_le (k : Kind) : lev k ≤ 4 := by cases k <;> simp [lev]

theorem decode_sound (q : Problem.Param) (S : FinPresentation (L q)) (i : Problem.Instance)
    (hi : i ∈ decode S) : Problem.IsYes q i ↔ problem q (Fin S.card) := by
  unfold decode at hi
  split at hi
  · next w =>
    obtain ⟨r, hr, rfl⟩ := Option.mem_map.mp hi
    rw [dRead5_eq]
    have hroot : KindR .root r := by
      have := List.find?_some hr
      exact this
    have hread := dRead_spec w 5 r (by have := lev_le (dKind S r); omega)
    change _ ↔ Holds q (Fin S.card)
    constructor
    · intro hy
      refine ⟨r, _, hread, ?_, hy⟩
      simp only [dRead, T.kind_node]
      exact ((dKind_spec w r).1 _).mp hroot |>.symm
    · rintro ⟨a, t, h, hk, hy⟩
      have ha : KindR .root a := hk ▸ h.kindR
      obtain ⟨r₀, _, hu⟩ := w.unique .root (by simp)
      have : a = r := (hu a ha).trans (hu r hroot).symm
      subst this
      rwa [hread.unique t h]
  · simp at hi

theorem decode_total (q : Problem.Param) (S : FinPresentation (L q)) (_ : 0 < S.card)
    (hW : wellFormed q (Fin S.card)) : (decode S).isSome := by
  have w : WF (Fin S.card) := realize_wfSentence'.mp hW
  unfold decode
  simp only [w, ↓reduceIte]
  obtain ⟨r, hr, _⟩ := w.unique .root (by simp)
  have : (dRoot S).isSome := by
    rw [dRoot, List.find?_isSome]
    exact ⟨r, List.mem_finRange r, hr⟩
  simpa using this

/-- The decoding of well-formed presented structures into instances. -/
def decoding (q : Problem.Param) :
    Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode
  sound := decode_sound q
  total := decode_total q

end Spec

/-- Corollary 4.15, item 2 (DP-hardness): for some bound on the number of input examples,
⪯^cod-specialization-verification is DP-hard on well-formed structures. -/
def MainStatement : Prop :=
  ∃ q, DescriptiveComplexity.DP.Hard (Spec.wellFormed q ⊓ Spec.problem q)
