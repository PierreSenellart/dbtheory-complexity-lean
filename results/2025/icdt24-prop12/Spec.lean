import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax
import Coding

/-!
# Testing tree pattern transformations with interval variables, on finite structures

The decision problem of `Problem.lean` (Proposition 12 of "Learning Tree Pattern
Transformations") as a problem on finite relational structures, with its encoding of
concrete instances, its well-formedness sentence and its decoding.

An instance (two patterns and two trees) is one structure. Its universe consists of the
nodes of the four trees, and of `m` *bit positions*, `m` being the largest binary length
of a label or variable name of the instance. The vocabulary is:

* `lt x y`: a strict linear order on the universe (the encoder lists the nodes of the
  body, of the head, of the source, of the target, each tree in preorder, then the
  bit positions in increasing order);
* `body x`, `head x`, `src x`, `tgt x`: `x` is a node of the body pattern, of the head
  pattern, of the source tree, of the target tree; `pos x`: `x` is a bit position;
* `sym x`, `nvar x`, `tvar x`, `ivar x`: the pattern node `x` carries a label of `Σ`, a
  node variable, a tree variable, an interval variable;
* `child x y`: `y` is a child of `x`; the children of a node are ordered by `lt`;
* `bit x p`: bit number `k` of the number carried by the node `x` (its label, or the
  name of its variable) is `1`, where `p` is the `k`-th bit position in the order
  `lt` (counting from `0`).

The well-formedness sentence `wfSentence` states that `lt` is a strict linear order,
that the sorts partition the universe, that the pattern nodes (and only them) carry
exactly one label kind, that child edges join nodes of the same tree with the parent
first in `lt`, that every node has at most one parent, that each of the four trees has
exactly one node without a parent, and that `bit` relates nodes to bit positions.

The encoder (`relBool`) reads the relations off the list `ctable` of the elements of
the instance. This list is computed tree by tree: the preorder traversal of a tree is
written as a list of events (a node is entered, a node is left) by a recursion on a
budget (`Coding.Budget`) equal to the size of the instance, and the list of events is
read with a stack of the indices of the nodes entered and not yet left, which gives the
parent of each node. It is equal to the list `table`, defined by structural recursion,
without the field `len` (`ctable_eq`).

A structure is read as an instance by `decodeStd` once renumbered by rank in `lt`: the
tree of each sort is rooted at its node without a parent, the children of a node are
listed in the order `lt` (a recursion on a budget equal to the number of elements), and
labels are read in binary off the bit positions. The
problem `problem` holds of a structure when the instance so read is a yes-instance of
`Problem.IsYes`.
-/

namespace FirstOrder

namespace Language

/-- The relational language of instances of the tree pattern transformation testing
problem: four node sorts, bit positions, pattern label kinds, child edges, a linear
order, and the binary digits of the labels. -/
fo_language tpTrans with tp where
  /-- `lt x y`: `x` comes strictly before `y` in the linear order. -/
  lt : 2
  /-- `body x`: `x` is a node of the body pattern `σ`. -/
  body : 1
  /-- `head x`: `x` is a node of the head pattern `σ⋆`. -/
  head : 1
  /-- `src x`: `x` is a node of the source tree `t`. -/
  src : 1
  /-- `tgt x`: `x` is a node of the target tree `t⋆`. -/
  tgt : 1
  /-- `pos x`: `x` is a bit position. -/
  pos : 1
  /-- `sym x`: the pattern node `x` is labelled by a symbol of `Σ`. -/
  sym : 1
  /-- `nvar x`: the pattern node `x` is labelled by a node variable. -/
  nvar : 1
  /-- `tvar x`: the pattern node `x` is labelled by a tree variable. -/
  tvar : 1
  /-- `ivar x`: the pattern node `x` is labelled by an interval variable. -/
  ivar : 1
  /-- `child x y`: `y` is a child of `x`. -/
  child : 2
  /-- `bit x p`: the bit of the number of node `x` at the rank of position `p` is `1`. -/
  bit : 2

end Language

end FirstOrder

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity Problem

/-- The vocabulary. -/
abbrev L : Language := Language.tpTrans

/-! ### The elements of an encoded instance, by structural definitions

The definitions of this section (`nodes`, `maxW`, `flatT`, `table`, `nbits`) describe the
list of the elements of an encoded instance. The encoder does not call them: it computes
the same list (without the field `len`) in the next section. -/

/-- The sort of an element of an encoded instance. -/
inductive Srt where
  | body | head | src | tgt | pos
  deriving DecidableEq

/-- The kind of a pattern label. -/
inductive Knd where
  | sym | nvar | tvar | ivar
  deriving DecidableEq

/-- One element of an encoded instance, as listed by the encoder: its sort, the kind of
its label (`none` for the nodes of the trees and for bit positions), its number (the
label or variable name of a node, the rank of a bit position), the index of its parent
(`none` for a root and for bit positions), and the number of nodes of the subtree it
roots (`1` for a bit position). -/
structure Entry where
  srt : Srt
  knd : Option Knd
  num : ℕ
  par : Option ℕ
  len : ℕ

mutual
/-- Number of nodes of a tree. -/
def nodes {α : Type} : OTree α → ℕ
  | .node _ cs => 1 + nodesL cs
/-- Number of nodes of a forest. -/
def nodesL {α : Type} : List (OTree α) → ℕ
  | [] => 0
  | c :: cs => nodes c + nodesL cs
end

mutual
/-- Largest value of `w` on the labels of a tree. -/
def maxW {α : Type} (w : α → ℕ) : OTree α → ℕ
  | .node a cs => max (w a) (maxWL w cs)
/-- Largest value of `w` on the labels of a forest (`0` if empty). -/
def maxWL {α : Type} (w : α → ℕ) : List (OTree α) → ℕ
  | [] => 0
  | c :: cs => max (maxW w c) (maxWL w cs)
end

mutual
/-- The elements of sort `s` listing the nodes of the tree `t` in preorder, the root
having index `o` and parent `p`; `g` gives the kind and the number of a label. -/
def flatT {α : Type} (s : Srt) (g : α → Option Knd × ℕ) : OTree α → ℕ → Option ℕ → List Entry
  | .node a cs, o, p => ⟨s, (g a).1, (g a).2, p, 1 + nodesL cs⟩ :: flatL s g cs (o + 1) o
/-- The elements listing the trees of a forest in preorder, one tree after the other,
from index `o`, the roots having parent `q`. -/
def flatL {α : Type} (s : Srt) (g : α → Option Knd × ℕ) :
    List (OTree α) → ℕ → ℕ → List Entry
  | [], _, _ => []
  | c :: cs, o, q => flatT s g c o (some q) ++ flatL s g cs (o + nodes c) q
end

/-- Kind and number of a pattern label. -/
def pcode : PLabel → Option Knd × ℕ
  | .sym n => (some .sym, n)
  | .nodeVar n => (some .nvar, n)
  | .treeVar n => (some .tvar, n)
  | .intVar n => (some .ivar, n)

/-- Kind and number of a tree label. -/
def tcode (n : ℕ) : Option Knd × ℕ := (none, n)

/-- The number of bit positions: the largest binary length of a label or variable
name of the instance. -/
def nbits (i : Instance) : ℕ :=
  max (max (maxW PLabel.encSize i.body) (maxW PLabel.encSize i.head))
    (max (maxW Nat.size i.source) (maxW Nat.size i.target))

/-- The bit position of rank `k`. -/
def posEntry (k : ℕ) : Entry := ⟨.pos, none, k, none, 1⟩

/-- All elements of an encoded instance, in the order `lt`: the body, the head, the
source and the target, each in preorder, then the bit positions by rank. -/
def table (i : Instance) : List Entry :=
  flatT .body pcode i.body 0 none ++
  flatT .head pcode i.head (nodes i.body) none ++
  flatT .src tcode i.source (nodes i.body + nodes i.head) none ++
  flatT .tgt tcode i.target (nodes i.body + nodes i.head + nodes i.source) none ++
  (List.range (nbits i)).map posEntry

/-! ### The encoder, as computed

`table` above describes the elements of an encoded instance by structural (mutual)
definitions. The encoder computes the same list, without the field `len`, as follows:
the preorder traversal of each tree is first written as a list of events (`events`,
a recursion on a budget), and the events are then read from left to right with a stack
of the indices of the open nodes (`conv`). -/

/-- One element of an encoded instance, as computed by the encoder: its sort, the kind
of its label, its number, and the index of its parent. -/
structure CEntry where
  srt : Srt
  knd : Option Knd
  num : ℕ
  par : Option ℕ

/-- An element of `table`, without the size of its subtree. -/
def Entry.strip (e : Entry) : CEntry := ⟨e.srt, e.knd, e.num, e.par⟩

/-- An event of the preorder traversal of a tree: a node is entered (with its label),
or the last entered node that is not yet left is left. -/
inductive Ev (α : Type) where
  | op : α → Ev α
  | cl : Ev α

/-- The events of the preorder traversal of a tree: the root is entered, the subtrees
of its children are traversed in order, the root is left. One unit of budget is spent
per node. -/
def events {α : Type} (t : OTree α) : Coding.Budget (List (Ev α)) :=
  Coding.Budget.fix (fun rec t => match t with
    | .node a cs => do
      let rs ← cs.mapM rec
      pure (Ev.op a :: rs.flatten ++ [Ev.cl])) t

/-- The elements of sort `s` read off a list of events: the `j`-th entered node gets the
index `k + j`, the kind and number `g a` of its label `a`, and as parent the node on top
of the stack `st` of the indices of the nodes entered and not yet left. -/
def conv {α : Type} (s : Srt) (g : α → Option Knd × ℕ) : List (Ev α) → List ℕ → ℕ → List CEntry
  | [], _, _ => []
  | .op a :: r, st, k => ⟨s, (g a).1, (g a).2, st.head?⟩ :: conv s g r (k :: st) (k + 1)
  | .cl :: r, [], k => conv s g r [] k
  | .cl :: r, _ :: st, k => conv s g r st k

/-- The elements of sort `s` listing the nodes of the tree `t` in preorder, the root
having index `k` and no parent; the traversal is run with the budget `b`. -/
def entriesOf {α : Type} (s : Srt) (g : α → Option Knd × ℕ) (t : OTree α) (b k : ℕ) :
    List CEntry :=
  conv s g ((Coding.Budget.run (events t) b).getD []) [] k

/-- The budget of the traversals of the trees of an instance: its size `Problem.size`
(the function `Problem.size` is named by a `let`). -/
def budget (i : Instance) : ℕ :=
  let size := Problem.size
  size i

/-- The elements listing the body. -/
def cB (i : Instance) : List CEntry := entriesOf .body pcode i.body (budget i) 0

/-- The elements listing the head. -/
def cH (i : Instance) : List CEntry :=
  entriesOf .head pcode i.head (budget i) (cB i).length

/-- The elements listing the source tree. -/
def cS (i : Instance) : List CEntry :=
  entriesOf .src tcode i.source (budget i) ((cB i).length + (cH i).length)

/-- The elements listing the target tree. -/
def cT (i : Instance) : List CEntry :=
  entriesOf .tgt tcode i.target (budget i)
    ((cB i).length + (cH i).length + (cS i).length)

/-- The largest element of a list of numbers (`0` if empty). -/
def maxL : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (maxL xs)

/-- The number of bit positions, as computed: the largest binary length of the number of
a node. -/
def cnbits (i : Instance) : ℕ :=
  maxL ((cB i ++ cH i ++ cS i ++ cT i).map fun e => Nat.size e.num)

/-- The bit position of rank `k`, as computed. -/
def posC (k : ℕ) : CEntry := ⟨.pos, none, k, none⟩

/-- All elements of an encoded instance, as computed, in the order `lt`. -/
def ctable (i : Instance) : List CEntry :=
  cB i ++ cH i ++ cS i ++ cT i ++ (List.range (cnbits i)).map posC

/-- The encoder: the relations of the structure encoding an instance, on the indices
of `ctable`. -/
def relBool (i : Instance) {n : ℕ} (R : L.Relations n) (x : Fin n → Fin (ctable i).length) :
    Bool :=
  match n, R with
  | _, .lt => decide (x 0 < x 1)
  | _, .body => decide ((ctable i)[x 0].srt = .body)
  | _, .head => decide ((ctable i)[x 0].srt = .head)
  | _, .src => decide ((ctable i)[x 0].srt = .src)
  | _, .tgt => decide ((ctable i)[x 0].srt = .tgt)
  | _, .pos => decide ((ctable i)[x 0].srt = .pos)
  | _, .sym => decide ((ctable i)[x 0].knd = some .sym)
  | _, .nvar => decide ((ctable i)[x 0].knd = some .nvar)
  | _, .tvar => decide ((ctable i)[x 0].knd = some .tvar)
  | _, .ivar => decide ((ctable i)[x 0].knd = some .ivar)
  | _, .child => decide ((ctable i)[x 1].par = some (x 0).val)
  | _, .bit => decide ((ctable i)[x 0].srt ≠ .pos ∧ (ctable i)[x 1].srt = .pos) &&
      Nat.testBit (ctable i)[x 0].num (ctable i)[x 1].num


/-! ### Size bounds -/

theorem encSize_node {α : Type} (w : α → ℕ) (a : α) (cs : List (OTree α)) :
    OTree.encSize w (.node a cs) = 1 + w a + (cs.map (OTree.encSize w)).sum := by
  rw [OTree.encSize]
  congr 2
  conv_rhs => rw [← List.attach_map_subtype_val cs, List.map_map]
  rfl

mutual
theorem nodes_le_encSize {α : Type} (w : α → ℕ) :
    ∀ t : OTree α, nodes t + maxW w t ≤ OTree.encSize w t ∧
      OTree.encSize w t ≤ nodes t * (1 + maxW w t)
  | .node a cs => by
    have h := nodesL_le_encSize w cs
    rw [encSize_node, nodes, maxW]
    refine ⟨by omega, ?_⟩
    have h1 : nodesL cs * (1 + maxWL w cs) ≤ nodesL cs * (1 + max (w a) (maxWL w cs)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : 1 + w a ≤ 1 + max (w a) (maxWL w cs) := by omega
    nlinarith
theorem nodesL_le_encSize {α : Type} (w : α → ℕ) :
    ∀ cs : List (OTree α), nodesL cs + maxWL w cs ≤ (cs.map (OTree.encSize w)).sum ∧
      (cs.map (OTree.encSize w)).sum ≤ nodesL cs * (1 + maxWL w cs)
  | [] => by simp [nodesL, maxWL]
  | c :: cs => by
    have h := nodes_le_encSize w c
    have h' := nodesL_le_encSize w cs
    simp only [List.map_cons, List.sum_cons, nodesL, maxWL]
    refine ⟨by omega, ?_⟩
    have h1 : nodes c * (1 + maxW w c) ≤ nodes c * (1 + max (maxW w c) (maxWL w cs)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : nodesL cs * (1 + maxWL w cs) ≤
        nodesL cs * (1 + max (maxW w c) (maxWL w cs)) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith
end

mutual
theorem length_flatT {α : Type} (s : Srt) (g : α → Option Knd × ℕ) :
    ∀ (t : OTree α) (o : ℕ) (p : Option ℕ), (flatT s g t o p).length = nodes t
  | .node a cs, o, p => by
    rw [flatT, List.length_cons, length_flatL, nodes]; omega
theorem length_flatL {α : Type} (s : Srt) (g : α → Option Knd × ℕ) :
    ∀ (cs : List (OTree α)) (o q : ℕ), (flatL s g cs o q).length = nodesL cs
  | [], _, _ => rfl
  | c :: cs, o, q => by
    rw [flatL, List.length_append, length_flatT, length_flatL, nodesL]
end

theorem length_table (i : Instance) :
    (table i).length =
      nodes i.body + nodes i.head + nodes i.source + nodes i.target + nbits i := by
  simp [table, length_flatT]; omega


/-! ### The computed table is `table` without the field `len` -/

theorem nodes_pos {α : Type} (t : OTree α) : 0 < nodes t := by
  cases t; simp [nodes]

theorem pcode_size (a : PLabel) : (pcode a).1 ≠ none ∧ Nat.size (pcode a).2 = a.encSize := by
  cases a <;> simp [pcode, PLabel.encSize]

mutual
/-- The events of the preorder traversal of a tree (structural definition). -/
def evT {α : Type} : OTree α → List (Ev α)
  | .node a cs => Ev.op a :: (evL cs ++ [Ev.cl])
/-- The events of the traversals of the trees of a forest, one tree after the other. -/
def evL {α : Type} : List (OTree α) → List (Ev α)
  | [] => []
  | c :: cs => evT c ++ evL cs
end

theorem evL_eq {α : Type} (cs : List (OTree α)) : evL cs = (cs.map evT).flatten := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [evL, ih]; simp

/-- The recursion of `events`. -/
def evF {α : Type} (rec : OTree α → Coding.Budget (List (Ev α))) (t : OTree α) :
    Coding.Budget (List (Ev α)) :=
  match t with
  | .node a cs => do
    let rs ← cs.mapM rec
    pure (Ev.op a :: rs.flatten ++ [Ev.cl])

theorem events_eq {α : Type} (t : OTree α) : events t = Coding.Budget.fix evF t := rfl

theorem events_mapM {α : Type} (k : ℕ) (ih : ∀ (t : OTree α) (n : ℕ), n ≤ k → nodes t ≤ n →
      (Coding.Budget.fixAux evF k t).raw n = some (evT t, n - nodes t)) :
    ∀ (cs : List (OTree α)) (n : ℕ), n ≤ k → nodesL cs ≤ n →
      (cs.mapM (Coding.Budget.fixAux evF k)).raw n = some (cs.map evT, n - nodesL cs)
  | [], n, _, _ => by simp [nodesL]
  | c :: cs, n, hk, h => by
    rw [nodesL] at h ⊢
    rw [List.mapM_cons]
    simp only [Coding.Budget.raw_bind, ih c n hk (by omega)]
    rw [events_mapM k ih cs (n - nodes c) (by omega) (by omega)]
    simp only [Coding.Budget.raw_pure, List.map_cons, Option.some.injEq, Prod.mk.injEq, true_and]
    omega

theorem events_raw {α : Type} : ∀ (k : ℕ) (t : OTree α) (n : ℕ), n ≤ k → nodes t ≤ n →
    (Coding.Budget.fixAux evF k t).raw n = some (evT t, n - nodes t)
  | 0, t, n, hk, ht => by have := nodes_pos t; omega
  | k + 1, .node a cs, n, hk, ht => by
    have hp := nodes_pos (OTree.node a cs)
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Coding.Budget.raw_fixAux_succ]
    rw [nodes] at ht ⊢
    show (do let rs ← cs.mapM (Coding.Budget.fixAux evF k)
             pure (Ev.op a :: rs.flatten ++ [Ev.cl]) : Coding.Budget _).raw n = _
    rw [Coding.Budget.raw_bind,
      events_mapM k (fun t n h1 h2 => events_raw k t n h1 h2) cs n (by omega) (by omega)]
    simp only [Coding.Budget.raw_pure, evT, evL_eq, List.cons_append, Option.some.injEq,
      Prod.mk.injEq, true_and]
    omega

theorem run_events {α : Type} (t : OTree α) (n : ℕ) (h : nodes t ≤ n) :
    Coding.Budget.run (events t) n = some (evT t) := by
  rw [Coding.Budget.run, events_eq, Coding.Budget.raw_fix, events_raw n t n le_rfl h]
  rfl

mutual
theorem conv_evT {α : Type} (s : Srt) (g : α → Option Knd × ℕ) :
    ∀ (t : OTree α) (rest : List (Ev α)) (st : List ℕ) (k : ℕ),
      conv s g (evT t ++ rest) st k =
        (flatT s g t k st.head?).map Entry.strip ++ conv s g rest st (k + nodes t)
  | .node a cs, rest, st, k => by
    rw [evT, flatT, List.cons_append, conv, List.append_assoc,
      conv_evL s g cs ([Ev.cl] ++ rest) k st (k + 1)]
    simp only [conv, List.map_cons, nodes, List.cons_append]
    rw [show k + 1 + nodesL cs = k + (1 + nodesL cs) by omega]
    rfl
theorem conv_evL {α : Type} (s : Srt) (g : α → Option Knd × ℕ) :
    ∀ (cs : List (OTree α)) (rest : List (Ev α)) (q : ℕ) (st : List ℕ) (k : ℕ),
      conv s g (evL cs ++ rest) (q :: st) k =
        (flatL s g cs k q).map Entry.strip ++ conv s g rest (q :: st) (k + nodesL cs)
  | [], rest, q, st, k => by simp [evL, flatL, nodesL]
  | c :: cs, rest, q, st, k => by
    rw [evL, flatL, List.append_assoc, conv_evT s g c _ (q :: st) k,
      conv_evL s g cs rest q st (k + nodes c)]
    simp [nodesL, Nat.add_assoc]
end

theorem entriesOf_eq {α : Type} (s : Srt) (g : α → Option Knd × ℕ) (t : OTree α) (b k : ℕ)
    (h : nodes t ≤ b) : entriesOf s g t b k = (flatT s g t k none).map Entry.strip := by
  rw [entriesOf, run_events t b h, Option.getD_some, ← List.append_nil (evT t), conv_evT]
  simp [conv]

theorem nodes_le_size (i : Instance) :
    nodes i.body ≤ Problem.size i ∧ nodes i.head ≤ Problem.size i ∧
      nodes i.source ≤ Problem.size i ∧ nodes i.target ≤ Problem.size i := by
  have hb := nodes_le_encSize PLabel.encSize i.body
  have hh := nodes_le_encSize PLabel.encSize i.head
  have hs := nodes_le_encSize Nat.size i.source
  have ht := nodes_le_encSize Nat.size i.target
  simp only [Problem.size]
  omega

theorem length_map_flatT {α : Type} (s : Srt) (g : α → Option Knd × ℕ) (t : OTree α) (o : ℕ)
    (p : Option ℕ) : ((flatT s g t o p).map Entry.strip).length = nodes t := by
  rw [List.length_map, length_flatT]

theorem cB_eq (i : Instance) : cB i = (flatT .body pcode i.body 0 none).map Entry.strip :=
  entriesOf_eq _ _ _ _ _ (nodes_le_size i).1

theorem cH_eq (i : Instance) :
    cH i = (flatT .head pcode i.head (nodes i.body) none).map Entry.strip := by
  rw [cH, cB_eq, length_map_flatT]
  exact entriesOf_eq _ _ _ _ _ (nodes_le_size i).2.1

theorem cS_eq (i : Instance) :
    cS i = (flatT .src tcode i.source (nodes i.body + nodes i.head) none).map Entry.strip := by
  rw [cS, cB_eq, cH_eq, length_map_flatT, length_map_flatT]
  exact entriesOf_eq _ _ _ _ _ (nodes_le_size i).2.2.1

theorem cT_eq (i : Instance) :
    cT i = (flatT .tgt tcode i.target (nodes i.body + nodes i.head + nodes i.source)
      none).map Entry.strip := by
  rw [cT, cB_eq, cH_eq, cS_eq, length_map_flatT, length_map_flatT, length_map_flatT]
  exact entriesOf_eq _ _ _ _ _ (nodes_le_size i).2.2.2

theorem maxL_append (l₁ l₂ : List ℕ) : maxL (l₁ ++ l₂) = max (maxL l₁) (maxL l₂) := by
  induction l₁ with
  | nil => simp [maxL]
  | cons x xs ih => rw [List.cons_append, maxL, maxL, ih, max_assoc]

mutual
theorem maxL_flatT {α : Type} (s : Srt) (g : α → Option Knd × ℕ) :
    ∀ (t : OTree α) (o : ℕ) (p : Option ℕ),
      maxL ((flatT s g t o p).map fun e => Nat.size e.num) = maxW (fun a => Nat.size (g a).2) t
  | .node a cs, o, p => by
    rw [flatT, List.map_cons, maxL, maxL_flatL, maxW]
theorem maxL_flatL {α : Type} (s : Srt) (g : α → Option Knd × ℕ) :
    ∀ (cs : List (OTree α)) (o q : ℕ),
      maxL ((flatL s g cs o q).map fun e => Nat.size e.num) =
        maxWL (fun a => Nat.size (g a).2) cs
  | [], _, _ => rfl
  | c :: cs, o, q => by
    rw [flatL, List.map_append, maxL_append, maxL_flatT, maxL_flatL, maxWL]
end

theorem maxL_strip {α : Type} (s : Srt) (g : α → Option Knd × ℕ) (t : OTree α) (o : ℕ)
    (p : Option ℕ) :
    maxL (((flatT s g t o p).map Entry.strip).map fun e => Nat.size e.num) =
      maxW (fun a => Nat.size (g a).2) t := by
  rw [List.map_map]
  exact maxL_flatT s g t o p

theorem cnbits_eq (i : Instance) : cnbits i = nbits i := by
  have hp : (fun a => Nat.size (pcode a).2) = PLabel.encSize := funext fun a => (pcode_size a).2
  rw [cnbits, cB_eq, cH_eq, cS_eq, cT_eq, List.map_append, List.map_append, List.map_append,
    maxL_append, maxL_append, maxL_append, maxL_strip, maxL_strip, maxL_strip, maxL_strip, hp,
    nbits, show (fun a : ℕ => Nat.size (tcode a).2) = Nat.size from rfl]
  omega

theorem ctable_eq (i : Instance) : ctable i = (table i).map Entry.strip := by
  rw [ctable, cB_eq, cH_eq, cS_eq, cT_eq, cnbits_eq, table]
  simp only [List.map_append, List.map_map]
  rfl

theorem ctable_length (i : Instance) : (ctable i).length = (table i).length := by
  rw [ctable_eq, List.length_map]

theorem ctable_getElem (i : Instance) (k : ℕ) (h : k < (ctable i).length) :
    (ctable i)[k] = ((table i)[k]'(by rw [← ctable_length]; exact h)).strip := by
  simp only [ctable_eq, List.getElem_map]

namespace Bound

/-- The number of bit positions is at most the size of the instance. -/
theorem cnbits_le (i : Instance) : cnbits i ≤ Problem.size i := by
  have hb := nodes_le_encSize PLabel.encSize i.body
  have hh := nodes_le_encSize PLabel.encSize i.head
  have hs := nodes_le_encSize Nat.size i.source
  have ht := nodes_le_encSize Nat.size i.target
  rw [cnbits_eq, nbits]
  simp only [Problem.size]
  omega

end Bound

/-- Encoding of an instance: the universe is the list `ctable` of its elements (the
list `table` without the field `len`). Its size is the textbook size `Problem.size`. -/
def encoding : Encoding L Instance where
  size := Problem.size
  Univ := fun i => Fin (ctable i).length
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun i {_} R x => relBool i R x
  card_le := Encoding.linear_bound (c := 1) fun i => by
    have hb := nodes_le_encSize PLabel.encSize i.body
    have hh := nodes_le_encSize PLabel.encSize i.head
    have hs := nodes_le_encSize Nat.size i.source
    have ht := nodes_le_encSize Nat.size i.target
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, ctable_length, length_table, Problem.size, nbits]
    omega
  le_card := ⟨1, 2, fun i => by
    have hb := nodes_le_encSize PLabel.encSize i.body
    have hh := nodes_le_encSize PLabel.encSize i.head
    have hs := nodes_le_encSize Nat.size i.source
    have ht := nodes_le_encSize Nat.size i.target
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, ctable_length, length_table, Problem.size]
    have e1 : maxW PLabel.encSize i.body ≤ nbits i := by simp [nbits]
    have e2 : maxW PLabel.encSize i.head ≤ nbits i := by simp [nbits]
    have e3 : maxW Nat.size i.source ≤ nbits i := by simp [nbits]
    have e4 : maxW Nat.size i.target ≤ nbits i := by simp [nbits]
    have f1 := Nat.mul_le_mul_left (nodes i.body) (Nat.add_le_add_left e1 1)
    have f2 := Nat.mul_le_mul_left (nodes i.head) (Nat.add_le_add_left e2 1)
    have f3 := Nat.mul_le_mul_left (nodes i.source) (Nat.add_le_add_left e3 1)
    have f4 := Nat.mul_le_mul_left (nodes i.target) (Nat.add_le_add_left e4 1)
    nlinarith⟩

theorem encoding_size : encoding.size = Problem.size := rfl


/-! ### Reading a structure presented on `Fin n` with `lt` the order of `Fin n` -/

section Read

variable (S : FinPresentation L)

/-- A unary relation of a presented structure. -/
def R1 (r : L.Relations 1) (x : Fin S.card) : Bool := S.relBool r ![x]

/-- A binary relation of a presented structure. -/
def R2 (r : L.Relations 2) (x y : Fin S.card) : Bool := S.relBool r ![x, y]

/-- The number written by a list of binary digits, least significant first. -/
def ofBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * ofBits bs

/-- The bit positions, in increasing order. -/
def positions : List (Fin S.card) := (List.finRange S.card).filter (R1 S tpPos)

/-- The number carried by an element: its bits are read at the bit positions, in
increasing order. -/
def numOf (x : Fin S.card) : ℕ := ofBits ((positions S).map (R2 S tpBit x))

/-- The pattern label of an element (a symbol of `Σ` when no label kind is marked). -/
def plabOf (x : Fin S.card) : PLabel :=
  if R1 S tpSym x then .sym (numOf S x)
  else if R1 S tpNvar x then .nodeVar (numOf S x)
  else if R1 S tpTvar x then .treeVar (numOf S x)
  else if R1 S tpIvar x then .intVar (numOf S x)
  else .sym (numOf S x)

/-- The children of an element, in increasing order. -/
def childrenOf (x : Fin S.card) : List (Fin S.card) :=
  (List.finRange S.card).filter (R2 S tpChild x)

/-- The tree rooted at an element (with labels given by `lab`): the node labelled `lab x`
whose children are the trees rooted at the children of `x`, in increasing order. One
unit of budget is spent per node. -/
def build {β : Type} (lab : Fin S.card → β) (x : Fin S.card) : Coding.Budget (OTree β) :=
  Coding.Budget.fix (fun rec x => do
    let ts ← (childrenOf S x).mapM rec
    pure (.node (lab x) ts)) x

/-- An element of sort `r` without a parent. -/
def isRoot (r : L.Relations 1) (x : Fin S.card) : Bool :=
  R1 S r x && (List.finRange S.card).all fun y => !R2 S tpChild y x

/-- The tree of sort `r`: the tree rooted at the first root of sort `r`, built with a
budget of `n` nodes, `n` being the number of elements (a single node labelled `dflt` if
there is no root of sort `r`, or if the tree has more than `n` nodes). -/
def treeOf {β : Type} (r : L.Relations 1) (lab : Fin S.card → β) (dflt : β) : OTree β :=
  match (List.finRange S.card).find? (isRoot S r) with
  | some x => (Coding.Budget.run (build S lab x) S.card).getD (.node dflt [])
  | none => .node dflt []

/-- The instance read off a presented structure whose order `lt` is the order of
`Fin n`. -/
def decodeStd : Instance :=
  ⟨treeOf S tpBody (plabOf S) (.sym 0), treeOf S tpHead (plabOf S) (.sym 0),
    treeOf S tpSrc (numOf S) 0, treeOf S tpTgt (numOf S) 0⟩

/-- The order `lt` of a presented structure is the order of `Fin n`. -/
def StdOrd : Prop := ∀ x y : Fin S.card, R2 S tpLt x y = decide (x < y)

/-- The relation `lt` of a presented structure is a strict linear order. -/
def linB : Bool :=
  decide ((∀ x, R2 S tpLt x x = false) ∧
    (∀ x y z, R2 S tpLt x y = true → R2 S tpLt y z = true → R2 S tpLt x z = true) ∧
    (∀ x y, x = y ∨ R2 S tpLt x y = true ∨ R2 S tpLt y x = true))

/-- The rank of an element in the order `lt`. -/
def rank (x : Fin S.card) : ℕ := (Finset.univ.filter fun y => R2 S tpLt y x = true).card

/-- The element of rank `k` (`d` if there is none). -/
def unrank (k : ℕ) (d : Fin S.card) : Fin S.card :=
  ((List.finRange S.card).find? fun y => rank S y == k).getD d

/-- The presented structure renumbered by rank in the order `lt`. -/
def normalize : FinPresentation L :=
  ⟨S.card, fun R x => S.relBool R fun j => unrank S (x j) (x j)⟩

end Read

/-- The decoder: if `lt` is a strict linear order, renumber the elements by rank and
read the instance off the renumbered structure. -/
def decode (S : FinPresentation L) : Option Instance :=
  if linB S then some (decodeStd (normalize S)) else none

/-! ### The problem -/

/-- A structure is a yes-instance when it is isomorphic to a presented structure, on
`Fin n` with `lt` the order of `Fin n`, whose instance `decodeStd` is a yes-instance. -/
def Holds (A : Type) [L.Structure A] : Prop :=
  ∃ S : FinPresentation L, StdOrd S ∧ Nonempty (A ≃[L] Fin S.card) ∧ IsYes (decodeStd S)

theorem holds_iso {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B) :
    Holds A → Holds B := by
  rintro ⟨S, hS, ⟨f⟩, hy⟩
  exact ⟨S, hS, ⟨f.comp e.symm⟩, hy⟩

/-- The problem on finite structures. -/
def problem : DecisionProblem L where
  Holds := fun A _ => Holds A
  iso_invariant := fun e => ⟨holds_iso e, holds_iso e.symm⟩


/-! ### Isomorphic presentations ordered as `Fin n` are equal -/

theorem R2_iff (S : FinPresentation L) (r : L.Relations 2) (x y : Fin S.card) :
    R2 S r x y = true ↔ RelMap r ![x, y] := Iff.rfl

theorem map_R2 {S₁ S₂ : FinPresentation L} (e : Fin S₁.card ≃[L] Fin S₂.card)
    (r : L.Relations 2) (x y : Fin S₁.card) : R2 S₂ r (e x) (e y) = R2 S₁ r x y := by
  apply Bool.eq_iff_iff.mpr
  rw [R2_iff, R2_iff, ← e.map_rel r (![x, y])]
  have : (e ∘ ![x, y]) = ![e x, e y] := by
    funext j; fin_cases j <;> rfl
  rw [this]

theorem finPresentation_ext {S₁ S₂ : FinPresentation L} (h : S₁.card = S₂.card)
    (hr : ∀ {k} (R : L.Relations k) (x : Fin k → Fin S₁.card),
      S₁.relBool R x = S₂.relBool R (Fin.cast h ∘ x)) : S₁ = S₂ := by
  obtain ⟨n, r₁⟩ := S₁
  obtain ⟨m, r₂⟩ := S₂
  dsimp only at h
  subst h
  have : @r₁ = @r₂ := by
    funext k R x
    exact hr R x
  subst this
  rfl

theorem eq_of_stdOrd {S₁ S₂ : FinPresentation L} (h₁ : StdOrd S₁) (h₂ : StdOrd S₂)
    (e : Fin S₁.card ≃[L] Fin S₂.card) : S₁ = S₂ := by
  have hlt : ∀ x y, e x < e y ↔ x < y := by
    intro x y
    have := map_R2 e tpLt x y
    rw [h₁, h₂] at this
    simpa using this
  let f : Fin S₁.card ≃o Fin S₂.card :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by
        intro a b
        change e a ≤ e b ↔ a ≤ b
        rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hlt, e.injective.eq_iff] }
  have hval : ∀ x, (e x).val = x.val := fun x => Fin.coe_orderIso_apply f x
  have hnm : S₁.card = S₂.card := by
    simpa using Fintype.card_congr e.toEquiv
  refine finPresentation_ext hnm fun R x => ?_
  have he : (e ∘ x) = (Fin.cast hnm ∘ x) := funext fun j => Fin.ext (hval (x j))
  have := e.map_rel R x
  rw [he] at this
  exact Bool.eq_iff_iff.mpr this.symm

theorem holds_iff {A : Type} [L.Structure A] (S : FinPresentation L) (hS : StdOrd S)
    (e : A ≃[L] Fin S.card) : Holds A ↔ IsYes (decodeStd S) := by
  constructor
  · rintro ⟨S', hS', ⟨f⟩, hy⟩
    rw [eq_of_stdOrd hS hS' (f.comp e.symm)]
    exact hy
  · exact fun hy => ⟨S, hS, ⟨e⟩, hy⟩


/-! ### Renumbering by rank -/

section Normalize

variable (S : FinPresentation L) (hlin : linB S = true)
include hlin

theorem rank_lt_of_lt {x y : Fin S.card} (h : R2 S tpLt x y = true) : rank S x < rank S y := by
  obtain ⟨hirr, htr, -⟩ := of_decide_eq_true hlin
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨x, by simp [h], by simp [hirr x]⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact htr z x y hz h

theorem lt_iff_rank_lt (x y : Fin S.card) : R2 S tpLt x y = true ↔ rank S x < rank S y := by
  refine ⟨rank_lt_of_lt S hlin, fun h => ?_⟩
  obtain ⟨-, -, htot⟩ := of_decide_eq_true hlin
  rcases htot x y with rfl | hxy | hyx
  · exact absurd h (lt_irrefl _)
  · exact hxy
  · exact absurd (rank_lt_of_lt S hlin hyx) (by omega)

theorem rank_injective {x y : Fin S.card} (h : rank S x = rank S y) : x = y := by
  obtain ⟨-, -, htot⟩ := of_decide_eq_true hlin
  rcases htot x y with hxy | hxy | hyx
  · exact hxy
  · exact absurd (rank_lt_of_lt S hlin hxy) (by omega)
  · exact absurd (rank_lt_of_lt S hlin hyx) (by omega)

theorem rank_lt_card (x : Fin S.card) : rank S x < S.card := by
  obtain ⟨hirr, -, -⟩ := of_decide_eq_true hlin
  have : rank S x < (Finset.univ : Finset (Fin S.card)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
    exact ⟨x, Finset.mem_univ _, by simp [hirr x]⟩
  simpa using this

/-- The rank, as an element of `Fin n`. -/
def rankFin (x : Fin S.card) : Fin S.card := ⟨rank S x, rank_lt_card S hlin x⟩

theorem rankFin_bijective : Function.Bijective (rankFin S hlin) :=
  Finite.injective_iff_bijective.mp fun _ _ h =>
    rank_injective S hlin (congrArg Fin.val h)

theorem unrank_rank (y d : Fin S.card) : unrank S (rank S y) d = y := by
  unfold unrank
  cases h : (List.finRange S.card).find? (fun z => rank S z == rank S y) with
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd (by simp) (h y (List.mem_finRange y))
  | some z =>
    have := List.find?_some h
    simp only [beq_iff_eq] at this
    exact rank_injective S hlin this

theorem rank_unrank (k : Fin S.card) : rank S (unrank S k k) = k.val := by
  obtain ⟨y, hy⟩ := (rankFin_bijective S hlin).2 k
  rw [← hy]
  change rank S (unrank S (rank S y) (rankFin S hlin y)) = rank S y
  rw [unrank_rank S hlin]

/-- Renumbering by rank is an isomorphism. -/
noncomputable def normalizeEquiv : Fin S.card ≃[L] Fin (normalize S).card where
  toEquiv := Equiv.ofBijective (rankFin S hlin) (rankFin_bijective S hlin)
  map_fun' := fun {_} f _ => isEmptyElim f
  map_rel' := fun {_} R x => by
    change (normalize S).relBool R _ = true ↔ S.relBool R x = true
    change S.relBool R (fun j => unrank S (rank S (x j)) (rankFin S hlin (x j))) = true ↔ _
    simp only [unrank_rank S hlin]

theorem stdOrd_normalize : StdOrd (normalize S) := by
  show ∀ a b : Fin S.card, R2 (normalize S) tpLt a b = decide (a < b)
  intro a b
  change S.relBool tpLt (fun j => unrank S ((![a, b] : Fin 2 → Fin S.card) j)
    ((![a, b] : Fin 2 → Fin S.card) j)) = _
  have : (fun j => unrank S ((![a, b] : Fin 2 → Fin S.card) j)
      ((![a, b] : Fin 2 → Fin S.card) j)) = ![unrank S a a, unrank S b b] := by
    funext j; fin_cases j <;> rfl
  rw [this]
  change R2 S tpLt _ _ = _
  apply Bool.eq_iff_iff.mpr
  rw [lt_iff_rank_lt S hlin, rank_unrank S hlin, rank_unrank S hlin, decide_eq_true_iff]
  exact Fin.lt_def.symm

end Normalize


/-! ### Properties of the encoder -/

/-- `l` occurs in `T` from index `o`. -/
def Sub (T : List Entry) (o : ℕ) (l : List Entry) : Prop :=
  ∀ j, j < l.length → T[o + j]? = l[j]?

theorem sub_cons {T : List Entry} {o : ℕ} {a : Entry} {l : List Entry} (h : Sub T o (a :: l)) :
    T[o]? = some a ∧ Sub T (o + 1) l := by
  refine ⟨by simpa using h 0 (by simp), fun j hj => ?_⟩
  have := h (j + 1) (by simp; omega)
  rw [show o + (j + 1) = o + 1 + j by omega] at this
  simpa using this

theorem sub_append {T : List Entry} {o : ℕ} {l₁ l₂ : List Entry} (h : Sub T o (l₁ ++ l₂)) :
    Sub T o l₁ ∧ Sub T (o + l₁.length) l₂ := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := h j (by simp; omega)
    rwa [List.getElem?_append_left hj] at this
  · have := h (l₁.length + j) (by simp; omega)
    rw [List.getElem?_append_right (by omega), show l₁.length + j - l₁.length = j by omega,
      show o + (l₁.length + j) = o + l₁.length + j by omega] at this
    exact this

theorem sub_self (T : List Entry) : Sub T 0 T := fun j _ => by simp

theorem sub_le {T : List Entry} {o : ℕ} {l : List Entry} (h : Sub T o l) (hpos : 0 < l.length) :
    o + l.length ≤ T.length := by
  have := h (l.length - 1) (by omega)
  rw [List.getElem?_eq_getElem (l := l) (i := l.length - 1) (by omega)] at this
  have h2 := (List.getElem?_eq_some_iff.mp this).1
  omega

/-- The parent recorded at an index. -/
def parAt (T : List Entry) (y : ℕ) : Option ℕ := (T[y]?).bind Entry.par

section Flat

variable {α : Type} (s : Srt) (g : α → Option Knd × ℕ) (w : α → ℕ) (T : List Entry)

mutual
theorem flatT_spec : ∀ (t : OTree α) (o : ℕ) (p : Option ℕ), Sub T o (flatT s g t o p) →
    ∀ y, o ≤ y → y < o + nodes t → ∃ e, T[y]? = some e ∧ e.srt = s ∧
      (∃ a, (e.knd, e.num) = g a ∧ w a ≤ maxW w t) ∧
      ((y = o ∧ e.par = p ∧ e.len = nodes t) ∨
        ∃ z, e.par = some z ∧ o ≤ z ∧ z < y ∧ ∃ ez, T[z]? = some ez ∧ y < z + ez.len)
  | .node a cs, o, p, h, y, hy₁, hy₂ => by
    rw [flatT] at h
    obtain ⟨h₀, h₁⟩ := sub_cons h
    rcases Nat.eq_or_lt_of_le hy₁ with rfl | hlt
    · refine ⟨_, h₀, rfl, ⟨a, rfl, by simp [maxW]⟩, Or.inl ⟨rfl, rfl, ?_⟩⟩
      simp [nodes]
    · rw [nodes] at hy₂
      obtain ⟨e, he, hs, ⟨b, hb, hw⟩, hp⟩ :=
        flatL_spec cs (o + 1) o h₁ y hlt (by omega)
      refine ⟨e, he, hs, ⟨b, hb, by simp [maxW]; omega⟩, Or.inr ?_⟩
      rcases hp with hp | ⟨z, hz, hz₁, hz₂, hz₃⟩
      · exact ⟨o, hp, le_refl _, hlt, _, h₀, by simp; omega⟩
      · exact ⟨z, hz, by omega, hz₂, hz₃⟩
theorem flatL_spec : ∀ (cs : List (OTree α)) (o q : ℕ), Sub T o (flatL s g cs o q) →
    ∀ y, o ≤ y → y < o + nodesL cs → ∃ e, T[y]? = some e ∧ e.srt = s ∧
      (∃ a, (e.knd, e.num) = g a ∧ w a ≤ maxWL w cs) ∧
      (e.par = some q ∨
        ∃ z, e.par = some z ∧ o ≤ z ∧ z < y ∧ ∃ ez, T[z]? = some ez ∧ y < z + ez.len)
  | [], _, _, _, y, h₁, h₂ => by simp [nodesL] at h₂; omega
  | c :: cs, o, q, h, y, hy₁, hy₂ => by
    rw [flatL] at h
    obtain ⟨h₁, h₂⟩ := sub_append h
    rw [length_flatT] at h₂
    rw [nodesL] at hy₂
    by_cases hy : y < o + nodes c
    · obtain ⟨e, he, hs, ⟨b, hb, hw⟩, hp⟩ := flatT_spec c o (some q) h₁ y hy₁ hy
      refine ⟨e, he, hs, ⟨b, hb, by simp [maxWL]; omega⟩, ?_⟩
      rcases hp with ⟨-, hp, -⟩ | hp
      · exact Or.inl hp
      · exact Or.inr hp
    · obtain ⟨e, he, hs, ⟨b, hb, hw⟩, hp⟩ :=
        flatL_spec cs (o + nodes c) q h₂ y (by omega) (by omega)
      refine ⟨e, he, hs, ⟨b, hb, by simp [maxWL]; omega⟩, ?_⟩
      rcases hp with hp | ⟨z, hz, hz₁, hz₂, hz₃⟩
      · exact Or.inl hp
      · exact Or.inr ⟨z, hz, by omega, hz₂, hz₃⟩
end

end Flat


/-- The indices of the roots of the trees of a forest listed from index `o`. -/
def startsL {α : Type} : List (OTree α) → ℕ → List ℕ
  | [], _ => []
  | c :: cs, o => o :: startsL cs (o + nodes c)

/-- Every recorded parent is an earlier index whose subtree contains the child. -/
def ParOK (T : List Entry) : Prop :=
  ∀ y z, parAt T y = some z → z < y ∧ ∃ ez, T[z]? = some ez ∧ y < z + ez.len

section Flat2

variable {α : Type} (s : Srt) (g : α → Option Knd × ℕ) (T : List Entry)

theorem range'_split (a m n : ℕ) :
    List.range' a (m + n) = List.range' a m ++ List.range' (a + m) n := by
  rw [← List.range'_append, one_mul]


theorem filter_flatL : ∀ (cs : List (OTree α)) (o q : ℕ), Sub T o (flatL s g cs o q) → q < o →
    (List.range' o (nodesL cs)).filter (fun y => decide (parAt T y = some q)) = startsL cs o
  | [], _, _, _, _ => by simp [nodesL, startsL]
  | c :: cs, o, q, h, hq => by
    rw [flatL] at h
    obtain ⟨h₁, h₂⟩ := sub_append h
    rw [length_flatT] at h₂
    rw [nodesL, ← List.range'_append, List.filter_append, startsL, one_mul,
      filter_flatL cs (o + nodes c) q h₂ (by omega)]
    have hc := nodes_pos c
    obtain ⟨k, hk⟩ : ∃ k, nodes c = k + 1 := ⟨nodes c - 1, by omega⟩
    rw [hk, List.range'_succ, List.filter_cons]
    have hspec := flatT_spec s g (fun _ => 0) T c o (some q) h₁
    obtain ⟨e, he, -, -, hp⟩ := hspec o (le_refl _) (by omega)
    have hpo : parAt T o = some q := by
      rcases hp with ⟨-, hp, -⟩ | ⟨z, -, hz₁, hz₂, -⟩
      · simp [parAt, he, hp]
      · omega
    have hnil : (List.range' (o + 1) k).filter (fun y => decide (parAt T y = some q)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y hy
      rw [List.mem_range'_1] at hy
      obtain ⟨e', he', -, -, hp'⟩ := hspec y (by omega) (by omega)
      rcases hp' with ⟨hyo, -⟩ | ⟨z, hz, hz₁, -, -⟩
      · omega
      · simp only [parAt, he', Option.bind_some, hz, decide_eq_true_eq, Option.some.injEq]
        omega
    simp [hpo, hnil]

theorem filter_children (a : α) (cs : List (OTree α)) (o : ℕ) (p : Option ℕ)
    (h : Sub T o (flatT s g (.node a cs) o p)) (hT : ParOK T) :
    (List.range T.length).filter (fun y => decide (parAt T y = some o)) = startsL cs (o + 1) := by
  have hlen := sub_le h (by simp [length_flatT, nodes_pos])
  rw [length_flatT, nodes] at hlen
  rw [flatT] at h
  obtain ⟨h₀, h₁⟩ := sub_cons h
  have hr : List.range' 0 T.length = List.range' 0 (o + 1) ++ List.range' (o + 1) (nodesL cs) ++
      List.range' (o + 1 + nodesL cs) (T.length - (o + 1 + nodesL cs)) := by
    conv_lhs => rw [show T.length = (o + 1) + (nodesL cs + (T.length - (o + 1 + nodesL cs)))
      by omega]
    rw [range'_split, range'_split, List.append_assoc]
    simp
  rw [List.range_eq_range', hr, List.filter_append, List.filter_append,
    filter_flatL s g T cs (o + 1) o h₁ (by omega)]
  have e1 : (List.range' 0 (o + 1)).filter (fun y => decide (parAt T y = some o)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro y hy
    rw [List.mem_range'_1] at hy
    simp only [decide_eq_true_eq]
    intro hp
    have := (hT y o hp).1
    omega
  have e2 : (List.range' (o + 1 + nodesL cs)
      (T.length - (o + 1 + nodesL cs))).filter (fun y => decide (parAt T y = some o)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro y hy
    rw [List.mem_range'_1] at hy
    simp only [decide_eq_true_eq]
    intro hp
    obtain ⟨-, ez, hez, hy'⟩ := hT y o hp
    rw [h₀, Option.some.injEq] at hez
    subst hez
    simp at hy'
    omega
  rw [e1, e2]
  simp

end Flat2


/-! ### The elements of an encoded instance -/

/-- Element `y`, recorded as `e`, is a node of the tree of sort `s` listed in `T` from
index `o` with `n` nodes. -/
def Blk (T : List Entry) (s : Srt) (o n y : ℕ) (e : Entry) : Prop :=
  e.srt = s ∧ o ≤ y ∧ y < o + n ∧ (e.par = none ↔ y = o) ∧
  (∀ z, e.par = some z → o ≤ z ∧ z < y ∧ ∃ ez, T[z]? = some ez ∧ y < z + ez.len) ∧
  (∀ z, o ≤ z → z < o + n → ∃ ez, T[z]? = some ez ∧ ez.srt = s)

theorem blk_of_sub {α : Type} (s : Srt) (g : α → Option Knd × ℕ) (w : α → ℕ) (T : List Entry)
    (t : OTree α) (o : ℕ) (h : Sub T o (flatT s g t o none)) (y : ℕ) (hy₁ : o ≤ y)
    (hy₂ : y < o + nodes t) :
    ∃ e, T[y]? = some e ∧ Blk T s o (nodes t) y e ∧ ∃ a, (e.knd, e.num) = g a ∧ w a ≤ maxW w t := by
  obtain ⟨e, he, hs, hl, hp⟩ := flatT_spec s g w T t o none h y hy₁ hy₂
  refine ⟨e, he, ⟨hs, hy₁, hy₂, ?_, ?_, ?_⟩, hl⟩
  · rcases hp with ⟨rfl, hp, -⟩ | ⟨z, hz, hz₁, hz₂, -⟩
    · simp [hp]
    · simp [hz]; omega
  · intro z hz
    rcases hp with ⟨-, hp, -⟩ | ⟨z', hz', hz₁, hz₂, hz₃⟩
    · rw [hp] at hz; cases hz
    · rw [hz'] at hz; cases hz
      exact ⟨hz₁, hz₂, hz₃⟩
  · intro z hz₁ hz₂
    obtain ⟨ez, hez, hs', -⟩ := flatT_spec s g w T t o none h z hz₁ hz₂
    exact ⟨ez, hez, hs'⟩

section Table

variable (i : Instance)

/-- Index of the root of the head. -/
def oH : ℕ := nodes i.body
/-- Index of the root of the source. -/
def oS : ℕ := oH i + nodes i.head
/-- Index of the root of the target. -/
def oT : ℕ := oS i + nodes i.source
/-- Number of nodes; index of the first bit position. -/
def oP : ℕ := oT i + nodes i.target

theorem length_table' : (table i).length = oP i + nbits i := by
  rw [length_table]; simp [oP, oT, oS, oH]

theorem table_entry (y : ℕ) (hy : y < (table i).length) :
    ∃ e, (table i)[y]? = some e ∧
      ((oP i ≤ y ∧ e = posEntry (y - oP i)) ∨
       (y < oP i ∧ e.num < 2 ^ nbits i ∧ (e.knd ≠ none ↔ (e.srt = .body ∨ e.srt = .head)) ∧
        (Blk (table i) .body 0 (nodes i.body) y e ∨ Blk (table i) .head (oH i) (nodes i.head) y e ∨
         Blk (table i) .src (oS i) (nodes i.source) y e ∨
         Blk (table i) .tgt (oT i) (nodes i.target) y e))) := by
  have h := sub_self (table i)
  conv at h => arg 3; rw [table]
  obtain ⟨h, hP⟩ := sub_append h
  obtain ⟨h, hT⟩ := sub_append h
  obtain ⟨h, hS⟩ := sub_append h
  obtain ⟨hB, hH⟩ := sub_append h
  simp only [List.length_append, length_flatT, zero_add] at hH hS hT hP
  have hy' := hy
  rw [length_table'] at hy'
  have nb : nbits i = max (max (maxW PLabel.encSize i.body) (maxW PLabel.encSize i.head))
    (max (maxW Nat.size i.source) (maxW Nat.size i.target)) := rfl
  by_cases h1 : y < oH i
  · obtain ⟨e, he, hb, a, ha, hw⟩ :=
      blk_of_sub .body pcode PLabel.encSize _ i.body 0 hB y (Nat.zero_le _) (by simp [oH] at h1 ⊢; omega)
    have := pcode_size a
    simp only [Prod.ext_iff] at ha
    refine ⟨e, he, Or.inr ⟨by simp [oP, oT, oS]; omega, ?_, ?_, Or.inl hb⟩⟩
    · rw [← Nat.size_le, ha.2, this.2]; omega
    · simp [ha.1, this.1, hb.1]
  by_cases h2 : y < oS i
  · obtain ⟨e, he, hb, a, ha, hw⟩ :=
      blk_of_sub .head pcode PLabel.encSize _ i.head (oH i) hH y (by omega) (by simp [oS] at h2; omega)
    have := pcode_size a
    simp only [Prod.ext_iff] at ha
    refine ⟨e, he, Or.inr ⟨by simp [oP, oT]; omega, ?_, ?_, Or.inr (Or.inl hb)⟩⟩
    · rw [← Nat.size_le, ha.2, this.2]; omega
    · simp [ha.1, this.1, hb.1]
  by_cases h3 : y < oT i
  · obtain ⟨e, he, hb, a, ha, hw⟩ :=
      blk_of_sub .src tcode Nat.size _ i.source (oS i) (by simpa [oS, oH] using hS) y (by omega)
        (by simp [oT] at h3; omega)
    simp only [tcode, Prod.ext_iff] at ha
    refine ⟨e, he, Or.inr ⟨by simp [oP]; omega, ?_, ?_, Or.inr (Or.inr (Or.inl hb))⟩⟩
    · rw [← Nat.size_le, ha.2]; omega
    · simp [ha.1, hb.1]
  by_cases h4 : y < oP i
  · obtain ⟨e, he, hb, a, ha, hw⟩ :=
      blk_of_sub .tgt tcode Nat.size _ i.target (oT i) (by simpa [oT, oS, oH] using hT) y (by omega)
        (by simp [oP] at h4; omega)
    simp only [tcode, Prod.ext_iff] at ha
    refine ⟨e, he, Or.inr ⟨h4, ?_, ?_, Or.inr (Or.inr (Or.inr hb))⟩⟩
    · rw [← Nat.size_le, ha.2]; omega
    · simp [ha.1, hb.1]
  · have := hP (y - oP i) (by simp; omega)
    rw [show nodes i.body + nodes i.head + nodes i.source + nodes i.target + (y - oP i) = y by
      simp [oP, oT, oS, oH] at h4 ⊢; omega] at this
    rw [List.getElem?_map, List.getElem?_range (by omega)] at this
    exact ⟨posEntry (y - oP i), this, Or.inl ⟨by omega, rfl⟩⟩

end Table


/-! ### Well-formedness -/

fo_predicates Language.tpTrans tp

/-- `lt` is a strict linear order. -/
noncomputable def wfOrder : L.Sentence :=
  fo% (∀ x, ¬ tpLt(x, x)) ∧ (∀ x y z, tpLt(x, y) ∧ tpLt(y, z) → tpLt(x, z)) ∧
    (∀ x y, x ≐ y ∨ tpLt(x, y) ∨ tpLt(y, x))

/-- Every element has exactly one sort. -/
noncomputable def wfSorts : L.Sentence :=
  fo% ∀ x, (tpBody(x) ∨ tpHead(x) ∨ tpSrc(x) ∨ tpTgt(x) ∨ tpPos(x)) ∧
    (tpBody(x) → ¬ tpHead(x) ∧ ¬ tpSrc(x) ∧ ¬ tpTgt(x) ∧ ¬ tpPos(x)) ∧
    (tpHead(x) → ¬ tpSrc(x) ∧ ¬ tpTgt(x) ∧ ¬ tpPos(x)) ∧
    (tpSrc(x) → ¬ tpTgt(x) ∧ ¬ tpPos(x)) ∧ (tpTgt(x) → ¬ tpPos(x))

/-- Every node of a pattern carries exactly one label kind; no other element carries
one. -/
noncomputable def wfKinds : L.Sentence :=
  fo% ∀ x, ((tpBody(x) ∨ tpHead(x)) ↔ (tpSym(x) ∨ tpNvar(x) ∨ tpTvar(x) ∨ tpIvar(x))) ∧
    (tpSym(x) → ¬ tpNvar(x) ∧ ¬ tpTvar(x) ∧ ¬ tpIvar(x)) ∧
    (tpNvar(x) → ¬ tpTvar(x) ∧ ¬ tpIvar(x)) ∧ (tpTvar(x) → ¬ tpIvar(x))

/-- Child edges join nodes of the same tree, the parent coming first in the order. -/
noncomputable def wfChild : L.Sentence :=
  fo% ∀ x y, tpChild(x, y) → tpLt(x, y) ∧ ¬ tpPos(x) ∧ (tpBody(x) ↔ tpBody(y)) ∧
    (tpHead(x) ↔ tpHead(y)) ∧ (tpSrc(x) ↔ tpSrc(y)) ∧ (tpTgt(x) ↔ tpTgt(y))

/-- Every element has at most one parent. -/
noncomputable def wfParent : L.Sentence :=
  fo% ∀ x x' y, tpChild(x, y) ∧ tpChild(x', y) → x ≐ x'

/-- Exactly one element of sort `K` has no parent (the root of the tree of sort `K`). -/
noncomputable def wfRoot (K : L.Relations 1) : L.Sentence :=
  fo% ∃ x, (K)(x) ∧ (∀ y, ¬ tpChild(y, x)) ∧ ∀ z, (K)(z) ∧ (∀ y, ¬ tpChild(y, z)) → z ≐ x

/-- Bits relate a node to a bit position. -/
noncomputable def wfBit : L.Sentence :=
  fo% ∀ x p, tpBit(x, p) → ¬ tpPos(x) ∧ tpPos(p)

/-- The well-formedness sentence: the structure is made of a strict linear order, four
trees (each with a unique root, every node having at most one parent, which comes first
in the order), pattern label kinds on the nodes of the two patterns, and bit positions
for the binary digits of the numbers of the nodes. -/
noncomputable def wfSentence : L.Sentence :=
  wfOrder ⊓ wfSorts ⊓ wfKinds ⊓ wfChild ⊓ wfParent ⊓ wfRoot tpBody ⊓ wfRoot tpHead ⊓
    wfRoot tpSrc ⊓ wfRoot tpTgt ⊓ wfBit

/-- The well-formed structures. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

theorem fin_cons_two {A : Type} {n : ℕ} (a : A) (f : Fin (n + 2) → A) :
    (Fin.cons a f : Fin (n + 3) → A) 2 = f 1 := rfl

set_option hygiene false in
/-- Unfold the realization of a sentence of the surface syntax. -/
local macro "wf_simp" : tactic => `(tactic| simp only [Sentence.Realize, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_not, Formula.realize_iff, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi,
    Fin.forall_fin_zero_pi, Fin.cons_zero, Fin.cons_succ, Fin.cons_one, fin_cons_two,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi])

theorem realize_wfSentence {A : Type} [L.Structure A] :
    A ⊨ wfSentence ↔ A ⊨ wfOrder ∧ A ⊨ wfSorts ∧ A ⊨ wfKinds ∧ A ⊨ wfChild ∧ A ⊨ wfParent ∧
      A ⊨ wfRoot tpBody ∧ A ⊨ wfRoot tpHead ∧ A ⊨ wfRoot tpSrc ∧ A ⊨ wfRoot tpTgt ∧
      A ⊨ wfBit := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, and_assoc]

/-! ### Encoded instances are well-formed -/

/-- The indices of `table` as indices of `ctable`. -/
abbrev toC (i : Instance) : Fin (table i).length → Fin (ctable i).length :=
  Fin.cast (ctable_length i).symm

/-- The structure encoding an instance, as a presented structure on the indices of
`table`. -/
abbrev encPres (i : Instance) : FinPresentation L :=
  ⟨(table i).length, fun R x => relBool i R (toC i ∘ x)⟩

section Enc

variable (i : Instance)

theorem toC_getElem (a : Fin (table i).length) : (ctable i)[toC i a] = (table i)[a].strip := by
  simp only [Fin.getElem_fin, toC, Fin.val_cast]
  exact ctable_getElem i _ _

theorem encPres_lt (a b : Fin (table i).length) : R2 (encPres i) tpLt a b = decide (a < b) := rfl
theorem encPres_body (a : Fin (table i).length) :
    R1 (encPres i) tpBody a = decide ((table i)[a].srt = .body) := by
  change decide ((ctable i)[toC i a].srt = .body) = _
  rw [toC_getElem]; rfl
theorem encPres_head (a : Fin (table i).length) :
    R1 (encPres i) tpHead a = decide ((table i)[a].srt = .head) := by
  change decide ((ctable i)[toC i a].srt = .head) = _
  rw [toC_getElem]; rfl
theorem encPres_src (a : Fin (table i).length) :
    R1 (encPres i) tpSrc a = decide ((table i)[a].srt = .src) := by
  change decide ((ctable i)[toC i a].srt = .src) = _
  rw [toC_getElem]; rfl
theorem encPres_tgt (a : Fin (table i).length) :
    R1 (encPres i) tpTgt a = decide ((table i)[a].srt = .tgt) := by
  change decide ((ctable i)[toC i a].srt = .tgt) = _
  rw [toC_getElem]; rfl
theorem encPres_pos (a : Fin (table i).length) :
    R1 (encPres i) tpPos a = decide ((table i)[a].srt = .pos) := by
  change decide ((ctable i)[toC i a].srt = .pos) = _
  rw [toC_getElem]; rfl
theorem encPres_sym (a : Fin (table i).length) :
    R1 (encPres i) tpSym a = decide ((table i)[a].knd = some .sym) := by
  change decide ((ctable i)[toC i a].knd = some .sym) = _
  rw [toC_getElem]; rfl
theorem encPres_nvar (a : Fin (table i).length) :
    R1 (encPres i) tpNvar a = decide ((table i)[a].knd = some .nvar) := by
  change decide ((ctable i)[toC i a].knd = some .nvar) = _
  rw [toC_getElem]; rfl
theorem encPres_tvar (a : Fin (table i).length) :
    R1 (encPres i) tpTvar a = decide ((table i)[a].knd = some .tvar) := by
  change decide ((ctable i)[toC i a].knd = some .tvar) = _
  rw [toC_getElem]; rfl
theorem encPres_ivar (a : Fin (table i).length) :
    R1 (encPres i) tpIvar a = decide ((table i)[a].knd = some .ivar) := by
  change decide ((ctable i)[toC i a].knd = some .ivar) = _
  rw [toC_getElem]; rfl
theorem encPres_child (a b : Fin (table i).length) :
    R2 (encPres i) tpChild a b = decide ((table i)[b].par = some a.val) := by
  change decide ((ctable i)[toC i b].par = some (toC i a).val) = _
  rw [toC_getElem]; rfl
theorem encPres_bit (a b : Fin (table i).length) :
    R2 (encPres i) tpBit a b = (decide ((table i)[a].srt ≠ .pos ∧ (table i)[b].srt = .pos) &&
      Nat.testBit (table i)[a].num (table i)[b].num) := by
  change (decide ((ctable i)[toC i a].srt ≠ .pos ∧ (ctable i)[toC i b].srt = .pos) &&
      Nat.testBit (ctable i)[toC i a].num (ctable i)[toC i b].num) = _
  rw [toC_getElem, toC_getElem]; rfl

end Enc


section TableFacts

variable (i : Instance)

theorem parOK_table : ParOK (table i) := by
  intro y z h
  unfold parAt at h
  cases he : (table i)[y]? with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he, Option.bind_some] at h
    have hy : y < (table i).length := (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨e', he', hc⟩ := table_entry i y hy
    rw [he, Option.some.injEq] at he'
    subst he'
    rcases hc with ⟨-, rfl⟩ | ⟨-, -, -, hb | hb | hb | hb⟩
    · simp [posEntry] at h
    all_goals obtain ⟨z₁, z₂, z₃⟩ := hb.2.2.2.2.1 z h; exact ⟨z₂, z₃⟩

theorem child_srt (y z : ℕ) (h : parAt (table i) y = some z) :
    ∃ ey ez, (table i)[y]? = some ey ∧ (table i)[z]? = some ez ∧ ez.srt = ey.srt ∧
      ey.srt ≠ .pos := by
  unfold parAt at h
  cases he : (table i)[y]? with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he, Option.bind_some] at h
    have hy : y < (table i).length := (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨e', he', hc⟩ := table_entry i y hy
    rw [he, Option.some.injEq] at he'
    subst he'
    rcases hc with ⟨-, rfl⟩ | ⟨-, -, -, hb | hb | hb | hb⟩
    · simp [posEntry] at h
    all_goals
      obtain ⟨hs, ho, hn, -, hp, hall⟩ := hb
      obtain ⟨z₁, z₂, -⟩ := hp z h
      obtain ⟨ez, hez, hs'⟩ := hall z z₁ (by omega)
      exact ⟨_, ez, rfl, hez, by rw [hs, hs'], by rw [hs]; simp⟩

/-- The index of the root of the tree of a sort. -/
def rootIdx : Srt → ℕ
  | .body => 0
  | .head => oH i
  | .src => oS i
  | .tgt => oT i
  | .pos => 0

theorem root_iff (K : Srt) (hK : K ≠ .pos) (y : ℕ) (e : Entry) (he : (table i)[y]? = some e) :
    (e.srt = K ∧ e.par = none) ↔ y = rootIdx i K := by
  have hy : y < (table i).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨e', he', hc⟩ := table_entry i y hy
  rw [he, Option.some.injEq] at he'
  subst he'
  have p1 := nodes_pos i.body
  have p2 := nodes_pos i.head
  have p3 := nodes_pos i.source
  have p4 := nodes_pos i.target
  rcases hc with ⟨h1, rfl⟩ | ⟨h1, -, -, hb | hb | hb | hb⟩
  · cases K <;> simp_all [posEntry, rootIdx, oP, oT, oS, oH] <;> omega
  all_goals
    obtain ⟨hs, ho, hn, hr, -, -⟩ := hb
    rw [hs]
    cases K <;> simp_all [rootIdx, oP, oT, oS, oH] <;> omega

end TableFacts


section EncWF

variable (i : Instance)

/-- The encoded structure, on `Fin n`. -/
abbrev encStr : L.Structure (Fin (table i).length) := FinPresentation.str (encPres i)

theorem rm1 (r : L.Relations 1) (a : Fin (table i).length) :
    @RelMap L _ (encStr i) 1 r ![a] ↔ R1 (encPres i) r a = true := Iff.rfl

theorem rm2 (r : L.Relations 2) (a b : Fin (table i).length) :
    @RelMap L _ (encStr i) 2 r ![a, b] ↔ R2 (encPres i) r a b = true := Iff.rfl

theorem par_none_iff (z : Fin (table i).length) :
    (∀ y : Fin (table i).length, ¬ (table i)[z.val].par = some y.val) ↔
      (table i)[z.val].par = none := by
  constructor
  · intro h
    cases hp : (table i)[z.val].par with
    | none => rfl
    | some w =>
      have : parAt (table i) z.val = some w := by
        simp [parAt, hp]
      have := (parOK_table i _ _ this).1
      exact absurd hp (h ⟨w, by omega⟩)
  · intro h y
    simp [h]

theorem enc_root (K : L.Relations 1) (s : Srt) (hs : s ≠ .pos)
    (hK : ∀ a : Fin (table i).length, R1 (encPres i) K a = decide ((table i)[a.val].srt = s)) :
    @Sentence.Realize L (Fin (table i).length) (encStr i) (wfRoot K) := by
  show @Sentence.Realize L _ (encStr i) (wfRoot K)
  rw [wfRoot]; wf_simp
  simp only [rm1, rm2, hK, encPres_child, decide_eq_true_eq, Fin.getElem_fin]
  have key : ∀ z : Fin (table i).length, ((table i)[z.val].srt = s ∧
      ∀ y : Fin (table i).length, ¬ (table i)[z.val].par = some y.val) ↔
        z.val = rootIdx i s := by
    intro z
    rw [par_none_iff]
    exact root_iff i s hs z.val _ (List.getElem?_eq_getElem z.isLt)
  have hr : rootIdx i s < (table i).length := by
    have p1 := nodes_pos i.body
    have p2 := nodes_pos i.head
    have p3 := nodes_pos i.source
    have p4 := nodes_pos i.target
    rw [length_table']
    cases s <;> simp_all [rootIdx, oP, oT, oS, oH] <;> omega
  obtain ⟨k1, k2⟩ := (key ⟨rootIdx i s, hr⟩).mpr rfl
  exact ⟨⟨rootIdx i s, hr⟩, k1, k2, fun z hz => Fin.ext ((key z).mp hz)⟩

theorem enc_wf' : @Sentence.Realize L (Fin (table i).length) (encStr i) wfSentence := by
  show @Sentence.Realize L _ (encStr i) wfSentence
  rw [@realize_wfSentence _ (encStr i)]
  refine ⟨?_, ?_, ?_, ?_, ?_, enc_root i tpBody .body (by simp) (encPres_body i),
    enc_root i tpHead .head (by simp) (encPres_head i),
    enc_root i tpSrc .src (by simp) (encPres_src i),
    enc_root i tpTgt .tgt (by simp) (encPres_tgt i), ?_⟩
  · rw [wfOrder]; wf_simp
    simp only [rm2, encPres_lt, decide_eq_true_eq]
    exact ⟨fun a => lt_irrefl a, fun a b c h => h.1.trans h.2, fun a b => by
      rcases lt_trichotomy a b with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)⟩
  · rw [wfSorts]; wf_simp
    simp only [rm1, encPres_body, encPres_head, encPres_src, encPres_tgt, encPres_pos,
      decide_eq_true_eq]
    intro a
    cases (table i)[a].srt <;> simp
  · rw [wfKinds]; wf_simp
    simp only [rm1, encPres_body, encPres_head, encPres_sym, encPres_nvar, encPres_tvar,
      encPres_ivar, decide_eq_true_eq, Fin.getElem_fin]
    intro a
    obtain ⟨e, he, hc⟩ := table_entry i a.val a.isLt
    rw [List.getElem?_eq_getElem a.isLt, Option.some.injEq] at he
    have hk : (table i)[a.val].knd ≠ none ↔
        ((table i)[a.val].srt = .body ∨ (table i)[a.val].srt = .head) := by
      rcases hc with ⟨-, rfl⟩ | ⟨-, -, hk, -⟩
      · rw [he]; simp [posEntry]
      · rw [he]; exact hk
    rw [← hk]
    cases (table i)[a.val].knd with
    | none => simp
    | some k => cases k <;> simp
  · rw [wfChild]; wf_simp
    simp only [rm1, rm2, encPres_lt, encPres_child, encPres_body, encPres_head, encPres_src,
      encPres_tgt, encPres_pos, decide_eq_true_eq, Fin.getElem_fin]
    intro a b hab
    have hp : parAt (table i) b.val = some a.val := by
      simp [parAt, hab]
    have hlt := (parOK_table i _ _ hp).1
    obtain ⟨ey, ez, hey, hez, hs, hpos⟩ := child_srt i _ _ hp
    rw [List.getElem?_eq_getElem b.isLt, Option.some.injEq] at hey
    rw [List.getElem?_eq_getElem a.isLt, Option.some.injEq] at hez
    subst hey hez
    refine ⟨hlt, by rw [hs]; exact hpos, ?_⟩
    rw [hs]
    simp
  · rw [wfParent]; wf_simp
    simp only [rm2, encPres_child, decide_eq_true_eq]
    intro a a' b h
    have h2 := h.2
    rw [h.1, Option.some.injEq] at h2
    exact Fin.ext h2
  · rw [wfBit]; wf_simp
    simp only [rm1, rm2, encPres_bit, encPres_pos, Bool.and_eq_true, decide_eq_true_eq]
    exact fun a b h => h.1

/-- The structure encoding an instance is isomorphic to its presentation on the indices
of `table`. -/
def encEquiv : @Language.Equiv L (encoding.Univ i) (Fin (table i).length) (encoding.str i)
    (encStr i) :=
  @Language.Equiv.mk L (encoding.Univ i) (Fin (encPres i).card) (encoding.str i)
    (FinPresentation.str (encPres i)) (finCongr (ctable_length i)) (fun {_} f _ => isEmptyElim f)
    (fun {_} _ _ => Iff.rfl)

theorem enc_wf : encoding.Univ i ⊨ wfSentence :=
  (@StrongHomClass.realize_sentence L (encoding.Univ i) (Fin (table i).length) (encoding.str i)
    (encStr i) _ _ _ (encEquiv i) wfSentence).mpr (enc_wf' i)

end EncWF


/-! ### Reading an encoded instance back -/

theorem ofBits_testBit : ∀ (m v : ℕ), v < 2 ^ m → ofBits ((List.range m).map v.testBit) = v
  | 0, v, hv => by simp at hv; simp [hv, ofBits]
  | m + 1, v, hv => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, ofBits]
    have : (v.testBit ∘ Nat.succ) = (v / 2).testBit := by
      funext k; simp [Nat.testBit_succ]
    rw [this, ofBits_testBit m (v / 2) (by rw [pow_succ] at hv; omega), Nat.testBit_zero]
    split <;> simp_all <;> omega

theorem map_val_filter_finRange (n : ℕ) (q : ℕ → Bool) :
    ((List.finRange n).filter (fun a => q a.val)).map Fin.val = (List.range n).filter q := by
  rw [← List.map_coe_finRange_eq_range, List.filter_map]
  rfl

theorem find?_eq_of_unique {γ : Type} (l : List γ) (p : γ → Bool) (b : γ) (hb : b ∈ l)
    (h : ∀ x, p x = true ↔ x = b) : l.find? p = some b := by
  cases hf : l.find? p with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd ((h b).mpr rfl) (hf b hb)
  | some c => rw [(h c).mp (List.find?_some hf)]

section Read

variable (i : Instance)

theorem srt_pos_iff (y : ℕ) (e : Entry) (he : (table i)[y]? = some e) :
    e.srt = .pos ↔ oP i ≤ y := by
  have hy : y < (table i).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨e', he', hc⟩ := table_entry i y hy
  rw [he, Option.some.injEq] at he'
  subst he'
  rcases hc with ⟨h1, rfl⟩ | ⟨h1, -, -, hb | hb | hb | hb⟩
  · simp [posEntry, h1]
  all_goals rw [hb.1]; simp; omega

theorem positions_enc : (positions (encPres i)).map Fin.val = List.range' (oP i) (nbits i) := by
  unfold positions
  rw [List.filter_congr (q := fun a : Fin (table i).length => decide (oP i ≤ a.val)) (by
    intro a _
    rw [encPres_pos, Fin.getElem_fin]
    exact decide_eq_decide.mpr (srt_pos_iff i a.val _ (List.getElem?_eq_getElem a.isLt)))]
  change List.map Fin.val (List.filter (fun a : Fin (table i).length => decide (oP i ≤ a.val))
    (List.finRange (table i).length)) = _
  rw [map_val_filter_finRange (table i).length (fun a => decide (oP i ≤ a)), List.range_eq_range']
  have hl := length_table' i
  rw [hl, range'_split, List.filter_append]
  rw [(List.filter_eq_nil_iff).mpr (by intro a ha; simp [List.mem_range'_1] at ha ⊢; omega),
    (List.filter_eq_self).mpr (by intro a ha; simp [List.mem_range'_1] at ha ⊢; omega)]
  simp

theorem numOf_enc (y : Fin (table i).length) (hy : (table i)[y.val].srt ≠ .pos)
    (hnum : (table i)[y.val].num < 2 ^ nbits i) : numOf (encPres i) y = (table i)[y.val].num := by
  unfold numOf
  have hmap : (positions (encPres i)).map (R2 (encPres i) tpBit y) =
      ((positions (encPres i)).map Fin.val).map (fun v => (table i)[y.val].num.testBit (v - oP i)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro p hp
    have hp' : (table i)[p.val].srt = .pos := by
      unfold positions at hp
      simpa [encPres_pos] using (List.mem_filter.mp hp).2
    have hpo := (srt_pos_iff i p.val _ (List.getElem?_eq_getElem p.isLt)).mp hp'
    obtain ⟨e, he, hc⟩ := table_entry i p.val p.isLt
    rw [List.getElem?_eq_getElem p.isLt, Option.some.injEq] at he
    have hnp : (table i)[p.val].num = p.val - oP i := by
      rcases hc with ⟨-, rfl⟩ | ⟨h1, -⟩
      · rw [he]; rfl
      · omega
    simp only [encPres_bit, Fin.getElem_fin, Function.comp_apply]
    rw [hnp]
    simp [hy, hp']
  rw [hmap, positions_enc, List.range'_eq_map_range, List.map_map]
  have : ((fun v => (table i)[y.val].num.testBit (v - oP i)) ∘ fun x => oP i + x) =
      (table i)[y.val].num.testBit := by
    funext k; simp
  rw [this, ofBits_testBit _ _ hnum]

end Read


section Build

variable (i : Instance)

theorem childrenOf_enc (x : Fin (table i).length) :
    (childrenOf (encPres i) x).map Fin.val =
      (List.range (table i).length).filter (fun y => decide (parAt (table i) y = some x.val)) := by
  unfold childrenOf
  rw [List.filter_congr (q := fun y : Fin (table i).length =>
      decide (parAt (table i) y.val = some x.val)) (by
    intro y _
    rw [encPres_child, Fin.getElem_fin]
    simp [parAt])]
  exact map_val_filter_finRange (table i).length
    (fun y => decide (parAt (table i) y = some x.val))

theorem node_entry (y : Fin (table i).length) (hy : (table i)[y.val].srt ≠ .pos) :
    (table i)[y.val].num < 2 ^ nbits i := by
  obtain ⟨e, he, hc⟩ := table_entry i y.val y.isLt
  rw [List.getElem?_eq_getElem y.isLt, Option.some.injEq] at he
  rcases hc with ⟨-, rfl⟩ | ⟨-, h, -⟩
  · rw [he] at hy; simp [posEntry] at hy
  · rw [he]; exact h

theorem plabOf_enc (y : Fin (table i).length) (hy : (table i)[y.val].srt ≠ .pos) (a : PLabel)
    (ha : ((table i)[y.val].knd, (table i)[y.val].num) = pcode a) :
    plabOf (encPres i) y = a := by
  have hn := numOf_enc i y hy (node_entry i y hy)
  unfold plabOf
  simp only [encPres_sym, encPres_nvar, encPres_tvar, encPres_ivar, Fin.getElem_fin, hn]
  cases a <;> simp only [pcode, Prod.mk.injEq] at ha <;> simp [ha.1, ha.2]

variable {β : Type} (lab : Fin (table i).length → β) (s : Srt) (g : β → Option Knd × ℕ)

/-- The labels read off the encoded structure are the encoded labels. -/
def LabOK : Prop := ∀ (y : Fin (table i).length) (a : β), (table i)[y.val].srt = s →
    ((table i)[y.val].knd, (table i)[y.val].num) = g a → lab y = a

/-- The recursion of `build`. -/
def buildF (S : FinPresentation L) {γ : Type} (lab : Fin S.card → γ)
    (rec : Fin S.card → Coding.Budget (OTree γ)) (x : Fin S.card) : Coding.Budget (OTree γ) := do
  let ts ← (childrenOf S x).mapM rec
  pure (.node (lab x) ts)

theorem build_eq (S : FinPresentation L) {γ : Type} (lab : Fin S.card → γ) (x : Fin S.card) :
    build S lab x = Coding.Budget.fix (buildF S lab) x := rfl

theorem build_flatL (k : ℕ) (ih : ∀ (t : OTree β) (o : ℕ) (p : Option ℕ)
      (x : Fin (table i).length) (n : ℕ), x.val = o → Sub (table i) o (flatT s g t o p) →
      n ≤ k → nodes t ≤ n →
      (Coding.Budget.fixAux (buildF (encPres i) lab) k x).raw n = some (t, n - nodes t)) :
    ∀ (cs : List (OTree β)) (o q n : ℕ) (ys : List (Fin (table i).length)),
      ys.map Fin.val = startsL cs o → Sub (table i) o (flatL s g cs o q) → n ≤ k →
      nodesL cs ≤ n →
      (ys.mapM (Coding.Budget.fixAux (buildF (encPres i) lab) k)).raw n = some (cs, n - nodesL cs)
  | [], o, q, n, ys, hys, _, _, _ => by
    simp only [startsL, List.map_eq_nil_iff] at hys
    simp [hys, nodesL]
  | c :: cs, o, q, n, ys, hys, h, hk, hf => by
    rw [flatL] at h
    obtain ⟨h₁, h₂⟩ := sub_append h
    rw [length_flatT] at h₂
    rw [nodesL] at hf ⊢
    cases ys with
    | nil => simp [startsL] at hys
    | cons y ys =>
      simp only [List.map_cons, startsL, List.cons.injEq] at hys
      rw [List.mapM_cons]
      simp only [Coding.Budget.raw_bind, ih c o (some q) y n hys.1 h₁ hk (by omega)]
      rw [build_flatL k ih cs (o + nodes c) q (n - nodes c) ys hys.2 h₂ (by omega) (by omega)]
      simp only [Coding.Budget.raw_pure, Option.some.injEq, Prod.mk.injEq, true_and]
      omega

theorem build_flatT (hlab : LabOK i lab s g) : ∀ (k : ℕ) (t : OTree β) (o : ℕ) (p : Option ℕ)
    (x : Fin (table i).length) (n : ℕ), x.val = o → Sub (table i) o (flatT s g t o p) →
    n ≤ k → nodes t ≤ n →
    (Coding.Budget.fixAux (buildF (encPres i) lab) k x).raw n = some (t, n - nodes t)
  | 0, t, _, _, _, n, _, _, hk, hf => by have := nodes_pos t; omega
  | k + 1, .node a cs, o, p, x, n, hx, h, hk, hf => by
    have hp := nodes_pos (OTree.node a cs)
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hch := childrenOf_enc i x
    rw [hx, filter_children s g (table i) a cs o p h (parOK_table i)] at hch
    rw [flatT] at h
    obtain ⟨h₀, h₁⟩ := sub_cons h
    rw [← hx, List.getElem?_eq_getElem x.isLt, Option.some.injEq] at h₀
    rw [Coding.Budget.raw_fixAux_succ]
    rw [nodes] at hf ⊢
    show (do let ts ← (childrenOf (encPres i) x).mapM (Coding.Budget.fixAux (buildF (encPres i) lab) k)
             pure (OTree.node (lab x) ts) : Coding.Budget _).raw n = _
    rw [Coding.Budget.raw_bind,
      build_flatL i lab s g k (fun t o p x n h1 h2 h3 h4 => build_flatT hlab k t o p x n h1 h2 h3 h4)
        cs (o + 1) o n _ hch h₁ (by omega) (by omega)]
    simp only [Coding.Budget.raw_pure, hlab x a (by rw [h₀]) (by rw [h₀]), Option.some.injEq,
      Prod.mk.injEq, true_and]
    omega

end Build


section RoundTrip

variable (i : Instance)

theorem table_subs :
    Sub (table i) 0 (flatT .body pcode i.body 0 none) ∧
    Sub (table i) (oH i) (flatT .head pcode i.head (oH i) none) ∧
    Sub (table i) (oS i) (flatT .src tcode i.source (oS i) none) ∧
    Sub (table i) (oT i) (flatT .tgt tcode i.target (oT i) none) := by
  have h := sub_self (table i)
  conv at h => arg 3; rw [table]
  obtain ⟨h, -⟩ := sub_append h
  obtain ⟨h, hT⟩ := sub_append h
  obtain ⟨h, hS⟩ := sub_append h
  obtain ⟨hB, hH⟩ := sub_append h
  simp only [List.length_append, length_flatT, zero_add] at hH hS hT
  exact ⟨hB, hH, hS, hT⟩

theorem isRoot_enc (K : L.Relations 1) (s : Srt) (hs : s ≠ .pos)
    (hK : ∀ a : Fin (table i).length, R1 (encPres i) K a = decide ((table i)[a.val].srt = s))
    (x : Fin (table i).length) : isRoot (encPres i) K x = true ↔ x.val = rootIdx i s := by
  unfold isRoot
  rw [hK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  simp only [List.mem_finRange, true_implies, encPres_child, Fin.getElem_fin, Bool.not_eq_true',
    decide_eq_false_iff_not]
  rw [par_none_iff]
  exact root_iff i s hs x.val _ (List.getElem?_eq_getElem x.isLt)

theorem treeOf_enc {β : Type} (K : L.Relations 1) (s : Srt) (hs : s ≠ .pos)
    (hK : ∀ a : Fin (table i).length, R1 (encPres i) K a = decide ((table i)[a.val].srt = s))
    (lab : Fin (table i).length → β) (g : β → Option Knd × ℕ) (hlab : LabOK i lab s g)
    (t : OTree β) (hsub : Sub (table i) (rootIdx i s) (flatT s g t (rootIdx i s) none))
    (dflt : β) : treeOf (encPres i) K lab dflt = t := by
  have hlen := sub_le hsub (by rw [length_flatT]; exact nodes_pos t)
  rw [length_flatT] at hlen
  have hr : rootIdx i s < (table i).length := by have := nodes_pos t; omega
  unfold treeOf
  rw [find?_eq_of_unique _ _ ⟨rootIdx i s, hr⟩ (List.mem_finRange _)
    (fun x => (isRoot_enc i K s hs hK x).trans ⟨fun h => Fin.ext h, fun h => by rw [h]⟩)]
  have hn : nodes t ≤ (encPres i).card := by change _ ≤ (table i).length; omega
  simp only
  rw [build_eq, Coding.Budget.run, Coding.Budget.raw_fix,
    build_flatT i lab s g hlab _ t _ none _ _ rfl hsub le_rfl hn]
  rfl

theorem decode_enc : decodeStd (encPres i) = i := by
  obtain ⟨hB, hH, hS, hT⟩ := table_subs i
  have lp : ∀ s, s ≠ .pos → LabOK i (plabOf (encPres i)) s pcode := by
    intro s hs y a h1 h2
    exact plabOf_enc i y (by rw [h1]; exact hs) a h2
  have lt : ∀ s, s ≠ .pos → LabOK i (numOf (encPres i)) s tcode := by
    intro s hs y a h1 h2
    simp only [tcode, Prod.mk.injEq] at h2
    rw [numOf_enc i y (by rw [h1]; exact hs) (node_entry i y (by rw [h1]; exact hs)), h2.2]
  unfold decodeStd
  rw [treeOf_enc i tpBody .body (by simp) (encPres_body i) _ _ (lp _ (by simp)) i.body hB,
    treeOf_enc i tpHead .head (by simp) (encPres_head i) _ _ (lp _ (by simp)) i.head hH,
    treeOf_enc i tpSrc .src (by simp) (encPres_src i) _ _ (lt _ (by simp)) i.source hS,
    treeOf_enc i tpTgt .tgt (by simp) (encPres_tgt i) _ _ (lt _ (by simp)) i.target hT]

end RoundTrip


/-! ### Faithfulness and decoding -/

theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := by
  intro i
  rw [DecisionProblem.min_holds]
  change _ ↔ _ ∧ Holds (encoding.Univ i)
  rw [holds_iff (encPres i) (fun a b => encPres_lt i a b) (encEquiv i), decode_enc]
  exact ⟨fun h => ⟨enc_wf i, h⟩, fun h => h.2⟩

theorem linB_of_wf (S : FinPresentation L) (h : wellFormed (Fin S.card)) : linB S = true := by
  have h' := ((realize_wfSentence (A := Fin S.card)).mp h).1
  rw [wfOrder] at h'
  revert h'
  wf_simp
  intro ⟨h1, h2, h3⟩
  exact decide_eq_true ⟨fun x => Bool.eq_false_iff.mpr (h1 x), fun x y z hxy hyz => h2 x y z ⟨hxy, hyz⟩,
    fun x y => h3 x y⟩

theorem decode_sound (S : FinPresentation L) (i : Instance) (hi : i ∈ decode S) :
    Problem.IsYes i ↔ problem (Fin S.card) := by
  unfold decode at hi
  split at hi
  · next hlin =>
    rw [Option.mem_def, Option.some.injEq] at hi
    subst hi
    exact (holds_iff (normalize S) (stdOrd_normalize S hlin) (normalizeEquiv S hlin)).symm
  · exact absurd hi (by simp)

theorem decode_total (S : FinPresentation L) (_ : 0 < S.card) (hW : wellFormed (Fin S.card)) :
    (decode S).isSome := by
  unfold decode
  simp [linB_of_wf S hW]

/-- The decoding of well-formed structures. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec := decode
  sound := decode_sound
  total := decode_total

end Spec

/-- Proposition 12: testing whether a tree pattern transformation with interval variables
transforms a tree into a tree is NP-complete (on well-formed structures). -/
def MainStatement : Prop := DescriptiveComplexity.NP.Complete (Spec.wellFormed ⊓ Spec.problem)
