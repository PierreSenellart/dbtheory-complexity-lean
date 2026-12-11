import Problem
import Coding
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.RecursivelyEnumerable
import DescriptiveComplexity.Syntax

/-!
# Effective safety of RA expressions, on finite structures

The decision problem of `Problem.lean` (is an RA expression with external
predicates effectively safe?) as a problem on finite structures of a
relational vocabulary, with a faithful, size-honest encoding of concrete
instances, a first-order well-formedness sentence, a computable decoding, and
the statement of Proposition 18, item 3 (for effective safety) of Guagliardo
et al., *Queries with External Predicates*, ICDT 2025.

## The encoding

An instance is first turned into a finite ordered labelled tree (`instT`): a
`root` node with three children, the database schema (`dbl`, one `num` leaf
per arity), the access schema (`accl`, one `xp` node per external predicate,
itself with the arity as a `num` leaf and a `ptl` list of `pt` access
patterns, each with two `setl` lists of positions in increasing order), and
the expression (one node per operator, with its numbers as `num` leaves or
`numl` lists). Every natural number of the instance is the value of a `num`
leaf.

The encoded structure has universe `Fin (T + B)`, where `T` is the number of
tree nodes and `B` the largest binary length of a value:

* the elements `0, …, T - 1` are the tree nodes, in preorder; each carries
  exactly one label (`Rel.lab l`), and `Rel.par x y` says that `x` is the
  parent of `y`;
* the elements `T, …, T + B - 1` are bit positions (`Rel.pos`); the position
  `T + b` stands for the place value `2 ^ b`, and `Rel.bit y p` says that bit
  `p - T` of the value of node `y` is set: numbers are written in binary;
* `Rel.lt` is the order of `Fin (T + B)`.

The well-formedness sentence `wfSentence` states, in first-order logic, the
shape of these structures: `lt` is a strict linear order, every element is
either a position or a node with exactly one label, nodes come before
positions, bits go from `num` nodes to positions, the last position is used
by some value, parent pointers go from a node to a later node, the root is
the first element and the only node without a parent, every node has at most
one parent, the parent pointers are laid out in preorder (no two parent arcs
cross), and the children of a node have the number, order and labels its own
label prescribes (`spec`), the positions in an access pattern being strictly
increasing.

`problem` holds on a structure when it is isomorphic to the encoding of a
yes-instance.
-/

open FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSimpArgs false

namespace Spec

/-! ## Labelled trees and their preorder layout -/

/-- The labels of the nodes of the tree of an instance. -/
inductive Lbl where
  | root | dbl | accl | xp | ptl | pt | setl | numl | num
  | rel | ext | cnst | union | diff | prod | sel | proj
  deriving DecidableEq, Repr

/-- Finite ordered trees whose nodes carry a label and a natural number (the
value, `0` except at `num` leaves). -/
inductive RTree where
  | node : Lbl → ℕ → List RTree → RTree

namespace RTree

/-- The label of the root. -/
def lab : RTree → Lbl | node l _ _ => l
/-- The value of the root. -/
def val : RTree → ℕ | node _ v _ => v
/-- The children of the root. -/
def kids : RTree → List RTree | node _ _ cs => cs

/-- The number of nodes. -/
def size : RTree → ℕ
  | node _ _ cs => 1 + (cs.map size).sum

/-- Induction on trees, with the children as a list. -/
theorem ind {P : RTree → Prop} (h : ∀ l v cs, (∀ c ∈ cs, P c) → P (node l v cs)) :
    ∀ t, P t
  | node l v cs => h l v cs (fun c _ => ind h c)

/-- A tree has at least one node. -/
theorem size_pos (t : RTree) : 0 < t.size := by cases t; simp [size]

end RTree

open RTree

/-- A node of a tree laid out in preorder: its label, its value, and the
position of its parent (`none` at the root). -/
structure Cell where
  lab : Lbl
  val : ℕ
  par : Option ℕ
  deriving DecidableEq

mutual
/-- `look t o p y` is the node at position `y` when `t` is laid out in preorder
from position `o`, its root having parent `p`; `none` outside the layout. -/
def look : RTree → ℕ → Option ℕ → ℕ → Option Cell
  | .node l v cs, o, p, y => if y = o then some ⟨l, v, p⟩ else lookL cs (o + 1) o y
/-- `lookL cs o q y`: the trees of `cs` laid out one after the other from `o`,
all with parent `q`. -/
def lookL : List RTree → ℕ → ℕ → ℕ → Option Cell
  | [], _, _, _ => none
  | c :: cs, o, q, y => if y < o + c.size then look c o (some q) y else lookL cs (o + c.size) q y
end

/-- Offset of the `k`-th child block, relative to the first child. -/
def offs (cs : List RTree) (k : ℕ) : ℕ := ((cs.take k).map RTree.size).sum

/-- The first child block starts right after the parent. -/
theorem offs_zero (cs : List RTree) : offs cs 0 = 0 := by simp [offs]

/-- Consecutive child blocks. -/
theorem offs_succ (cs : List RTree) (k : ℕ) (hk : k < cs.length) :
    offs cs (k + 1) = offs cs k + cs[k].size := by
  simp only [offs]
  rw [List.map_take, List.map_take, List.sum_take_succ _ _ (by simpa using hk)]
  simp

/-- Child offsets of a list with a head. -/
theorem offs_cons_succ (c : RTree) (cs : List RTree) (k : ℕ) :
    offs (c :: cs) (k + 1) = c.size + offs cs k := by
  simp [offs]

/-- The children occupy the sum of their sizes. -/
theorem offs_length (cs : List RTree) : offs cs cs.length = (cs.map size).sum := by
  simp [offs]

/-- Child offsets are monotone. -/
theorem offs_mono (cs : List RTree) {j k : ℕ} (h : j ≤ k) : offs cs j ≤ offs cs k := by
  induction cs generalizing j k with
  | nil => simp [offs]
  | cons c cs ih =>
    cases j with
    | zero => simp [offs_zero]
    | succ j =>
      cases k with
      | zero => omega
      | succ k => rw [offs_cons_succ, offs_cons_succ]; have := ih (j := j) (k := k) (by omega); omega

/-- Child offsets are bounded by the total size of the children. -/
theorem offs_le_sum (cs : List RTree) (k : ℕ) : offs cs k ≤ (cs.map size).sum := by
  rw [← offs_length]
  rcases le_total k cs.length with h | h
  · exact offs_mono cs h
  · simp [offs, List.take_of_length_le h]

/-- Child offsets are strictly increasing. -/
theorem offs_strict (cs : List RTree) {j k : ℕ} (h : j < k) (hk : k ≤ cs.length) :
    offs cs j < offs cs k := by
  have h1 := offs_succ cs j (by omega)
  have h2 := offs_mono cs (show j + 1 ≤ k by omega)
  have := (cs[j]).size_pos
  omega

/-- The block of child `k` in `lookL`. -/
theorem lookL_block (cs : List RTree) (o q y k : ℕ) (hk : k < cs.length)
    (h1 : o + offs cs k ≤ y) (h2 : y < o + offs cs (k + 1)) :
    lookL cs o q y = look cs[k] (o + offs cs k) (some q) y := by
  induction cs generalizing o k with
  | nil => simp at hk
  | cons c cs ih =>
    cases k with
    | zero =>
      simp only [offs_zero, Nat.add_zero] at h1 h2 ⊢
      have : offs (c :: cs) 1 = c.size := by simp [offs]
      rw [this] at h2
      simp [lookL, h2]
    | succ k =>
      rw [offs_cons_succ] at h1 h2
      have hnot : ¬ y < o + c.size := by omega
      simp only [lookL, hnot, ite_false]
      rw [ih (o + c.size) k (by simpa using hk) (by omega) (by omega)]
      simp [offs_cons_succ, Nat.add_assoc]

/-- Every position of the children range falls in some block. -/
theorem blocks_cover (cs : List RTree) (o y : ℕ) (h1 : o ≤ y) (h2 : y < o + (cs.map size).sum) :
    ∃ k, ∃ _ : k < cs.length, o + offs cs k ≤ y ∧ y < o + offs cs (k + 1) := by
  induction cs generalizing o with
  | nil => simp at h2; omega
  | cons c cs ih =>
    by_cases hy : y < o + c.size
    · exact ⟨0, by simp, by simp [offs_zero]; omega, by simp [offs]; omega⟩
    · simp only [List.map_cons, List.sum_cons] at h2
      obtain ⟨k, hk, hk1, hk2⟩ := ih (o + c.size) (by omega) (by omega)
      refine ⟨k + 1, by simpa using hk, ?_, ?_⟩
      · rw [offs_cons_succ]; omega
      · rw [offs_cons_succ]; omega

/-- The root sits at the start of its layout. -/
theorem look_self (l : Lbl) (v : ℕ) (cs : List RTree) (o : ℕ) (p : Option ℕ) :
    look (.node l v cs) o p o = some ⟨l, v, p⟩ := by
  simp [look]

/-- Inside the block of child `k`, the layout of a node is that of the child. -/
theorem look_child (l : Lbl) (v : ℕ) (cs : List RTree) (o : ℕ) (p : Option ℕ) (y k : ℕ)
    (hk : k < cs.length) (h1 : o + 1 + offs cs k ≤ y) (h2 : y < o + 1 + offs cs (k + 1)) :
    look (.node l v cs) o p y = look cs[k] (o + 1 + offs cs k) (some o) y := by
  have hne : y ≠ o := by omega
  simp only [look, hne, ite_false]
  exact lookL_block cs (o + 1) o y k hk h1 h2

/-- Outside its range, the layout has no cell. -/
theorem look_none : ∀ (t : RTree) (o : ℕ) (p : Option ℕ) (y : ℕ),
    (y < o ∨ o + t.size ≤ y) → look t o p y = none := by
  intro t
  induction t using RTree.ind with
  | h l v cs ih =>
    intro o p y hy
    have hne : y ≠ o := by
      rcases hy with hy | hy
      · omega
      · have := (RTree.node l v cs).size_pos; omega
    simp only [look, hne, ite_false]
    clear hne
    have key : ∀ (ds : List RTree), (∀ c ∈ ds, c ∈ cs) → ∀ o' q, (y < o' ∨ o' + (ds.map size).sum ≤ y) →
        lookL ds o' q y = none := by
      intro ds
      induction ds with
      | nil => intros; simp [lookL]
      | cons d ds ihd =>
        intro hsub o' q hy'
        simp only [List.map_cons, List.sum_cons] at hy'
        by_cases h : y < o' + d.size
        · simp only [lookL, h, ite_true]
          apply ih d (hsub d (by simp))
          omega
        · simp only [lookL, h, ite_false]
          exact ihd (fun c hc => hsub c (by simp [hc])) _ _ (by omega)
    apply key cs (fun c hc => hc) (o + 1) o
    simp only [size] at hy
    omega

/-- The layout of `t` from `o` occupies exactly `[o, o + t.size)`. -/
theorem look_isSome : ∀ (t : RTree) (o : ℕ) (p : Option ℕ) (y : ℕ),
    (look t o p y).isSome ↔ (o ≤ y ∧ y < o + t.size) := by
  intro t
  induction t using RTree.ind with
  | h l v cs ih =>
    intro o p y
    constructor
    · intro h
      by_contra hc
      rw [look_none _ o p y (by omega)] at h
      simp at h
    · rintro ⟨h1, h2⟩
      by_cases hy : y = o
      · subst hy; simp [look_self]
      · simp only [size] at h2
        obtain ⟨k, hk, hk1, hk2⟩ := blocks_cover cs (o + 1) y (by omega) (by omega)
        rw [look_child l v cs o p y k hk hk1 hk2]
        rw [ih _ (List.getElem_mem hk)]
        have := offs_succ cs k hk
        omega

/-- Parent pointers inside a block. -/
theorem look_par : ∀ (t : RTree) (o : ℕ) (p : Option ℕ) (y : ℕ) (c : Cell),
    look t o p y = some c →
      (y = o ∧ c.par = p) ∨ (o < y ∧ ∃ a, c.par = some a ∧ o ≤ a ∧ a < y) := by
  intro t
  induction t using RTree.ind with
  | h l v cs ih =>
    intro o p y c hc
    by_cases hy : y = o
    · subst hy; rw [look_self] at hc; cases hc; simp
    · have hs := (look_isSome _ o p y).1 (by rw [hc]; rfl)
      simp only [size] at hs
      obtain ⟨k, hk, hk1, hk2⟩ := blocks_cover cs (o + 1) y (by omega) (by omega)
      rw [look_child l v cs o p y k hk hk1 hk2] at hc
      right
      refine ⟨by omega, ?_⟩
      rcases ih _ (List.getElem_mem hk) _ _ _ _ hc with ⟨h1, h2⟩ | ⟨h1, a, h2, h3, h4⟩
      · exact ⟨o, h2, le_rfl, by omega⟩
      · exact ⟨a, h2, by omega, h4⟩


/-- `At t o p s x q`: in the layout of `t` at offset `o` with parent `p`, the
subtree `s` sits at offset `x` with parent `q`. -/
inductive At : RTree → ℕ → Option ℕ → RTree → ℕ → Option ℕ → Prop
  | self (t : RTree) (o : ℕ) (p : Option ℕ) : At t o p t o p
  | child {l : Lbl} {v : ℕ} {cs : List RTree} {o : ℕ} {p : Option ℕ} {s : RTree} {x : ℕ}
      {q : Option ℕ} (k : ℕ) (hk : k < cs.length) :
      At cs[k] (o + 1 + offs cs k) (some o) s x q → At (.node l v cs) o p s x q

/-- A subtree lies inside the layout, and its parent before it. -/
theorem At.bounds {t : RTree} {o : ℕ} {p : Option ℕ} {s : RTree} {x : ℕ} {q : Option ℕ}
    (h : At t o p s x q) :
    o ≤ x ∧ x + s.size ≤ o + t.size ∧ (q = p ∨ ∃ a, q = some a ∧ o ≤ a ∧ a < x) := by
  induction h with
  | self => simp
  | @child l v cs o p s x q k hk _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have e1 := offs_succ cs k hk
    have e2 := offs_le_sum cs (k + 1)
    refine ⟨by omega, by simp only [size]; omega, Or.inr ?_⟩
    rcases h3 with h3 | ⟨a, ha, ha1, ha2⟩
    · exact ⟨o, h3, le_rfl, by omega⟩
    · exact ⟨a, ha, by omega, ha2⟩

/-- Subtrees of subtrees are subtrees. -/
theorem At.trans {t : RTree} {o : ℕ} {p : Option ℕ} {s : RTree} {x : ℕ} {q : Option ℕ}
    (h : At t o p s x q) {s' : RTree} {x' : ℕ} {q' : Option ℕ} (h' : At s x q s' x' q') :
    At t o p s' x' q' := by
  induction h with
  | self => exact h'
  | child k hk _ ih => exact At.child k hk (ih h')

/-- Inside its block, a subtree is laid out as on its own. -/
theorem At.look_eq {t : RTree} {o : ℕ} {p : Option ℕ} {s : RTree} {x : ℕ} {q : Option ℕ}
    (h : At t o p s x q) (y : ℕ) (hy1 : x ≤ y) (hy2 : y < x + s.size) :
    look t o p y = look s x q y := by
  induction h with
  | self => rfl
  | @child l v cs o p s x q k hk hat ih =>
    obtain ⟨h1, h2, _⟩ := hat.bounds
    have e1 := offs_succ cs k hk
    rw [look_child l v cs o p y k hk (by omega) (by omega)]
    exact ih hy1 hy2

/-- The node at the position of a subtree. -/
theorem At.look_at {t : RTree} {o : ℕ} {p : Option ℕ} {s : RTree} {x : ℕ} {q : Option ℕ}
    (h : At t o p s x q) : look t o p x = some ⟨s.lab, s.val, q⟩ := by
  rw [h.look_eq x le_rfl (by have := s.size_pos; omega)]
  cases s; simp [look_self, RTree.lab, RTree.val]

/-- The children of a subtree are subtrees. -/
theorem At.kid {t : RTree} {o : ℕ} {p : Option ℕ} {l : Lbl} {v : ℕ} {cs : List RTree} {x : ℕ}
    {q : Option ℕ} (h : At t o p (.node l v cs) x q) (k : ℕ) (hk : k < cs.length) :
    At t o p cs[k] (x + 1 + offs cs k) (some x) :=
  h.trans (At.child k hk (At.self _ _ _))

/-- Every position of the layout is the position of a subtree. -/
theorem At.cover : ∀ (t : RTree) (o : ℕ) (p : Option ℕ) (y : ℕ), o ≤ y → y < o + t.size →
    ∃ s q, At t o p s y q := by
  intro t
  induction t using RTree.ind with
  | h l v cs ih =>
    intro o p y h1 h2
    by_cases hy : y = o
    · subst hy; exact ⟨_, _, At.self _ _ _⟩
    · simp only [size] at h2
      obtain ⟨k, hk, hk1, hk2⟩ := blocks_cover cs (o + 1) y (by omega) (by omega)
      have e1 := offs_succ cs k hk
      obtain ⟨s, q, hs⟩ := ih _ (List.getElem_mem hk) (o + 1 + offs cs k) (some o) y
        (by omega) (by omega)
      exact ⟨s, q, At.child k hk hs⟩

/-- Parents outside the root of the layout. -/
def ParOut (o : ℕ) (p : Option ℕ) : Prop := ∀ a, p = some a → a < o

/-- No cell outside a block points into it. -/
theorem At.par_into {t : RTree} {o : ℕ} {p : Option ℕ} {s : RTree} {x : ℕ} {q : Option ℕ}
    (h : At t o p s x q) (hp : ParOut o p) (y : ℕ) (c : Cell) (hc : look t o p y = some c)
    (a : ℕ) (ha : c.par = some a) (ha1 : x ≤ a) (ha2 : a < x + s.size) :
    x < y ∧ y < x + s.size := by
  induction h with
  | self t o p =>
    rcases look_par t o p y c hc with ⟨h1, h2⟩ | ⟨h1, b, hb, hb1, hb2⟩
    · rw [h2] at ha; exact absurd ha1 (by have := hp a ha; omega)
    · have := (look_isSome t o p y).1 (by rw [hc]; rfl)
      rw [hb] at ha; cases ha; omega
  | @child l v cs o p s x q k hk hat ih =>
    obtain ⟨b1, b2, _⟩ := hat.bounds
    have e1 := offs_succ cs k hk
    have hsz := (look_isSome _ o p y).1 (by rw [hc]; rfl)
    simp only [size] at hsz
    by_cases hy : y = o
    · subst hy
      rw [look_self] at hc; cases hc
      have := hp a ha; omega
    · obtain ⟨j, hj, hj1, hj2⟩ := blocks_cover cs (o + 1) y (by omega) (by omega)
      rw [look_child l v cs o p y j hj hj1 hj2] at hc
      by_cases hjk : j = k
      · subst hjk
        exact ih (fun b hb => by cases hb; omega) hc ha1 ha2
      · exfalso
        have e2 := offs_succ cs j hj
        rcases look_par _ _ _ y c hc with ⟨h1, h2⟩ | ⟨h1, b, hb, hb1, hb2⟩
        · rw [h2] at ha; cases ha; omega
        · rw [hb] at ha; cases ha
          rcases Nat.lt_or_gt_of_ne hjk with hlt | hlt
          · have := offs_mono cs (show j + 1 ≤ k by omega); omega
          · have := offs_mono cs (show k + 1 ≤ j by omega); omega

/-- The children of a node: the cells pointing to it are exactly the roots of
its child blocks. -/
theorem At.children {t : RTree} {o : ℕ} {p : Option ℕ} {l : Lbl} {v : ℕ} {cs : List RTree}
    {x : ℕ} {q : Option ℕ} (h : At t o p (.node l v cs) x q) (hp : ParOut o p) (y : ℕ) :
    (∃ c, look t o p y = some c ∧ c.par = some x) ↔
      ∃ k, ∃ _ : k < cs.length, y = x + 1 + offs cs k := by
  constructor
  · rintro ⟨c, hc, hpar⟩
    obtain ⟨hy1, hy2⟩ := h.par_into hp y c hc x hpar le_rfl
      (by have := (RTree.node l v cs).size_pos; omega)
    rw [h.look_eq y (by omega) hy2] at hc
    simp only [size] at hy2
    obtain ⟨k, hk, hk1, hk2⟩ := blocks_cover cs (x + 1) y (by omega) (by omega)
    rw [look_child l v cs x q y k hk hk1 hk2] at hc
    refine ⟨k, hk, ?_⟩
    rcases look_par _ _ _ y c hc with ⟨h1, _⟩ | ⟨_, b, hb, hb1, _⟩
    · exact h1
    · rw [hb] at hpar; cases hpar; omega
  · rintro ⟨k, hk, rfl⟩
    exact ⟨_, (h.kid k hk).look_at, rfl⟩


/-! ## Computations on a budget -/

open Coding

/-- A list of computations, run one after the other, each within what is left
of the budget. -/
theorem mapM_raw {α β : Type} (f : α → Budget β) : ∀ (l : List α) (ys : List β) (cs : List ℕ)
    (b : ℕ) (hy : ys.length = l.length) (hc : cs.length = l.length),
    (∀ i (hi : i < l.length) b', cs[i]'(by omega) ≤ b' →
      (f l[i]).raw b' = some (ys[i]'(by omega), b' - cs[i]'(by omega))) →
    cs.sum ≤ b → (l.mapM f).raw b = some (ys, b - cs.sum)
  | [], [], [], b, _, _, _, _ => by simp [List.mapM_nil]
  | a :: l, y :: ys, c :: cs, b, hy, hc, h, hb => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hy hc
    simp only [List.sum_cons] at hb
    have h0 := h 0 (by simp) b (by simp; omega)
    simp only [List.getElem_cons_zero] at h0
    have ih := mapM_raw f l ys cs (b - c) hy hc
      (fun i hi b' hb' => by
        have := h (i + 1) (by simp; omega) b' (by simpa using hb')
        simpa only [List.getElem_cons_succ] using this)
      (by omega)
    rw [List.mapM_cons]
    simp only [Budget.raw_bind, h0, ih, Budget.raw_pure, List.sum_cons]
    congr 2
    omega

/-! ## Rebuilding a tree from parent pointers -/

/-- One step of the rebuilding of a tree from a table of cells: the node at
position `a`, whose children are the positions whose parent is `a`. -/
def rebuildF (cl : ℕ → Option Cell) (T : ℕ) (rec : ℕ → Budget RTree) (a : ℕ) : Budget RTree := do
  let c ← Budget.ofOption (cl a)
  let ks ← List.mapM rec ((List.range T).filter (fun y => decide ((cl y).bind Cell.par = some a)))
  pure (.node c.lab c.val ks)

/-- Rebuild a tree from a table of cells, reading children off parent
pointers, on a budget: one unit per node. -/
def rebuildB (cl : ℕ → Option Cell) (T : ℕ) : ℕ → Budget RTree := Budget.fix (rebuildF cl T)

/-- The positions of the children are increasing. -/
theorem offs_pairwise (cs : List RTree) (x : ℕ) :
    ((List.range cs.length).map (fun k => x + 1 + offs cs k)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
  intro a b ha hb hab
  have := offs_strict cs hab (by simpa using List.mem_range.1 hb |>.le)
  omega

/-- The positions pointing to a node, in increasing order, are the positions
of its children. -/
theorem children_list {t : RTree} {l : Lbl} {v : ℕ} {cs : List RTree} {x : ℕ} {q : Option ℕ}
    (h : At t 0 none (.node l v cs) x q) :
    (List.range t.size).filter (fun y => decide ((look t 0 none y).bind Cell.par = some x)) =
      (List.range cs.length).map (fun k => x + 1 + offs cs k) := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
    (List.Pairwise.filter _ List.pairwise_lt_range) (offs_pairwise cs x)
  · intro y
    have hch := h.children (fun a ha => by cases ha) y
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨_, hb⟩
      obtain ⟨c, hc, hpc⟩ := Option.bind_eq_some_iff.1 hb
      obtain ⟨k, hk, rfl⟩ := hch.1 ⟨c, hc, hpc⟩
      exact ⟨k, hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨c, hc, hpc⟩ := hch.2 ⟨k, hk, rfl⟩
      have := (look_isSome t 0 none _).1 (by rw [hc]; rfl)
      exact ⟨by omega, Option.bind_eq_some_iff.2 ⟨c, hc, hpc⟩⟩

/-- Rebuilding at the position of a subtree gives back the subtree, and spends
one unit of the budget per node. -/
theorem rebuild_at (t : RTree) : ∀ (s : RTree) (x : ℕ) (q : Option ℕ) (k b : ℕ),
    At t 0 none s x q → s.size ≤ k → s.size ≤ b →
    (Budget.fixAux (rebuildF (look t 0 none) t.size) k x).raw b = some (s, b - s.size) := by
  intro s
  induction s using RTree.ind with
  | h l v cs ih =>
    intro x q k b h hk hb
    have hs : (RTree.node l v cs).size = 1 + (cs.map size).sum := by simp [size]
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [Budget.raw_fixAux_succ]
    simp only [rebuildF, Budget.raw_bind, h.look_at, Budget.raw_ofOption_some]
    rw [children_list h]
    have hm := mapM_raw (Budget.fixAux (rebuildF (look t 0 none) t.size) k)
      ((List.range cs.length).map (fun k => x + 1 + offs cs k)) cs (cs.map size) b
      (by simp) (by simp)
      (fun i hi b' hb' => by
        simp only [List.length_map, List.length_range] at hi
        simp only [List.getElem_map, List.getElem_range] at hb' ⊢
        have : cs[i].size ≤ (cs.map size).sum :=
          List.le_sum_of_mem (List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩)
        exact ih _ (List.getElem_mem hi) _ _ _ _ (h.kid i hi) (by omega) hb')
      (by omega)
    simp only [hm, Budget.raw_pure, RTree.lab, RTree.val]
    congr 2
    omega

/-- Rebuilding a laid-out tree gives back the tree. -/
theorem rebuild_self (t : RTree) :
    Budget.run (rebuildB (look t 0 none) t.size 0) t.size = some t := by
  unfold rebuildB Budget.run
  rw [Budget.raw_fix, rebuild_at t t 0 none _ _ (At.self _ _ _) le_rfl le_rfl]
  rfl


/-! ## Instances as trees -/

open Problem

/-- A number, as a `num` leaf. -/
def numT (n : ℕ) : RTree := .node .num n []

/-- A list of numbers, as a node labelled `l` with one `num` leaf per entry. -/
def numsT (l : Lbl) (ns : List ℕ) : RTree := .node l 0 (ns.map numT)

/-- An access pattern `I⇝O`: a `pt` node with the positions of `I` and of `O`
as two `setl` lists, in increasing order. -/
def patT (p : AccessPattern) : RTree :=
  .node .pt 0 [numsT .setl (p.inp.sort (· ≤ ·)), numsT .setl (p.out.sort (· ≤ ·))]

/-- The declaration of an external predicate: an `xp` node with its arity and
the `ptl` list of its access patterns. -/
def xpT (p : ExtPred) : RTree :=
  .node .xp 0 [numT p.arity, .node .ptl 0 (p.patterns.map patT)]

/-- An expression: one node per operator, with its numbers as `num` leaves and
its lists of numbers as `numl` nodes. -/
def exprT : Expr → RTree
  | .rel r => .node .rel 0 [numT r]
  | .ext l => .node .ext 0 [numT l]
  | .const a => .node .cnst 0 [numsT .numl a]
  | .union e f => .node .union 0 [exprT e, exprT f]
  | .diff e f => .node .diff 0 [exprT e, exprT f]
  | .prod e f => .node .prod 0 [exprT e, exprT f]
  | .sel i j e => .node .sel 0 [numT i, numT j, exprT e]
  | .proj s e => .node .proj 0 [numsT .numl s, exprT e]

/-- The tree of an instance: a `root` node with the database schema (`dbl`),
the access schema (`accl`) and the expression. -/
def instT (x : Instance) : RTree :=
  .node .root 0 [numsT .dbl x.dbSchema, .node .accl 0 (x.accSchema.map xpT), exprT x.expr]

/-- Read a list of numbers. -/
def ofNums (t : RTree) : List ℕ := t.kids.map RTree.val

/-- Read an access pattern. -/
def ofPat (t : RTree) : AccessPattern :=
  match t.kids with
  | [a, b] => ⟨(ofNums a).toFinset, (ofNums b).toFinset⟩
  | _ => ⟨∅, ∅⟩

/-- Read the declaration of an external predicate. -/
def ofXp (t : RTree) : ExtPred :=
  match t.kids with
  | [a, b] => ⟨a.val, b.kids.map ofPat⟩
  | _ => ⟨0, []⟩

/-- One step of reading an expression. -/
def ofExprF (rec : RTree → Budget Expr) : RTree → Budget Expr
  | .node .rel _ [a] => pure (.rel a.val)
  | .node .ext _ [a] => pure (.ext a.val)
  | .node .cnst _ [a] => pure (.const (ofNums a))
  | .node .union _ [a, b] => do let x ← rec a; let y ← rec b; pure (.union x y)
  | .node .diff _ [a, b] => do let x ← rec a; let y ← rec b; pure (.diff x y)
  | .node .prod _ [a, b] => do let x ← rec a; let y ← rec b; pure (.prod x y)
  | .node .sel _ [a, b, c] => do let z ← rec c; pure (.sel a.val b.val z)
  | .node .proj _ [a, b] => do let z ← rec b; pure (.proj (ofNums a) z)
  | _ => pure (.rel 0)

/-- Read an expression, on a budget: one unit per operator. -/
def ofExprB : RTree → Budget Expr := Budget.fix ofExprF

/-- A fixed no-instance: the predicate `R₀` of an empty database schema. -/
def junk : Instance := ⟨[], [], .rel 0⟩

/-- Read an instance, with the budget `n` for its expression. -/
def ofInstB (n : ℕ) (t : RTree) : Option Instance :=
  match t.kids with
  | [a, b, c] => (Budget.run (ofExprB c) n).map fun e => ⟨ofNums a, b.kids.map ofXp, e⟩
  | _ => none

/-- Reading inverts the tree of a list of numbers. -/
theorem ofNums_numsT (l : Lbl) (ns : List ℕ) : ofNums (numsT l ns) = ns := by
  simp [ofNums, numsT, RTree.kids, Function.comp_def, numT, RTree.val]

/-- Reading inverts the tree of an access pattern. -/
theorem ofPat_patT (p : AccessPattern) : ofPat (patT p) = p := by
  simp [ofPat, patT, RTree.kids, ofNums_numsT, Finset.sort_toFinset]

/-- Reading inverts the tree of an external predicate. -/
theorem ofXp_xpT (p : ExtPred) : ofXp (xpT p) = p := by
  simp [ofXp, xpT, RTree.kids, Function.comp_def, ofPat_patT, numT, RTree.val]

/-- The number of operators of an expression. -/
def opCount : Expr → ℕ
  | .union e f => 1 + opCount e + opCount f
  | .diff e f => 1 + opCount e + opCount f
  | .prod e f => 1 + opCount e + opCount f
  | .sel _ _ e => 1 + opCount e
  | .proj _ e => 1 + opCount e
  | _ => 1

/-- An expression has at most as many operators as its tree has nodes. -/
theorem opCount_le (e : Expr) : opCount e ≤ (exprT e).size := by
  induction e <;> simp [opCount, exprT, RTree.size] <;> omega

/-- Reading inverts the tree of an expression, and spends one unit of the
budget per operator. -/
theorem ofExpr_exprT (e : Expr) : ∀ k b, opCount e ≤ k → opCount e ≤ b →
    (Budget.fixAux ofExprF k (exprT e)).raw b = some (e, b - opCount e) := by
  induction e with
  | union e f ihe ihf | diff e f ihe ihf | prod e f ihe ihf =>
    intro k b hk hb
    simp only [opCount] at hk hb
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [Budget.raw_fixAux_succ]
    simp only [exprT, ofExprF, Budget.raw_bind, ihe k b (by omega) (by omega),
      ihf k (b - opCount e) (by omega) (by omega), Budget.raw_pure, opCount]
    congr 2; omega
  | sel i j e ih | proj s e ih =>
    intro k b hk hb
    simp only [opCount] at hk hb
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [Budget.raw_fixAux_succ]
    simp only [exprT, ofExprF, Budget.raw_bind, ih k b (by omega) (by omega), Budget.raw_pure,
      opCount, numT, RTree.val, ofNums_numsT]
    congr 2; omega
  | rel r | ext r | const a =>
    intro k b hk hb
    simp only [opCount] at hk hb
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [Budget.raw_fixAux_succ]
    simp [exprT, ofExprF, opCount, numT, RTree.val, ofNums_numsT]

/-- Reading inverts the tree of an instance, with a budget at least the number
of its nodes. -/
theorem ofInst_instT (x : Instance) (n : ℕ) (hn : (instT x).size ≤ n) :
    ofInstB n (instT x) = some x := by
  have h1 := opCount_le x.expr
  have h2 : (exprT x.expr).size ≤ (instT x).size := by simp [instT, RTree.size]; omega
  simp only [ofInstB, instT, RTree.kids, ofExprB, Budget.run, Budget.raw_fix]
  rw [ofExpr_exprT x.expr n n (by omega) (by omega)]
  simp [ofNums_numsT, Function.comp_def, ofXp_xpT]

/-! ## Sizes -/

namespace RTree

/-- The largest binary length (`Nat.size`) of a value of the tree. -/
def mb : RTree → ℕ
  | node _ v cs => max (Nat.size v) ((cs.map mb).foldr max 0)

/-- The weight of a tree: the binary lengths `bitLen` of all its values. -/
def wt : RTree → ℕ
  | node _ v cs => bitLen v + (cs.map wt).sum

end RTree

/-- A maximum is at most a sum of larger terms. -/
theorem foldr_max_le_sum {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).foldr max 0 ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    omega

/-- Every term is at most the maximum. -/
theorem le_foldr_max {α : Type} (l : List α) (f : α → ℕ) (a : α) (ha : a ∈ l) :
    f a ≤ (l.map f).foldr max 0 := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · exact le_max_left _ _
    · exact le_trans (ih ha) (le_max_right _ _)

/-- Sums are monotone. -/
theorem sum_le_sum_of_le {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

/-- `bitLen` is positive. -/
theorem bitLen_pos (n : ℕ) : 1 ≤ bitLen n := le_max_left _ _

/-- `Nat.size` is at most `bitLen`. -/
theorem size_le_bitLen (n : ℕ) : Nat.size n ≤ bitLen n := le_max_right _ _

namespace RTree

/-- The number of nodes is at most the weight. -/
theorem size_le_wt : ∀ t : RTree, t.size ≤ t.wt := by
  intro t
  induction t using RTree.ind with
  | h l v cs ih =>
    simp only [size, wt]
    have := sum_le_sum_of_le cs size wt ih
    have := bitLen_pos v
    omega

/-- The largest binary length is at most the weight. -/
theorem mb_le_wt : ∀ t : RTree, t.mb ≤ t.wt := by
  intro t
  induction t using RTree.ind with
  | h l v cs ih =>
    simp only [mb, wt]
    have := foldr_max_le_sum cs mb wt ih
    have := size_le_bitLen v
    omega

/-- The largest binary length of a child is at most that of its parent. -/
theorem mb_kid (l : Lbl) (v : ℕ) (cs : List RTree) (c : RTree) (hc : c ∈ cs) :
    c.mb ≤ (node l v cs).mb := by
  simp only [mb]
  exact le_trans (le_foldr_max cs mb c hc) (le_max_right _ _)

/-- The weight is at most the number of nodes times the largest `bitLen`. -/
theorem wt_le : ∀ t : RTree, t.wt ≤ t.size * (t.mb + 1) := by
  intro t
  induction t using RTree.ind with
  | h l v cs ih =>
    have h1 : bitLen v ≤ (node l v cs).mb + 1 := by
      simp only [mb, bitLen]
      have := le_max_left (Nat.size v) ((cs.map mb).foldr max 0)
      omega
    have h2 : (cs.map wt).sum ≤ (cs.map (fun c => c.size * ((node l v cs).mb + 1))).sum :=
      sum_le_sum_of_le cs _ _ (fun c hc => le_trans (ih c hc)
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (mb_kid l v cs c hc) 1)))
    rw [List.sum_map_mul_right] at h2
    simp only [wt, size] at h1 h2 ⊢
    nlinarith

end RTree

open RTree

/-- `bitLen 0 = 1`. -/
theorem bitLen_zero : bitLen 0 = 1 := rfl

/-- Weight of a number. -/
theorem wt_numT (n : ℕ) : (numT n).wt = bitLen n := by simp [numT, wt]

/-- Weight of a list of numbers. -/
theorem wt_numsT (l : Lbl) (ns : List ℕ) : (numsT l ns).wt = 1 + (ns.map bitLen).sum := by
  simp [numsT, wt, Function.comp_def, wt_numT, bitLen_zero]

/-- Summing over the sorted list of a finite set. -/
theorem sort_sum (s : Finset ℕ) : ((s.sort (· ≤ ·)).map bitLen).sum = s.sum bitLen := by
  rw [(Finset.sort_perm_toList s (· ≤ ·)).map bitLen |>.sum_eq]
  exact Finset.sum_map_toList s bitLen

/-- Weight of an access pattern. -/
theorem wt_patT (p : AccessPattern) : (patT p).wt = 2 + p.size := by
  simp only [patT, wt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, wt_numsT,
    sort_sum, AccessPattern.size, bitLen_zero]
  omega

/-- Summing `2 + f`. -/
theorem sum_map_two_add {α : Type} (l : List α) (f : α → ℕ) :
    (l.map (fun a => 2 + f a)).sum = 2 * l.length + (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

/-- The weight of an external predicate is linear in its size. -/
theorem wt_xpT_le (p : ExtPred) : p.size ≤ (xpT p).wt ∧ (xpT p).wt ≤ 3 * p.size := by
  have hs : ((p.patterns.map patT).map wt).sum = 2 * p.patterns.length +
      (p.patterns.map AccessPattern.size).sum := by
    simp only [List.map_map, Function.comp_def, wt_patT]
    exact sum_map_two_add _ _
  have hl : p.patterns.length ≤ (p.patterns.map AccessPattern.size).sum := by
    have := sum_le_sum_of_le p.patterns (fun _ => 1) AccessPattern.size
      (fun a _ => by simp only [AccessPattern.size]; omega)
    simpa using this
  have hb := bitLen_pos p.arity
  simp only [xpT, wt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, wt_numT,
    ExtPred.size, bitLen_zero] at hs ⊢
  constructor <;> omega

/-- The weight of an expression is linear in its size. -/
theorem wt_exprT_le (e : Expr) : e.size ≤ (exprT e).wt ∧ (exprT e).wt ≤ 2 * e.size := by
  induction e with
  | rel r => have := bitLen_pos r; simp [exprT, wt, numT, Expr.size, bitLen_zero]
  | ext l => have := bitLen_pos l; simp [exprT, wt, numT, Expr.size, bitLen_zero]
  | const a =>
    have := wt_numsT .numl a
    simp only [exprT, wt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Expr.size, bitLen_zero] at this ⊢
    omega
  | union e f he hf => simp only [exprT, wt, Expr.size, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, bitLen_zero] at *; omega
  | diff e f he hf => simp only [exprT, wt, Expr.size, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, bitLen_zero] at *; omega
  | prod e f he hf => simp only [exprT, wt, Expr.size, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, bitLen_zero] at *; omega
  | sel i j e he =>
    have := wt_numT i
    have := wt_numT j
    have := bitLen_pos i
    have := bitLen_pos j
    simp only [exprT, wt, Expr.size, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, bitLen_zero] at *
    omega
  | proj s e he =>
    have := wt_numsT .numl s
    simp only [exprT, wt, Expr.size, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, bitLen_zero] at *
    omega

/-- The weight of an instance is linear in its size. -/
theorem wt_instT_le (x : Instance) : Problem.size x ≤ (instT x).wt ∧
    (instT x).wt ≤ 3 * Problem.size x + 3 := by
  have h1 := wt_numsT .dbl x.dbSchema
  have h2 := wt_exprT_le x.expr
  have h3 : (x.accSchema.map ExtPred.size).sum ≤ ((x.accSchema.map xpT).map wt).sum ∧
      ((x.accSchema.map xpT).map wt).sum ≤ 3 * (x.accSchema.map ExtPred.size).sum := by
    rw [List.map_map, ← List.sum_map_mul_left]
    exact ⟨sum_le_sum_of_le _ _ _ (fun p _ => (wt_xpT_le p).1),
      sum_le_sum_of_le _ _ _ (fun p _ => (wt_xpT_le p).2)⟩
  simp only [instT, wt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Problem.size, bitLen_zero] at h1 h3 ⊢
  constructor <;> omega


/-! ## Vocabulary and encoding -/

/-- All labels. -/
def Lbl.all : List Lbl :=
  [.root, .dbl, .accl, .xp, .ptl, .pt, .setl, .numl, .num,
   .rel, .ext, .cnst, .union, .diff, .prod, .sel, .proj]

/-- Every label is listed. -/
theorem Lbl.mem_all (l : Lbl) : l ∈ Lbl.all := by cases l <;> decide

/-- Labels form a finite type. -/
instance : Fintype Lbl := ⟨⟨Lbl.all, by decide⟩, Lbl.mem_all⟩

/-- The relation symbols: a unary symbol per label, `pos` for bit positions,
the order `lt`, the bits `bit`, and the parent relation `par`. -/
inductive Rel : ℕ → Type where
  | lab : Lbl → Rel 1
  | pos : Rel 1
  | lt : Rel 2
  | bit : Rel 2
  | par : Rel 2

/-- The vocabulary of encoded instances. -/
def L : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

/-- The vocabulary has no function symbols. -/
instance : L.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The number of nodes of the tree of an instance. -/
def T (x : Instance) : ℕ := (instT x).size
/-- The number of bit positions of an encoded instance. -/
def B (x : Instance) : ℕ := (instT x).mb
/-- The number of elements of an encoded instance. -/
def N (x : Instance) : ℕ := T x + B x
/-- The node at position `y` of the tree of an instance laid out in preorder. -/
def cellOf (x : Instance) (y : ℕ) : Option Cell := look (instT x) 0 none y

/-- The relations of the encoded structure of an instance. -/
def encRel (x : Instance) : ∀ {k}, Rel k → (Fin k → Fin (N x)) → Bool
  | _, .lab l, v => ((cellOf x (v 0)).map (fun c => decide (c.lab = l))).getD false
  | _, .pos, v => decide (T x ≤ (v 0 : ℕ))
  | _, .lt, v => decide ((v 0 : ℕ) < v 1)
  | _, .bit, v => decide (T x ≤ (v 1 : ℕ)) &&
      ((cellOf x (v 0)).map (fun c => c.val.testBit (v 1 - T x))).getD false
  | _, .par, v => ((cellOf x (v 1)).map (fun c => decide (c.par = some (v 0 : ℕ)))).getD false

/-- No padding. -/
theorem N_le (x : Instance) : N x ≤ 6 * (Problem.size x + 1) := by
  have := (instT x).size_le_wt
  have := (instT x).mb_le_wt
  have := (wt_instT_le x).2
  simp only [N, T, B]
  omega

/-- No compression. -/
theorem size_le_N (x : Instance) : Problem.size x ≤ (N x + 1) ^ 2 := by
  have h1 := (wt_instT_le x).1
  have h2 := (instT x).wt_le
  have h3 : (instT x).size * ((instT x).mb + 1) ≤ (N x + 1) ^ 2 := by
    simp only [N, T, B]; nlinarith
  omega

/-- The encoding of instances. Universe `Fin (T + B)`: the nodes of the tree of
the instance in preorder, then the bit positions. -/
def encoding : Encoding L Instance where
  size := Problem.size
  Univ x := Fin (N x)
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool x {_} R := encRel x R
  card_le := Encoding.linear_bound (c := 6) fun x => by
    simpa [Nat.card_eq_fintype_card] using N_le x
  le_card := ⟨1, 2, fun x => by simpa [Nat.card_eq_fintype_card] using size_le_N x⟩

/-- The size of the encoding is the size of `Problem.lean`. -/
theorem encoding_size : encoding.size = Problem.size := rfl

/-! ## Decoding -/

section Read

variable {n : ℕ} (rel : ∀ {k}, L.Relations k → (Fin k → Fin n) → Bool)

/-- A unary relation of a presentation, at a natural number (`false` outside). -/
def rel1 (R : Rel 1) (a : ℕ) : Bool := if h : a < n then rel R ![⟨a, h⟩] else false

/-- A binary relation of a presentation, at natural numbers (`false` outside). -/
def rel2 (R : Rel 2) (a b : ℕ) : Bool :=
  if h : a < n ∧ b < n then rel R ![⟨a, h.1⟩, ⟨b, h.2⟩] else false

/-- The number of elements that are not bit positions. -/
def tokCount : ℕ := ((List.range n).filter (fun a => !rel1 rel .pos a)).length

/-- The label of a node. -/
def readLab (a : ℕ) : Lbl := (Lbl.all.find? (fun l => rel1 rel (.lab l) a)).getD .root

/-- The number with the bits `f 0, …, f (m - 1)`, least significant first. -/
def binVal (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | m + 1 => (f 0).toNat + 2 * binVal (fun b => f (b + 1)) m

/-- The value of a node, read in binary off the bit positions. -/
def readVal (a : ℕ) : ℕ := binVal (fun b => rel2 rel .bit a (tokCount rel + b)) (n - tokCount rel)

/-- The parent of a node. -/
def readPar (a : ℕ) : Option ℕ :=
  (List.range n).find? (fun b => decide (b < a) && rel2 rel .par b a)

/-- The node at a position. -/
def readCell (a : ℕ) : Option Cell :=
  if a < tokCount rel then some ⟨readLab rel a, readVal rel a, readPar rel a⟩ else none

/-- Read an instance off a presentation whose order is that of `Fin n`: rebuild
the tree from the parent pointers, with a budget of one unit per node, then
read the instance off the tree, with a budget of one unit per node for its
expression (`none` when a budget does not suffice). -/
def rawDecode : Option Instance :=
  (Budget.run (rebuildB (readCell rel) (tokCount rel) 0) (tokCount rel)).bind
    (ofInstB (tokCount rel))

end Read

/-- Binary reading inverts `testBit`. -/
theorem binVal_testBit : ∀ (m v : ℕ), v < 2 ^ m → binVal (fun b => v.testBit b) m = v := by
  intro m
  induction m with
  | zero => intro v hv; simp at hv; simp [binVal, hv]
  | succ m ih =>
    intro v hv
    simp only [binVal]
    have h2 : v / 2 < 2 ^ m := by rw [pow_succ] at hv; omega
    have := ih (v / 2) h2
    simp only [Nat.testBit_div_two] at this
    rw [this, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h] <;> omega

/-- Values of subtrees are bounded by those of the tree. -/
theorem At.mb_le {t : RTree} {o : ℕ} {p : Option ℕ} {s : RTree} {x : ℕ} {q : Option ℕ}
    (h : At t o p s x q) : s.mb ≤ t.mb := by
  induction h with
  | self => exact le_rfl
  | child k hk _ ih => exact le_trans ih (mb_kid _ _ _ _ (List.getElem_mem hk))

/-- Every value fits in `mb` bits. -/
theorem look_val_lt (t : RTree) (y : ℕ) (c : Cell) (h : look t 0 none y = some c) :
    c.val < 2 ^ t.mb := by
  have hs := (look_isSome t 0 none y).1 (by rw [h]; rfl)
  obtain ⟨s, q, hat⟩ := At.cover t 0 none y (by omega) (by omega)
  rw [hat.look_at] at h
  cases h
  have : Nat.size s.val ≤ t.mb := by
    refine le_trans ?_ hat.mb_le
    cases s; simp [RTree.mb, RTree.val]
  exact Nat.size_le.1 this

/-- Finding a label. -/
theorem find_lbl (l0 : Lbl) : Lbl.all.find? (fun l => decide (l0 = l)) = some l0 := by
  cases l0 <;> rfl

/-- Finding a number. -/
theorem find_range (b0 : ℕ) : ∀ a : ℕ,
    (List.range a).find? (fun b => decide (some b0 = some b)) = if b0 < a then some b0 else none := by
  intro a
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.find?_append, ih]
    by_cases h : b0 < a
    · simp [h, show b0 < a + 1 by omega]
    · by_cases h' : b0 = a
      · subst h'; simp
      · simp [h, show ¬ b0 < a + 1 by omega, h', Ne.symm h']

/-- Finding nothing. -/
theorem find_range_none (a : ℕ) :
    (List.range a).find? (fun b => decide ((none : Option ℕ) = some b)) = none := by
  simp

/-- `find?` on a range only depends on the range. -/
theorem find_range_congr (p q : ℕ → Bool) : ∀ a : ℕ, (∀ b < a, p b = q b) →
    (List.range a).find? p = (List.range a).find? q := by
  intro a
  induction a with
  | zero => simp
  | succ a ih =>
    intro h
    rw [List.range_succ, List.find?_append, List.find?_append, ih (fun b hb => h b (by omega))]
    simp [h a (by omega)]

/-- Finding an optional number. -/
theorem find_range_opt (o : Option ℕ) (a : ℕ) (p : ℕ → Bool)
    (hp : ∀ b < a, p b = decide (o = some b)) (ho : ∀ b0, o = some b0 → b0 < a) :
    (List.range a).find? p = o := by
  rw [find_range_congr p _ a hp]
  cases o with
  | none => exact find_range_none a
  | some b0 => rw [find_range b0 a, ite_eq_left (ho b0 rfl)]

/-- `binVal` only reads the first `m` bits. -/
theorem binVal_congr : ∀ (m : ℕ) (f g : ℕ → Bool), (∀ b < m, f b = g b) →
    binVal f m = binVal g m := by
  intro m
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro f g h
    simp only [binVal]
    rw [h 0 (by omega), ih (fun b => f (b + 1)) (fun b => g (b + 1)) (fun b hb => h _ (by omega))]

/-- An initial segment of a range. -/
theorem filter_range_lt (m n : ℕ) (h : m ≤ n) :
    (List.range n).filter (fun a => decide (a < m)) = List.range m := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
    (List.Pairwise.filter _ List.pairwise_lt_range) List.pairwise_lt_range
  intro a
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  omega

/-- Reading the encoded structure of an instance gives back the instance. -/
theorem rawDecode_enc (x : Instance) :
    rawDecode (n := N x) (fun R v => encRel x R v) = some x := by
  have hT : tokCount (n := N x) (fun R v => encRel x R v) = T x := by
    unfold tokCount
    have : ((List.range (N x)).filter (fun a => !rel1 (n := N x) (fun R v => encRel x R v) .pos a))
        = (List.range (N x)).filter (fun a => decide (a < T x)) := by
      apply List.filter_congr
      intro a ha
      have ha' : a < N x := List.mem_range.1 ha
      by_cases h : a < T x
      · simp [rel1, ha', encRel, h]
      · simp [rel1, ha', encRel, h]; omega
    rw [this, filter_range_lt _ _ (by simp [N])]
    simp
  have hcell : readCell (n := N x) (fun R v => encRel x R v) = look (instT x) 0 none := by
    funext a
    unfold readCell
    rw [hT]
    by_cases ha : a < T x
    · rw [ite_eq_left ha]
      have hs : (look (instT x) 0 none a).isSome := (look_isSome _ 0 none a).2 ⟨by omega, by
        simpa [T] using ha⟩
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hs
      have haN : a < N x := by simp [N]; omega
      rw [hc]
      congr 1
      obtain ⟨cl, cv, cp⟩ := c
      congr 1
      · unfold readLab
        have : (fun l => rel1 (n := N x) (fun R v => encRel x R v) (.lab l) a) =
            (fun l => decide (cl = l)) := by
          funext l
          simp [rel1, haN, encRel, cellOf, hc]
        rw [this, find_lbl]
        rfl
      · unfold readVal
        rw [hT]
        have hNT : N x - T x = B x := by simp [N]
        rw [hNT]
        have : (fun b => rel2 (n := N x) (fun R v => encRel x R v) .bit a (T x + b)) =
            (fun b => if b < B x then cv.testBit b else false) := by
          funext b
          by_cases hb : b < B x
          · have hbN : T x + b < N x := by simp [N]; omega
            simp [rel2, haN, hbN, hb, encRel, cellOf, hc]
          · have hbN : ¬ T x + b < N x := by simp [N]; omega
            simp [rel2, hbN, hb]
        rw [this]
        have hlt : cv < 2 ^ B x := look_val_lt _ _ _ hc
        rw [binVal_congr _ _ (fun b => cv.testBit b) (fun b hb => by simp [hb]),
          binVal_testBit _ _ hlt]
      · unfold readPar
        have hpar := look_par _ 0 none a _ hc
        have hlt : ∀ b0, cp = some b0 → b0 < a := by
          intro b0 hb0
          rcases hpar with ⟨_, h⟩ | ⟨_, a1, h, _, h2⟩
          · simp only at h; rw [h] at hb0; cases hb0
          · simp only at h; rw [h] at hb0; cases hb0; exact h2
        apply find_range_opt
        · intro b hb
          by_cases hcb : cp = some b
          · have := hlt b hcb
            simp [rel2, haN, hb, encRel, cellOf, hc, hcb, this]
          · simp [rel2, haN, hb, encRel, cellOf, hc, hcb]
        · intro b0 hb0; have := hlt b0 hb0; omega
    · rw [ite_eq_right ha, look_none]
      right; simp [T] at ha; omega
  unfold rawDecode
  rw [hcell, hT, show T x = (instT x).size from rfl, rebuild_self, Option.bind_some]
  exact ofInst_instT x _ le_rfl


/-! ## The layout of the tree of an instance, on a budget -/

/-- One step of building the tree of an expression. -/
def exprTF (rec : Expr → Budget RTree) : Expr → Budget RTree
  | .rel r => pure (.node .rel 0 [numT r])
  | .ext l => pure (.node .ext 0 [numT l])
  | .const a => pure (.node .cnst 0 [numsT .numl a])
  | .union e f => do let a ← rec e; let b ← rec f; pure (.node .union 0 [a, b])
  | .diff e f => do let a ← rec e; let b ← rec f; pure (.node .diff 0 [a, b])
  | .prod e f => do let a ← rec e; let b ← rec f; pure (.node .prod 0 [a, b])
  | .sel i j e => do let a ← rec e; pure (.node .sel 0 [numT i, numT j, a])
  | .proj s e => do let a ← rec e; pure (.node .proj 0 [numsT .numl s, a])

/-- The tree of an expression, on a budget: one unit per operator. -/
def exprTB : Expr → Budget RTree := Budget.fix exprTF

/-- The tree of an instance, computed with the budget `n` for its expression
(`none` when the budget does not suffice). -/
def instTB (x : Instance) (n : ℕ) : Option RTree :=
  (Budget.run (exprTB x.expr) n).map fun e =>
    .node .root 0 [numsT .dbl x.dbSchema, .node .accl 0 (x.accSchema.map xpT), e]

/-- A node of a tree laid out in preorder, with the distance back to its parent
(`0` at the root) in place of the position of its parent. -/
structure RCell where
  lab : Lbl
  val : ℕ
  dist : ℕ

/-- The cell at position `y` of a node with relative cell `c`. -/
def relCell (y : ℕ) (c : RCell) : Cell :=
  ⟨c.lab, c.val, if c.dist = 0 then none else some (y - c.dist)⟩

/-- One step of the preorder layout of a tree: `inl (t, d)` lays out the tree
`t`, whose root is at distance `d` from its parent; `inr (cs, d)` lays out the
trees `cs` one after the other, the first one at distance `d` from their common
parent. Distances are capped at `K`. -/
def layF (K : ℕ) (rec : (RTree × ℕ) ⊕ (List RTree × ℕ) → Budget (List RCell)) :
    (RTree × ℕ) ⊕ (List RTree × ℕ) → Budget (List RCell)
  | .inl (.node l v cs, d) => do
    let r ← rec (.inr (cs, 1))
    pure (⟨l, v, d⟩ :: r)
  | .inr ([], _) => pure []
  | .inr (c :: cs, d) => do
    let r ← rec (.inl (c, d))
    let s ← rec (.inr (cs, min (d + r.length) K))
    pure (r ++ s)

/-- The preorder layout of a tree, on a budget: three units per node. -/
def layB (K : ℕ) : (RTree × ℕ) ⊕ (List RTree × ℕ) → Budget (List RCell) := Budget.fix (layF K)

/-- The layout of the tree of an instance, for a structure with `n` elements
(`none` when the tree has more than `n` nodes). -/
def cellsOf (x : Instance) (n : ℕ) : Option (List RCell) :=
  (instTB x n).bind fun t => Budget.run (layB n (.inl (t, 0))) (3 * n)

/-- The largest binary length of a value of a layout. -/
def maxBits (cs : List RCell) : ℕ := (cs.map fun c => Nat.size c.val).foldr max 0

/-- The cell at a position of a layout. -/
def cellAt (cs : List RCell) (y : ℕ) : Option Cell := (cs[y]?).map (relCell y)

/-- The relations of the encoded structure of an instance, read off the layout
`cs` of its tree (as `encRel`). -/
def encRelL (cs : List RCell) {m : ℕ} : ∀ {k}, Rel k → (Fin k → Fin m) → Bool
  | _, .lab l, v => ((cellAt cs (v 0)).map (fun c => decide (c.lab = l))).getD false
  | _, .pos, v => decide (cs.length ≤ (v 0 : ℕ))
  | _, .lt, v => decide ((v 0 : ℕ) < v 1)
  | _, .bit, v => decide (cs.length ≤ (v 1 : ℕ)) &&
      ((cellAt cs (v 0)).map (fun c => c.val.testBit (v 1 - cs.length))).getD false
  | _, .par, v => ((cellAt cs (v 1)).map (fun c => decide (c.par = some (v 0 : ℕ)))).getD false

/-- Nothing is computed with an empty budget. -/
theorem fixAux_raw_zero {α β : Type} (F : (α → Budget β) → α → Budget β) (k : ℕ) (a : α) :
    (Budget.fixAux F k a).raw 0 = none := by
  cases k <;> rfl

/-- Building the tree of an expression on a budget: it succeeds exactly when the
budget covers the operators. -/
theorem exprTB_spec (e : Expr) : ∀ k b, b ≤ k →
    (Budget.fixAux exprTF k e).raw b =
      if opCount e ≤ b then some (exprT e, b - opCount e) else none := by
  induction e with
  | union e f ihe ihf | diff e f ihe ihf | prod e f ihe ihf =>
    intro k b hk
    rcases b with _ | b
    · rw [fixAux_raw_zero]; simp [opCount]
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Budget.raw_fixAux_succ]
    simp only [exprTF, Budget.raw_bind, ihe k b (by omega)]
    by_cases h1 : opCount e ≤ b
    · simp only [h1, ↓reduceIte, ihf k (b - opCount e) (by omega)]
      by_cases h2 : opCount f ≤ b - opCount e
      · simp only [h2, ↓reduceIte, Budget.raw_pure]
        rw [ite_eq_left (by simp only [opCount]; omega)]
        simp only [exprT, opCount]; congr 2; omega
      · simp only [h2, ↓reduceIte]; rw [ite_eq_right (by simp only [opCount]; omega)]
    · simp only [h1, ↓reduceIte]; rw [ite_eq_right (by simp only [opCount]; omega)]
  | sel i j e ih | proj s e ih =>
    intro k b hk
    rcases b with _ | b
    · rw [fixAux_raw_zero]; simp [opCount]
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Budget.raw_fixAux_succ]
    simp only [exprTF, Budget.raw_bind, ih k b (by omega)]
    by_cases h1 : opCount e ≤ b
    · simp only [h1, ↓reduceIte, Budget.raw_pure]
      rw [ite_eq_left (by simp only [opCount]; omega)]
      simp only [exprT, opCount]; congr 2; omega
    · simp only [h1, ↓reduceIte]; rw [ite_eq_right (by simp only [opCount]; omega)]
  | rel r | ext r | const a =>
    intro k b hk
    rcases b with _ | b
    · rw [fixAux_raw_zero]; simp [opCount]
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Budget.raw_fixAux_succ]
    simp [exprT, exprTF, opCount]

/-- The tree of an instance, computed on a budget. -/
theorem instTB_eq (x : Instance) (n : ℕ) :
    instTB x n = if opCount x.expr ≤ n then some (instT x) else none := by
  simp only [instTB, exprTB, Budget.run, Budget.raw_fix, exprTB_spec x.expr n n le_rfl]
  split_ifs <;> rfl

/-- A maximum with a start value. -/
theorem foldr_max_start (l : List ℕ) (a : ℕ) : l.foldr max a = max a (l.foldr max 0) := by
  induction l with
  | nil => simp
  | cons c l ih => simp only [List.foldr_cons, ih]; omega

/-- The largest binary length of a concatenation. -/
theorem maxBits_append (r s : List RCell) : maxBits (r ++ s) = max (maxBits r) (maxBits s) := by
  simp only [maxBits, List.map_append, List.foldr_append]
  rw [foldr_max_start]
  omega

/-- The parent `p` of a root and its distance `d` from its root at `o`. -/
def DistOk (o : ℕ) (p : Option ℕ) (d : ℕ) : Prop :=
  (d = 0 ∧ p = none) ∨ (0 < d ∧ d ≤ o ∧ p = some (o - d))

/-- What the layout of a tree computes: it succeeds exactly when the budget
covers three units per node, and is the layout of the tree when the cap on
distances is at least its number of nodes. -/
def LayT (t : RTree) : Prop :=
  ∀ K k b d, b ≤ k →
    (3 * t.size - 1 ≤ b →
      ∃ cs, (Budget.fixAux (layF K) k (.inl (t, d))).raw b = some (cs, b - (3 * t.size - 1)) ∧
        cs.length = t.size ∧ maxBits cs = t.mb ∧
        (t.size ≤ K → ∀ o p, DistOk o p d → ∀ y, look t o p (o + y) = (cs[y]?).map (relCell (o + y)))) ∧
    (b < 3 * t.size - 1 → (Budget.fixAux (layF K) k (.inl (t, d))).raw b = none)

/-- What the layout of a list of trees computes. -/
def LayL (ts : List RTree) : Prop :=
  ∀ K k b d, b ≤ k →
    (3 * (ts.map RTree.size).sum + 1 ≤ b →
      ∃ cs, (Budget.fixAux (layF K) k (.inr (ts, d))).raw b =
          some (cs, b - (3 * (ts.map RTree.size).sum + 1)) ∧
        cs.length = (ts.map RTree.size).sum ∧ maxBits cs = (ts.map mb).foldr max 0 ∧
        (d + (ts.map RTree.size).sum ≤ K → 1 ≤ d →
          ∀ q y, lookL ts (q + d) q (q + d + y) = (cs[y]?).map (relCell (q + d + y)))) ∧
    (b < 3 * (ts.map RTree.size).sum + 1 → (Budget.fixAux (layF K) k (.inr (ts, d))).raw b = none)

/-- The layout of a list of trees. -/
theorem layL_spec : ∀ ts : List RTree, (∀ t ∈ ts, LayT t) → LayL ts
  | [], _ => by
    intro K k b d hk
    rcases b with _ | b
    · exact ⟨fun h => by simp at h, fun _ => fixAux_raw_zero _ _ _⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine ⟨fun _ => ⟨[], ?_, rfl, rfl, fun _ _ q y => by simp [lookL]⟩, fun h => by simp at h⟩
    rw [Budget.raw_fixAux_succ]
    simp [layF]
  | c :: ts, h => by
    intro K k b d hk
    have ih := layL_spec ts (fun t ht => h t (by simp [ht]))
    simp only [List.map_cons, List.sum_cons]
    have hc0 := c.size_pos
    rcases b with _ | b
    · exact ⟨fun h => by omega, fun _ => fixAux_raw_zero _ _ _⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hC := h c (by simp) K k b d (by omega)
    constructor
    · intro hb
      obtain ⟨r, hr, hr1, hr2, hr3⟩ := hC.1 (by omega)
      obtain ⟨s, hs, hs1, hs2, hs3⟩ := (ih K k (b - (3 * c.size - 1)) (min (d + c.size) K)
        (by omega)).1 (by omega)
      refine ⟨r ++ s, ?_, ?_, ?_, ?_⟩
      · rw [Budget.raw_fixAux_succ]
        simp only [layF, Budget.raw_bind, hr, hr1, hs, Budget.raw_pure]
        congr 2; omega
      · simp [hr1, hs1]
      · rw [maxBits_append, hr2, hs2]; simp [RTree.mb]
      · intro hK hd q y
        rw [show min (d + c.size) K = d + c.size by omega] at hs3
        simp only [lookL]
        by_cases hy : y < c.size
        · rw [ite_eq_left (by omega), List.getElem?_append_left (by omega)]
          exact hr3 (by omega) (q + d) (some q) (Or.inr ⟨by omega, by omega, by congr 1; omega⟩) y
        · rw [ite_eq_right (by omega), List.getElem?_append_right (by omega), hr1]
          have := hs3 (by omega) (by omega) q (y - c.size)
          rw [show q + (d + c.size) = q + d + c.size by omega,
            show q + d + c.size + (y - c.size) = q + d + y by omega] at this
          exact this
    · intro hb
      rw [Budget.raw_fixAux_succ]
      simp only [layF, Budget.raw_bind]
      by_cases h1 : 3 * c.size - 1 ≤ b
      · obtain ⟨r, hr, hr1, -, -⟩ := hC.1 h1
        rw [hr]
        simp only [hr1]
        rw [(ih K k (b - (3 * c.size - 1)) (min (d + c.size) K) (by omega)).2 (by omega)]
      · rw [hC.2 (by omega)]

/-- The layout of a tree. -/
theorem lay_spec : ∀ t : RTree, LayT t := by
  intro t
  induction t using RTree.ind with
  | h l v cs ih =>
    have hL := layL_spec cs ih
    intro K k b d hk
    have hs : (RTree.node l v cs).size = 1 + (cs.map RTree.size).sum := by simp [RTree.size]
    rw [hs]
    rcases b with _ | b
    · exact ⟨fun h => by omega, fun _ => fixAux_raw_zero _ _ _⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hC := hL K k b 1 (by omega)
    constructor
    · intro hb
      obtain ⟨r, hr, hr1, hr2, hr3⟩ := hC.1 (by omega)
      refine ⟨⟨l, v, d⟩ :: r, ?_, ?_, ?_, ?_⟩
      · rw [Budget.raw_fixAux_succ]
        simp only [layF, Budget.raw_bind, hr, Budget.raw_pure]
        congr 2; omega
      · simp [hr1]; omega
      · simp only [maxBits, List.map_cons, List.foldr_cons] at hr2 ⊢
        rw [hr2]; simp [RTree.mb]
      · intro hK o p hp y
        cases y with
        | zero =>
          simp only [look, Nat.add_zero, ↓reduceIte, List.getElem?_cons_zero, Option.map_some,
            relCell]
          rcases hp with ⟨rfl, rfl⟩ | ⟨h0, _, rfl⟩
          · simp
          · simp [Nat.pos_iff_ne_zero.1 h0]
        | succ y =>
          simp only [look, show o + (y + 1) ≠ o by omega, ite_false, List.getElem?_cons_succ]
          have := hr3 (by omega) le_rfl o y
          rw [show o + 1 + y = o + (y + 1) by omega] at this
          exact this
    · intro hb
      rw [Budget.raw_fixAux_succ]
      simp only [layF, Budget.raw_bind]
      rw [hC.2 (by omega)]

/-- The layout of the tree of an instance, for a structure with `n` elements:
it fails only when the tree has more than `n` nodes, and is the layout of the
tree when it has at most `n` nodes. -/
theorem cellsOf_spec (x : Instance) (n : ℕ) :
    (cellsOf x n = none → n < T x) ∧
    ∀ cs, cellsOf x n = some cs → cs.length = T x ∧ maxBits cs = B x ∧
      (T x ≤ n → cellAt cs = cellOf x) := by
  have h1 := opCount_le x.expr
  have h2 : (exprT x.expr).size ≤ (instT x).size := by simp [instT, RTree.size]; omega
  have hT : T x = (instT x).size := rfl
  unfold cellsOf
  rw [instTB_eq]
  by_cases hc : opCount x.expr ≤ n
  · rw [ite_eq_left hc, Option.bind_some]
    simp only [layB, Budget.run, Budget.raw_fix]
    have hl := lay_spec (instT x) n (3 * n) (3 * n) 0 le_rfl
    by_cases hb : 3 * (instT x).size - 1 ≤ 3 * n
    · obtain ⟨cs, h, hc1, hc2, hc3⟩ := hl.1 hb
      rw [h]
      refine ⟨fun h => (by simp at h), fun cs' h' => ?_⟩
      simp only [Option.map_some, Option.some.injEq] at h'
      subst h'
      refine ⟨hc1, hc2, fun hn => ?_⟩
      funext y
      have := hc3 (by omega) 0 none (Or.inl ⟨rfl, rfl⟩) y
      simp only [Nat.zero_add] at this
      simp only [cellAt, cellOf, this]
    · rw [hl.2 (by omega)]
      exact ⟨fun _ => by omega, fun cs h => (by simp at h)⟩
  · rw [ite_eq_right hc]
    exact ⟨fun _ => by omega, fun cs h => (by simp at h)⟩


/-! ## Canonical decoding of presented structures -/

/-- Two presentations on `Fin n` have the same relations. -/
def relAgree (n : ℕ) (r1 r2 : ∀ {k}, L.Relations k → (Fin k → Fin n) → Bool) : Bool :=
  (Lbl.all.all fun l => decide (∀ a : Fin n, r1 (Rel.lab l) ![a] = r2 (Rel.lab l) ![a])) &&
  decide (∀ a : Fin n, r1 Rel.pos ![a] = r2 Rel.pos ![a]) &&
  decide (∀ a b : Fin n, r1 Rel.lt ![a, b] = r2 Rel.lt ![a, b]) &&
  decide (∀ a b : Fin n, r1 Rel.bit ![a, b] = r2 Rel.bit ![a, b]) &&
  decide (∀ a b : Fin n, r1 Rel.par ![a, b] = r2 Rel.par ![a, b])

/-- A unary tuple. -/
theorem fin1_eq {α : Type} (v : Fin 1 → α) : v = ![v 0] := by
  funext i; fin_cases i; rfl

/-- A binary tuple. -/
theorem fin2_eq {α : Type} (v : Fin 2 → α) : v = ![v 0, v 1] := by
  funext i; fin_cases i <;> rfl

/-- Soundness of `relAgree`. -/
theorem relAgree_spec {n : ℕ} {r1 r2 : ∀ {k}, L.Relations k → (Fin k → Fin n) → Bool}
    (h : relAgree n r1 r2 = true) {k : ℕ} (R : L.Relations k) (v : Fin k → Fin n) :
    r1 R v = r2 R v := by
  simp only [relAgree, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hl, hp⟩, hlt⟩, hb⟩, hpar⟩ := h
  change Rel k at R
  cases R with
  | lab l => rw [fin1_eq v]; exact hl l (Lbl.mem_all l) _
  | pos => rw [fin1_eq v]; exact hp _
  | lt => rw [fin2_eq v]; exact hlt _ _
  | bit => rw [fin2_eq v]; exact hb _ _
  | par => rw [fin2_eq v]; exact hpar _ _

/-- Completeness of `relAgree`. -/
theorem relAgree_of_eq {n : ℕ} {r1 r2 : ∀ {k}, L.Relations k → (Fin k → Fin n) → Bool}
    (h : ∀ {k} (R : L.Relations k) (v : Fin k → Fin n), r1 R v = r2 R v) :
    relAgree n r1 r2 = true := by
  simp only [relAgree, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨fun l _ a => h _ _, fun a => h _ _⟩, fun a b => h _ _⟩, fun a b => h _ _⟩,
    fun a b => h _ _⟩

/-- The rank of an element for the relation `lt` of a presented structure. -/
def rank (S : FinPresentation L) (a : Fin S.card) : ℕ :=
  (Finset.univ.filter (fun b => S.relBool (Rel.lt : L.Relations 2) ![b, a] = true)).card

/-- Accept the candidate instance `i` when its encoding is the presented
structure relabelled by `g`, with the encoder's own `N` and `encRel`. The
decoder computes the same function as `checkInstB` (`checkInstB_eq`). -/
def checkInst (S : FinPresentation L) (g : Fin S.card → Fin S.card) (i : Instance) :
    Option Instance :=
  if hN : N i = S.card then
    if relAgree S.card (fun R v => encRel i R (Fin.cast hN.symm ∘ v))
        (fun R v => S.relBool R (g ∘ v)) then some i else none
  else none

/-- Accept the candidate instance `i` when its encoding is the presented
structure relabelled by `g`; the encoding is computed from the layout of the
tree of `i`. -/
def checkInstB (S : FinPresentation L) (g : Fin S.card → Fin S.card) (i : Instance) :
    Option Instance :=
  (cellsOf i S.card).bind fun cs =>
    if cs.length + maxBits cs = S.card ∧
        relAgree S.card (fun R v => encRelL cs R v) (fun R v => S.relBool R (g ∘ v)) = true
    then some i else none

/-- Look up a tabulated permutation. -/
def tab {n : ℕ} (a : Array (Fin n)) (w : Fin n) : Fin n := a.getD w.1 w

/-- Tabulating does not change a function. -/
theorem tab_ofFn {n : ℕ} (f : Fin n → Fin n) : tab (Array.ofFn f) = f := by
  funext w
  simp [tab, Array.getD, w.2]

/-- Relabel a presentation by the ranks of its elements for `lt`, read an
instance off it, and accept it when its encoding, computed by `checkInstB`, is
the relabelled presentation. -/
def canonDecode (S : FinPresentation L) : Option Instance :=
  if h : ∀ a, rank S a < S.card then
    if hb : Function.Bijective (fun a => (⟨rank S a, h a⟩ : Fin S.card)) then
      let tbl := Array.ofFn (Fintype.bijInv hb)
      (rawDecode (n := S.card) (fun R v => S.relBool R (tab tbl ∘ v))).bind (checkInstB S (tab tbl))
    else none
  else none

/-- What `checkInst` accepts. -/
theorem checkInst_spec {S : FinPresentation L} {g : Fin S.card → Fin S.card} {i i' : Instance}
    (h : checkInst S g i = some i') : i' = i ∧ ∃ hN : N i = S.card,
      relAgree S.card (fun R v => encRel i R (Fin.cast hN.symm ∘ v))
        (fun R v => S.relBool R (g ∘ v)) = true := by
  unfold checkInst at h
  split_ifs at h with hN hag
  cases h
  exact ⟨rfl, hN, hag⟩

/-- `checkInstB` computes `checkInst`. -/
theorem checkInstB_eq (S : FinPresentation L) (g : Fin S.card → Fin S.card) (i : Instance) :
    checkInstB S g i = checkInst S g i := by
  obtain ⟨hnone, hsome⟩ := cellsOf_spec i S.card
  unfold checkInstB checkInst
  cases h : cellsOf i S.card with
  | none =>
    have := hnone h
    have hN : ¬ N i = S.card := by simp only [N]; omega
    rw [Option.bind_none, dite_eq_right hN]
  | some cs =>
    obtain ⟨h1, h2, h3⟩ := hsome cs h
    rw [Option.bind_some, h1, h2]
    by_cases hN : N i = S.card
    · rw [dite_eq_left hN]
      have hT : T i + B i = S.card := hN
      have h3 := h3 (by simp only [N] at hN; omega)
      have : (fun {k} (R : L.Relations k) (v : Fin k → Fin S.card) => encRelL cs R v) =
          (fun {k} (R : L.Relations k) (v : Fin k → Fin S.card) =>
            encRel i R (Fin.cast hN.symm ∘ v)) := by
        funext k R v
        change Rel k at R
        cases R <;> simp [encRelL, encRel, h3, h1]
      rw [this]
      simp [hT]
    · rw [dite_eq_right hN]
      have : ¬ (T i + B i = S.card) := hN
      simp [this]

/-- Accepted instances encode the presented structure. -/
theorem canonDecode_iso (S : FinPresentation L) (i : Instance) (hi : canonDecode S = some i) :
    Nonempty (Fin S.card ≃[L] encoding.Univ i) := by
  unfold canonDecode at hi
  split_ifs at hi with h hb
  simp only [tab_ofFn] at hi
  obtain ⟨i0, -, hi⟩ := Option.bind_eq_some_iff.1 hi
  rw [checkInstB_eq] at hi
  obtain ⟨rfl, hN, hag⟩ := checkInst_spec hi
  set r : Fin S.card → Fin S.card := fun a => ⟨rank S a, h a⟩ with hr
  set g := Fintype.bijInv hb
  have hgr : ∀ a, g (r a) = a := Fintype.leftInverse_bijInv hb
  refine ⟨⟨(Equiv.ofBijective r hb).trans (finCongr hN.symm), fun f => isEmptyElim f, ?_⟩⟩
  intro k R v
  have := relAgree_spec hag R (r ∘ v)
  change encRel _ R (Fin.cast hN.symm ∘ r ∘ v) = true ↔ S.relBool R v = true
  rw [this]
  have : g ∘ r ∘ v = v := by funext a; exact hgr (v a)
  rw [this]

/-- Reading through a cast. -/
theorem rawDecode_cast {m n : ℕ} (h : n = m) (rel : ∀ {k}, L.Relations k → (Fin k → Fin m) → Bool) :
    rawDecode (n := n) (fun R v => rel R (Fin.cast h ∘ v)) = rawDecode (n := m) rel := by
  subst h
  rfl

/-- The universe of an encoded instance, seen as `Fin (N j)`. -/
def toFin (j : Instance) : encoding.Univ j ≃ Fin (N j) := Equiv.refl _

/-- A presentation of an encoded structure decodes to its instance. -/
theorem canonDecode_of_iso (S : FinPresentation L) (j : Instance)
    (φ : Fin S.card ≃[L] encoding.Univ j) : canonDecode S = some j := by
  set ψ : Fin S.card ≃ Fin (N j) := φ.toEquiv.trans (toFin j) with hψ
  have hn : S.card = N j := by simpa using Fintype.card_congr ψ
  have hlt : ∀ a b : Fin S.card, S.relBool (Rel.lt : L.Relations 2) ![a, b] = true ↔
      ψ a < ψ b := by
    intro a b
    have := φ.map_rel (Rel.lt : L.Relations 2) ![a, b]
    change (encRel j Rel.lt (φ ∘ ![a, b]) = true ↔
      S.relBool (Rel.lt : L.Relations 2) ![a, b] = true) at this
    rw [← this]
    simp [encRel, hψ, toFin]
    rfl
  have hrank : ∀ a, rank S a = (ψ a : ℕ) := by
    intro a
    unfold rank
    have : (Finset.univ.filter (fun b => S.relBool (Rel.lt : L.Relations 2) ![b, a] = true)).map
        ψ.toEmbedding = Finset.Iio (ψ a) := by
      ext z
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨b, hb, rfl⟩; exact (hlt b a).1 hb
      · intro hz
        refine ⟨ψ.symm z, ?_, by simp⟩
        rw [hlt]
        simpa using hz
    rw [← Finset.card_map, this, Fin.card_Iio]
  have h : ∀ a, rank S a < S.card := fun a => by rw [hrank]; have := (ψ a).isLt; omega
  have hb : Function.Bijective (fun a => (⟨rank S a, h a⟩ : Fin S.card)) := by
    have : (fun a => (⟨rank S a, h a⟩ : Fin S.card)) = Fin.cast hn.symm ∘ ψ := by
      funext a; ext; simp [hrank]
    rw [this]
    exact (finCongr hn.symm).bijective.comp ψ.bijective
  have hg : ∀ w, Fintype.bijInv hb w = ψ.symm (Fin.cast hn w) := by
    intro w
    apply hb.1
    rw [Fintype.rightInverse_bijInv hb w]
    ext; simp [hrank]
  have hrel : ∀ {k} (R : L.Relations k) (v : Fin k → Fin S.card),
      S.relBool R (Fintype.bijInv hb ∘ v) = encRel j R (Fin.cast hn ∘ v) := by
    intro k R v
    have := φ.map_rel R (Fintype.bijInv hb ∘ v)
    rw [FinPresentation.relMap_iff] at this
    have e : (φ ∘ Fintype.bijInv hb ∘ v) = Fin.cast hn ∘ v := by
      funext a
      simp only [Function.comp_apply, hg, hψ]
      exact φ.toEquiv.apply_symm_apply _
    rw [e] at this
    change (encRel j R (Fin.cast hn ∘ v) = true ↔ _) at this
    rw [Bool.eq_iff_iff]
    exact this.symm
  have hdec : rawDecode (n := S.card) (fun R v => S.relBool R (Fintype.bijInv hb ∘ v)) =
      some j := by
    have : (fun {k} (R : L.Relations k) (v : Fin k → Fin S.card) =>
        S.relBool R (Fintype.bijInv hb ∘ v)) =
        (fun {k} (R : L.Relations k) (v : Fin k → Fin S.card) => encRel j R (Fin.cast hn ∘ v)) := by
      funext k R v; exact hrel R v
    rw [this, rawDecode_cast hn (fun R v => encRel j R v)]
    exact rawDecode_enc j
  unfold canonDecode
  rw [dite_eq_left h, dite_eq_left hb]
  simp only [tab_ofFn]
  rw [hdec, Option.bind_some, checkInstB_eq]
  unfold checkInst
  rw [dite_eq_left hn.symm, ite_eq_left]
  apply relAgree_of_eq
  intro k R v
  rw [hrel]


/-! ## The problem -/

/-- Effective safety on finite structures: the structure is isomorphic to the
encoding of a yes-instance (an effectively safe expression, with a well-formed
access schema and a well-formed expression). -/
def problem : DecisionProblem L where
  Holds A _ := ∃ j : Instance, Nonempty (A ≃[L] encoding.Univ j) ∧ IsYes j
  iso_invariant {_ _} _ _ e :=
    ⟨fun ⟨j, ⟨φ⟩, hj⟩ => ⟨j, ⟨φ.comp e.symm⟩, hj⟩, fun ⟨j, ⟨φ⟩, hj⟩ => ⟨j, ⟨φ.comp e⟩, hj⟩⟩

/-- The encoded structure of `i`, as a presentation. -/
def presentEnc (i : Instance) : FinPresentation L := ⟨N i, fun R v => encRel i R v⟩

/-- The encoded structure is its own presentation. -/
def presentEncIso (i : Instance) : Fin (presentEnc i).card ≃[L] encoding.Univ i :=
  ⟨Equiv.refl _, fun f => isEmptyElim f, fun _ _ => Iff.rfl⟩

/-- Isomorphic encoded structures come from the same instance. -/
theorem enc_iso_eq {i j : Instance} (φ : encoding.Univ i ≃[L] encoding.Univ j) : i = j := by
  have h1 := canonDecode_of_iso (presentEnc i) i (presentEncIso i)
  have h2 := canonDecode_of_iso (presentEnc i) j (φ.comp (presentEncIso i))
  rw [h1] at h2
  exact Option.some.inj h2

/-- `problem` on encoded structures is `IsYes`. -/
theorem problem_enc (i : Instance) : problem (encoding.Univ i) ↔ IsYes i :=
  ⟨fun ⟨_, ⟨φ⟩, hj⟩ => (enc_iso_eq φ) ▸ hj,
    fun h => ⟨i, ⟨FirstOrder.Language.Equiv.refl L _⟩, h⟩⟩

/-- `junk` is a no-instance. -/
theorem junk_not_yes : ¬ IsYes junk := by
  rintro ⟨_, h, _⟩
  simp [junk, Expr.WellFormed] at h

/-- The decoder: the canonical instance of a presented encoded structure, and
`junk` on structures that encode no instance. -/
def decode (S : FinPresentation L) : Option Instance := some ((canonDecode S).getD junk)

/-- Soundness of the decoder. -/
theorem decode_sound (S : FinPresentation L) (i : Instance) (hi : i ∈ decode S) :
    IsYes i ↔ problem (Fin S.card) := by
  simp only [decode, Option.mem_def, Option.some.injEq] at hi
  subst hi
  cases hc : canonDecode S with
  | none =>
    simp only [Option.getD_none]
    refine ⟨fun h => absurd h junk_not_yes, ?_⟩
    rintro ⟨j, ⟨φ⟩, _⟩
    rw [canonDecode_of_iso S j φ] at hc
    cases hc
  | some i =>
    simp only [Option.getD_some]
    obtain ⟨ψ⟩ := canonDecode_iso S i hc
    constructor
    · intro h; exact ⟨i, ⟨ψ⟩, h⟩
    · rintro ⟨j, ⟨φ⟩, hj⟩
      rw [canonDecode_of_iso S j φ] at hc
      cases hc
      exact hj


/-! ## Well-formedness -/

/-- The symbol of a label. -/
def labR (l : Lbl) : L.Relations 1 := Rel.lab l
/-- The symbol of bit positions. -/
def posR : L.Relations 1 := Rel.pos
/-- The symbol of the order. -/
def ltR : L.Relations 2 := Rel.lt
/-- The symbol of bits. -/
def bitR : L.Relations 2 := Rel.bit
/-- The symbol of the parent relation. -/
def parR : L.Relations 2 := Rel.par

section Sem
variable {A : Type} [L.Structure A]
/-- `a` carries the label `l`. -/
def Lab (l : Lbl) (a : A) : Prop := RelMap (labR l) ![a]
/-- `a` is a bit position. -/
def Pos (a : A) : Prop := RelMap posR ![a]
/-- `a` comes before `b`. -/
def Lt (a b : A) : Prop := RelMap ltR ![a, b]
/-- The bit of `a` at the position `b` is set. -/
def Bit (a b : A) : Prop := RelMap bitR ![a, b]
/-- `a` is the parent of `b`. -/
def Par (a b : A) : Prop := RelMap parR ![a, b]
end Sem

/-- Quantifying over unary tuples. -/
theorem forall_fin1 {A : Type} {P : (Fin 1 → A) → Prop} : (∀ i, P i) ↔ ∀ a, P (fun _ => a) :=
  ⟨fun h a => h _, fun h i => by
    have e : i = fun _ => i 0 := funext fun j => by fin_cases j; rfl
    rw [e]; exact h _⟩

/-- Quantifying over unary tuples. -/
theorem exists_fin1 {A : Type} {P : (Fin 1 → A) → Prop} : (∃ i, P i) ↔ ∃ a, P (fun _ => a) :=
  ⟨fun ⟨i, h⟩ => ⟨i 0, by
    have e : i = fun _ => i 0 := funext fun j => by fin_cases j; rfl
    rw [← e]; exact h⟩, fun ⟨a, h⟩ => ⟨_, h⟩⟩

/-! ### Shapes of children -/

/-- The labels of expression nodes. -/
def isExprLbl : Lbl → Bool
  | .rel | .ext | .cnst | .union | .diff | .prod | .sel | .proj => true
  | _ => false

/-- Classes of labels a child may carry: one label, or any expression label. -/
inductive Cls where
  | is (l : Lbl)
  | expr

/-- The shapes of the list of children of a node: none, exactly one, two or
three children of given classes (in this order), any number of children of
one class, or any number of `num` children with strictly increasing values. -/
inductive Shape where
  | leaf
  | one (a : Cls)
  | two (a b : Cls)
  | three (a b c : Cls)
  | many (a : Cls)
  | sorted

/-- The shape of the children of a node, by its label. -/
def spec : Lbl → Shape
  | .root => .three (.is .dbl) (.is .accl) .expr
  | .dbl => .many (.is .num)
  | .accl => .many (.is .xp)
  | .xp => .two (.is .num) (.is .ptl)
  | .ptl => .many (.is .pt)
  | .pt => .two (.is .setl) (.is .setl)
  | .setl => .sorted
  | .numl => .many (.is .num)
  | .num => .leaf
  | .rel => .one (.is .num)
  | .ext => .one (.is .num)
  | .cnst => .one (.is .numl)
  | .union => .two .expr .expr
  | .diff => .two .expr .expr
  | .prod => .two .expr .expr
  | .sel => .three (.is .num) (.is .num) .expr
  | .proj => .two (.is .numl) .expr

/-- Membership of a label in a class. -/
def Cls.holds : Cls → Lbl → Prop
  | .is l, m => m = l
  | .expr, m => isExprLbl m = true

/-- A list of children has a shape. -/
def SpecOK : Shape → List RTree → Prop
  | .leaf, cs => cs = []
  | .one a, cs => ∃ c, cs = [c] ∧ a.holds c.lab
  | .two a b, cs => ∃ c d, cs = [c, d] ∧ a.holds c.lab ∧ b.holds d.lab
  | .three a b e, cs => ∃ c d f, cs = [c, d, f] ∧ a.holds c.lab ∧ b.holds d.lab ∧ e.holds f.lab
  | .many a, cs => ∀ c ∈ cs, a.holds c.lab
  | .sorted, cs => (∀ c ∈ cs, c.lab = .num) ∧ (cs.map RTree.val).Pairwise (· < ·)

/-- The local conditions at a node of the tree of an instance. -/
def GoodNode (s : RTree) : Prop := SpecOK (spec s.lab) s.kids ∧ (s.lab ≠ .num → s.val = 0)

/-- Every node of a tree satisfies `P`. -/
inductive AllNodes (P : RTree → Prop) : RTree → Prop
  | mk {l : Lbl} {v : ℕ} {cs : List RTree} :
      P (.node l v cs) → (∀ c ∈ cs, AllNodes P c) → AllNodes P (.node l v cs)

/-- The root satisfies `P`. -/
theorem AllNodes.head {P : RTree → Prop} {t : RTree} (h : AllNodes P t) : P t := by
  cases h; assumption

/-- `AllNodes` passes to subtrees. -/
theorem At.allNodes {P : RTree → Prop} {t : RTree} {o : ℕ} {p : Option ℕ} {s : RTree} {x : ℕ}
    {q : Option ℕ} (h : At t o p s x q) (ht : AllNodes P t) : AllNodes P s := by
  induction h with
  | self => exact ht
  | child k hk _ ih =>
    cases ht with
    | mk _ hcs => exact ih (hcs _ (List.getElem_mem hk))

/-- Local conditions hold in the tree of a number. -/
theorem good_numT (n : ℕ) : AllNodes GoodNode (numT n) :=
  .mk ⟨rfl, fun h => absurd rfl h⟩ (by simp [numT])

/-- No `root` label in the tree of a number. -/
theorem nonroot_numT (n : ℕ) : AllNodes (fun s => s.lab ≠ .root) (numT n) :=
  .mk (by simp [numT, RTree.lab]) (by simp [numT])

/-- Local conditions hold in the tree of a list of numbers. -/
theorem good_numsT (l : Lbl) (hl : l = .dbl ∨ l = .numl) (ns : List ℕ) :
    AllNodes GoodNode (numsT l ns) := by
  refine .mk ⟨?_, fun _ => rfl⟩ ?_
  · rcases hl with rfl | rfl <;>
      simp [spec, SpecOK, numsT, RTree.kids, Cls.holds, numT, RTree.lab]
  · simp only [numsT, List.mem_map]
    rintro c ⟨n, _, rfl⟩
    exact good_numT n

/-- No `root` label in the tree of a list of numbers. -/
theorem nonroot_numsT (l : Lbl) (hl : l ≠ .root) (ns : List ℕ) :
    AllNodes (fun s => s.lab ≠ .root) (numsT l ns) := by
  refine .mk (by simpa [numsT, RTree.lab] using hl) ?_
  simp only [numsT, List.mem_map]
  rintro c ⟨n, _, rfl⟩
  exact nonroot_numT n

/-- Local conditions hold in the tree of a set of positions. -/
theorem good_setT (s : Finset ℕ) : AllNodes GoodNode (numsT .setl (s.sort (· ≤ ·))) := by
  refine .mk ⟨⟨?_, ?_⟩, fun _ => rfl⟩ ?_
  · simp [numsT, RTree.kids, numT, RTree.lab]
  · simp only [numsT, RTree.kids, List.map_map]
    have : (RTree.val ∘ numT) = id := by funext n; rfl
    rw [this, List.map_id]
    exact (Finset.sortedLT_sort s).pairwise
  · simp only [numsT, List.mem_map]
    rintro c ⟨n, _, rfl⟩
    exact good_numT n

/-- Local conditions hold in the tree of an access pattern. -/
theorem good_patT (p : AccessPattern) : AllNodes GoodNode (patT p) := by
  refine .mk ⟨?_, fun _ => rfl⟩ ?_
  · exact ⟨_, _, rfl, rfl, rfl⟩
  · simp only [patT, List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl) <;> exact good_setT _

/-- No `root` label in the tree of an access pattern. -/
theorem nonroot_patT (p : AccessPattern) : AllNodes (fun s => s.lab ≠ .root) (patT p) := by
  refine .mk (by simp [patT, RTree.lab]) ?_
  simp only [patT, List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl) <;> exact nonroot_numsT _ (by simp) _

/-- Local conditions hold in the tree of an external predicate. -/
theorem good_xpT (p : ExtPred) : AllNodes GoodNode (xpT p) := by
  refine .mk ⟨?_, fun _ => rfl⟩ ?_
  · exact ⟨_, _, rfl, rfl, rfl⟩
  · simp only [xpT, List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl)
    · exact good_numT _
    · refine .mk ⟨?_, fun _ => rfl⟩ ?_
      · simp [spec, SpecOK, RTree.kids, Cls.holds, patT, RTree.lab]
      · simp only [List.mem_map]
        rintro c ⟨q, _, rfl⟩
        exact good_patT q

/-- No `root` label in the tree of an external predicate. -/
theorem nonroot_xpT (p : ExtPred) : AllNodes (fun s => s.lab ≠ .root) (xpT p) := by
  refine .mk (by simp [xpT, RTree.lab]) ?_
  simp only [xpT, List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl)
  · exact nonroot_numT _
  · refine .mk (by simp [RTree.lab]) ?_
    simp only [List.mem_map]
    rintro c ⟨q, _, rfl⟩
    exact nonroot_patT q

/-- Expression trees have expression labels. -/
theorem exprT_lab (e : Expr) : isExprLbl (exprT e).lab = true := by
  cases e <;> rfl

/-- Local conditions hold in the tree of an expression. -/
theorem good_exprT (e : Expr) : AllNodes GoodNode (exprT e) := by
  induction e with
  | rel r => exact .mk ⟨⟨_, rfl, rfl⟩, fun _ => rfl⟩ (by simp [exprT, good_numT])
  | ext r => exact .mk ⟨⟨_, rfl, rfl⟩, fun _ => rfl⟩ (by simp [exprT, good_numT])
  | const a =>
    exact .mk ⟨⟨_, rfl, rfl⟩, fun _ => rfl⟩ (by simp [exprT, good_numsT .numl (by simp)])
  | union e f he hf =>
    refine .mk ?_ (by simp [exprT, he, hf])
    exact ⟨⟨_, _, rfl, exprT_lab e, exprT_lab f⟩, fun _ => rfl⟩
  | diff e f he hf =>
    refine .mk ?_ (by simp [exprT, he, hf])
    exact ⟨⟨_, _, rfl, exprT_lab e, exprT_lab f⟩, fun _ => rfl⟩
  | prod e f he hf =>
    refine .mk ?_ (by simp [exprT, he, hf])
    exact ⟨⟨_, _, rfl, exprT_lab e, exprT_lab f⟩, fun _ => rfl⟩
  | sel i j e he =>
    refine .mk ?_ (by simp [exprT, he, good_numT])
    exact ⟨⟨_, _, _, rfl, rfl, rfl, exprT_lab e⟩, fun _ => rfl⟩
  | proj s e he =>
    refine .mk ?_ (by simp [exprT, he, good_numsT .numl (by simp)])
    exact ⟨⟨_, _, rfl, rfl, exprT_lab e⟩, fun _ => rfl⟩

/-- No `root` label in the tree of an expression. -/
theorem nonroot_exprT (e : Expr) : AllNodes (fun s => s.lab ≠ .root) (exprT e) := by
  induction e with
  | rel r => exact .mk (by simp [exprT, RTree.lab]) (by simp [exprT, nonroot_numT])
  | ext r => exact .mk (by simp [exprT, RTree.lab]) (by simp [exprT, nonroot_numT])
  | const a =>
    exact .mk (by simp [exprT, RTree.lab]) (by simp [exprT, nonroot_numsT .numl (by simp)])
  | union e f he hf => exact .mk (by simp [exprT, RTree.lab]) (by simp [exprT, he, hf])
  | diff e f he hf => exact .mk (by simp [exprT, RTree.lab]) (by simp [exprT, he, hf])
  | prod e f he hf => exact .mk (by simp [exprT, RTree.lab]) (by simp [exprT, he, hf])
  | sel i j e he => exact .mk (by simp [exprT, RTree.lab]) (by simp [exprT, he, nonroot_numT])
  | proj s e he =>
    refine .mk ?_ ?_
    · simp [exprT, RTree.lab]
    · simp [exprT, he, nonroot_numsT .numl (by simp)]

/-- Local conditions hold in the tree of an instance. -/
theorem good_instT (x : Instance) : AllNodes GoodNode (instT x) := by
  refine .mk ⟨⟨_, _, _, rfl, rfl, rfl, exprT_lab _⟩, fun _ => rfl⟩ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl | rfl)
  · exact good_numsT _ (by simp) _
  · refine .mk ⟨?_, fun _ => rfl⟩ ?_
    · simp [spec, SpecOK, RTree.kids, Cls.holds, xpT, RTree.lab]
    · simp only [List.mem_map]
      rintro c ⟨q, _, rfl⟩
      exact good_xpT q
  · exact good_exprT _

/-- The `root` label only labels the root. -/
theorem nonroot_instT (x : Instance) : ∀ c ∈ (instT x).kids, AllNodes (fun s => s.lab ≠ .root) c := by
  simp only [instT, RTree.kids, List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl | rfl)
  · exact nonroot_numsT _ (by simp) _
  · refine .mk (by simp [RTree.lab]) ?_
    simp only [List.mem_map]
    rintro c ⟨q, _, rfl⟩
    exact nonroot_xpT q
  · exact nonroot_exprT _


/-! ### The sentence -/


/-- The formula: `x` carries a label of the class. -/
noncomputable def clsF {α : Type} : Cls → α → L.Formula α
  | .is l, x => (labR l).formula₁ (Term.var x)
  | .expr, x => Formula.iSup
      (fun m : {m : Lbl // isExprLbl m = true} => (labR m.1).formula₁ (Term.var x))

/-- The formula: the value of `y` is smaller than that of `z` (at the highest
position where their bits differ, `z` has a set bit and `y` has not). -/
noncomputable def numLtF {α : Type} (y z : α) : L.Formula α :=
  fo%[y, z] ∃ p, posR(p) ∧ ¬ bitR(y, p) ∧ bitR(z, p) ∧
    ∀ q, posR(q) ∧ ltR(p, q) → (bitR(y, q) ↔ bitR(z, q))

set_option linter.unusedVariables false in
/-- The formula: the children of `x` have the shape. -/
noncomputable def shapeF {α : Type} : Shape → α → L.Formula α
  | .leaf, x => fo%[x] ∀ y, ¬ parR(x, y)
  | .one a, x => fo%[x] ∃ c, parR(x, c) ∧ (clsF a)⟨c⟩ ∧ ∀ y, parR(x, y) → y ≐ c
  | .two a b, x => fo%[x] ∃ c, ∃ d, parR(x, c) ∧ parR(x, d) ∧ ltR(c, d) ∧ (clsF a)⟨c⟩ ∧
      (clsF b)⟨d⟩ ∧ ∀ y, parR(x, y) → y ≐ c ∨ y ≐ d
  | .three a b e, x => fo%[x] ∃ c, ∃ d, ∃ f, parR(x, c) ∧ parR(x, d) ∧ parR(x, f) ∧
      ltR(c, d) ∧ ltR(d, f) ∧ (clsF a)⟨c⟩ ∧ (clsF b)⟨d⟩ ∧ (clsF e)⟨f⟩ ∧
      ∀ y, parR(x, y) → y ≐ c ∨ y ≐ d ∨ y ≐ f
  | .many a, x => fo%[x] ∀ y, parR(x, y) → (clsF a)⟨y⟩
  | .sorted, x => fo%[x] (∀ y, parR(x, y) → (labR Lbl.num)(y)) ∧
      ∀ y, ∀ z, parR(x, y) ∧ parR(x, z) ∧ ltR(y, z) → numLtF⟨y, z⟩

section Sem
variable {A : Type} [L.Structure A]

/-- Meaning of `clsF`. -/
def ClsR : Cls → A → Prop
  | .is l, a => Lab l a
  | .expr, a => ∃ m : {m : Lbl // isExprLbl m = true}, Lab m.1 a

/-- Meaning of `numLtF`. -/
def NumLt (y z : A) : Prop :=
  ∃ p, Pos p ∧ ¬ Bit y p ∧ Bit z p ∧ ∀ q, Pos q ∧ Lt p q → (Bit y q ↔ Bit z q)

/-- Meaning of `shapeF`. -/
def ShapeR : Shape → A → Prop
  | .leaf, x => ∀ y, ¬ Par x y
  | .one a, x => ∃ c, Par x c ∧ ClsR a c ∧ ∀ y, Par x y → y = c
  | .two a b, x => ∃ c d, Par x c ∧ Par x d ∧ Lt c d ∧ ClsR a c ∧ ClsR b d ∧
      ∀ y, Par x y → y = c ∨ y = d
  | .three a b e, x => ∃ c d f, Par x c ∧ Par x d ∧ Par x f ∧ Lt c d ∧ Lt d f ∧ ClsR a c ∧
      ClsR b d ∧ ClsR e f ∧ ∀ y, Par x y → y = c ∨ y = d ∨ y = f
  | .many a, x => ∀ y, Par x y → ClsR a y
  | .sorted, x => (∀ y, Par x y → Lab .num y) ∧ ∀ y z, Par x y ∧ Par x z ∧ Lt y z → NumLt y z

/-- Meaning of `clsF`. -/
theorem realize_clsF {α : Type} (a : Cls) (x : α) (v : α → A) :
    (clsF a x).Realize v ↔ ClsR a (v x) := by
  cases a <;> simp only [clsF, ClsR, Sentence.Realize,
  Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp, Formula.realize_inf,
  Formula.realize_sup, Formula.realize_not, Formula.realize_iff, Formula.realize_rel₁,
  Formula.realize_rel₂, Formula.realize_equal, Formula.realize_iSup, Formula.realize_iInf,
  Term.realize_var, Sum.elim_inl, Sum.elim_inr, forall_fin1, exists_fin1,
  Lt, Pos, Lab, Bit, Par]

/-- Meaning of `numLtF`. -/
theorem realize_numLtF {α : Type} (y z : α) (v : α → A) :
    (numLtF y z).Realize v ↔ NumLt (v y) (v z) := by
  simp only [numLtF, NumLt, Sentence.Realize,
  Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp, Formula.realize_inf,
  Formula.realize_sup, Formula.realize_not, Formula.realize_iff, Formula.realize_rel₁,
  Formula.realize_rel₂, Formula.realize_equal, Formula.realize_iSup, Formula.realize_iInf,
  Term.realize_var, Sum.elim_inl, Sum.elim_inr, forall_fin1, exists_fin1,
  Lt, Pos, Lab, Bit, Par]

/-- Meaning of `shapeF`. -/
theorem realize_shapeF {α : Type} (sh : Shape) (x : α) (v : α → A) :
    (shapeF sh x).Realize v ↔ ShapeR sh (v x) := by
  cases sh <;> simp only [shapeF, ShapeR, realize_clsF, realize_numLtF, Sentence.Realize,
  Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp, Formula.realize_inf,
  Formula.realize_sup, Formula.realize_not, Formula.realize_iff, Formula.realize_rel₁,
  Formula.realize_rel₂, Formula.realize_equal, Formula.realize_iSup, Formula.realize_iInf,
  Term.realize_var, Sum.elim_inl, Sum.elim_inr, forall_fin1, exists_fin1,
  Lt, Pos, Lab, Bit, Par]

/-- Unfold the realization of a sentence of this file. -/
macro "fo_simp" : tactic => `(tactic| simp only [realize_shapeF, Sentence.Realize,
  Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp, Formula.realize_inf,
  Formula.realize_sup, Formula.realize_not, Formula.realize_iff, Formula.realize_rel₁,
  Formula.realize_rel₂, Formula.realize_equal, Formula.realize_iSup, Formula.realize_iInf,
  Term.realize_var, Sum.elim_inl, Sum.elim_inr, forall_fin1, exists_fin1,
  Lt, Pos, Lab, Bit, Par])

end Sem


/-- `lt` is a strict linear order. -/
noncomputable def ordS : L.Sentence :=
  fo% (∀ x, ¬ ltR(x, x)) ∧ (∀ x, ∀ y, ∀ z, ltR(x, y) ∧ ltR(y, z) → ltR(x, z)) ∧
    (∀ x, ∀ y, ltR(x, y) ∨ x ≐ y ∨ ltR(y, x))

/-- Every element is a bit position or carries a label, positions carry no
label, and no element carries two labels. -/
noncomputable def partS : L.Sentence :=
  fo% ∀ x, (posR(x) ∨ ⋁ l : Lbl, (labR l)(x)) ∧ (posR(x) → ⋀ l : Lbl, ¬ (labR l)(x)) ∧
    ⋀ p : {p : Lbl × Lbl // p.1 ≠ p.2}, ¬ ((labR p.1.1)(x) ∧ (labR p.1.2)(x))

/-- Nodes come before bit positions. -/
noncomputable def tokS : L.Sentence :=
  fo% ∀ x, ∀ y, ¬ posR(x) ∧ posR(y) → ltR(x, y)

/-- Bits go from `num` nodes to positions. -/
noncomputable def bitS : L.Sentence :=
  fo% ∀ x, ∀ y, bitR(x, y) → (labR Lbl.num)(x) ∧ posR(y)

/-- The last position is used by some value. -/
noncomputable def canonS : L.Sentence :=
  fo% ∀ p, posR(p) → (∃ q, posR(q) ∧ ltR(p, q)) ∨ (∃ x, bitR(x, p))

/-- Parent pointers go from a node to a later node. -/
noncomputable def parS : L.Sentence :=
  fo% ∀ x, ∀ y, parR(x, y) → ¬ posR(x) ∧ ¬ posR(y) ∧ ltR(x, y)

/-- A node is the root exactly when it has no parent, and the root is the
first element. -/
noncomputable def rootS : L.Sentence :=
  fo% ∀ y, (¬ posR(y) → ((labR Lbl.root)(y) ↔ ¬ ∃ x, parR(x, y))) ∧
    ((labR Lbl.root)(y) → ∀ z, ¬ ltR(z, y))

/-- Every node has at most one parent. -/
noncomputable def uniqS : L.Sentence :=
  fo% ∀ x, ∀ x', ∀ y, parR(x, y) ∧ parR(x', y) → x ≐ x'

/-- No two parent arcs cross: the nodes between a parent and its child descend
from the parent (preorder). -/
noncomputable def nestS : L.Sentence :=
  fo% ∀ x, ∀ y, ∀ z, ∀ w, parR(x, y) ∧ ltR(x, z) ∧ ltR(z, y) ∧ parR(w, z) → ¬ ltR(w, x)

/-- The children of each node have the shape its label prescribes. -/
noncomputable def kidsS : L.Sentence :=
  fo% ∀ x, ⋀ l : Lbl, (labR l)(x) → (shapeF (spec l))⟨x⟩

/-- Well-formedness: the conjunction of the conditions above. -/
noncomputable def wfSentence : L.Sentence :=
  ordS ⊓ partS ⊓ tokS ⊓ bitS ⊓ canonS ⊓ parS ⊓ rootS ⊓ uniqS ⊓ nestS ⊓ kidsS

/-- The well-formed structures. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

/-- Meaning of `wfSentence`. -/
structure WFProp (A : Type) [L.Structure A] : Prop where
  irrefl : ∀ x : A, ¬ Lt x x
  trans : ∀ x y z : A, Lt x y ∧ Lt y z → Lt x z
  total : ∀ x y : A, Lt x y ∨ x = y ∨ Lt y x
  part : ∀ x : A, (Pos x ∨ ∃ l, Lab l x) ∧ (Pos x → ∀ l, ¬ Lab l x) ∧
    ∀ p : {p : Lbl × Lbl // p.1 ≠ p.2}, ¬ (Lab p.1.1 x ∧ Lab p.1.2 x)
  tok : ∀ x y : A, ¬ Pos x ∧ Pos y → Lt x y
  bit : ∀ x y : A, Bit x y → Lab .num x ∧ Pos y
  canon : ∀ p : A, Pos p → (∃ q, Pos q ∧ Lt p q) ∨ ∃ x, Bit x p
  par : ∀ x y : A, Par x y → ¬ Pos x ∧ ¬ Pos y ∧ Lt x y
  root : ∀ y : A, (¬ Pos y → (Lab .root y ↔ ¬ ∃ x, Par x y)) ∧ (Lab .root y → ∀ z, ¬ Lt z y)
  uniq : ∀ x x' y : A, Par x y ∧ Par x' y → x = x'
  nest : ∀ x y z w : A, Par x y ∧ Lt x z ∧ Lt z y ∧ Par w z → ¬ Lt w x
  kids : ∀ x : A, ∀ l, Lab l x → ShapeR (spec l) x

/-- Meaning of `wfSentence`. -/
theorem realize_wfSentence {A : Type} [L.Structure A] : A ⊨ wfSentence ↔ WFProp A := by
  have e : A ⊨ wfSentence ↔ (A ⊨ ordS ∧ A ⊨ partS ∧ A ⊨ tokS ∧ A ⊨ bitS ∧ A ⊨ canonS ∧
      A ⊨ parS ∧ A ⊨ rootS ∧ A ⊨ uniqS ∧ A ⊨ nestS ∧ A ⊨ kidsS) := by
    simp only [wfSentence, Sentence.Realize, Formula.realize_inf]
    tauto
  rw [e]
  simp only [ordS, partS, tokS, bitS, canonS, parS, rootS, uniqS, nestS, kidsS]
  fo_simp
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩


/-! ### Encoded structures are well formed -/

section EncSem

variable {i : Instance}

/-- The position of an element of an encoded structure. -/
def ix (a : encoding.Univ i) : ℕ := (toFin i a).val

/-- Positions are in range. -/
theorem ix_lt (a : encoding.Univ i) : ix a < N i := (toFin i a).isLt

/-- Positions determine elements. -/
theorem ix_inj {a b : encoding.Univ i} (h : ix a = ix b) : a = b :=
  (toFin i).injective (Fin.ext h)

/-- The element at a position. -/
def mkU (i : Instance) (n : ℕ) (h : n < N i) : encoding.Univ i := (toFin i).symm ⟨n, h⟩

/-- Position of `mkU`. -/
@[simp] theorem ix_mkU (n : ℕ) (h : n < N i) : ix (mkU i n h) = n := rfl

/-- Relations of encoded structures. -/
theorem enc_rel {k : ℕ} (R : L.Relations k) (v : Fin k → encoding.Univ i) :
    RelMap R v ↔ encRel i R v = true := Iff.rfl

/-- The order of an encoded structure. -/
theorem enc_lt (a b : encoding.Univ i) : Lt a b ↔ ix a < ix b := by
  show encRel i Rel.lt ![a, b] = true ↔ _
  simp only [encRel, decide_eq_true_eq]; rfl

/-- The positions of an encoded structure. -/
theorem enc_pos (a : encoding.Univ i) : Pos a ↔ T i ≤ ix a := by
  show encRel i Rel.pos ![a] = true ↔ _
  simp only [encRel, decide_eq_true_eq]; rfl

/-- The labels of an encoded structure. -/
theorem enc_lab (l : Lbl) (a : encoding.Univ i) :
    Lab l a ↔ ∃ c, cellOf i (ix a) = some c ∧ c.lab = l := by
  simp only [Lab, enc_rel, labR, encRel]
  change (((cellOf i (ix a)).map (fun c => decide (c.lab = l))).getD false = true) ↔ _
  cases cellOf i (ix a) <;> simp

/-- The bits of an encoded structure. -/
theorem enc_bit (a b : encoding.Univ i) :
    Bit a b ↔ T i ≤ ix b ∧ ∃ c, cellOf i (ix a) = some c ∧ c.val.testBit (ix b - T i) = true := by
  simp only [Bit, enc_rel, bitR, encRel]
  change (decide (T i ≤ ix b) && ((cellOf i (ix a)).map
    (fun c => c.val.testBit (ix b - T i))).getD false) = true ↔ _
  cases cellOf i (ix a) <;> simp

/-- The parent relation of an encoded structure. -/
theorem enc_par (a b : encoding.Univ i) :
    Par a b ↔ ∃ c, cellOf i (ix b) = some c ∧ c.par = some (ix a) := by
  simp only [Par, enc_rel, parR, encRel]
  change (((cellOf i (ix b)).map (fun c => decide (c.par = some (ix a)))).getD false = true) ↔ _
  cases cellOf i (ix b) <;> simp

end EncSem


/-- Positions before `T` hold nodes. -/
theorem cell_some (i : Instance) (y : ℕ) (h : y < T i) : ∃ c, cellOf i y = some c :=
  Option.isSome_iff_exists.1 ((look_isSome _ 0 none y).2 ⟨Nat.zero_le _, by simpa [T] using h⟩)

/-- Positions from `T` on hold no node. -/
theorem cell_none (i : Instance) (y : ℕ) (h : T i ≤ y) : cellOf i y = none :=
  look_none _ 0 none y (Or.inr (by simpa [T] using h))

/-- Nodes are before `T`. -/
theorem cell_lt (i : Instance) (y : ℕ) (c : Cell) (h : cellOf i y = some c) : y < T i := by
  by_contra hc
  rw [cell_none i y (by omega)] at h
  cases h

/-- Every node is the root of a subtree. -/
theorem cell_at (i : Instance) (y : ℕ) (c : Cell) (h : cellOf i y = some c) :
    ∃ s q, At (instT i) 0 none s y q ∧ c = ⟨s.lab, s.val, q⟩ := by
  have := cell_lt i y c h
  obtain ⟨s, q, hs⟩ := At.cover (instT i) 0 none y (Nat.zero_le _) (by simpa [T] using this)
  refine ⟨s, q, hs, ?_⟩
  have := hs.look_at
  unfold cellOf at h
  rw [h] at this
  exact Option.some.inj this

/-- Subtrees of the tree of an instance satisfy the local conditions. -/
theorem cell_good (i : Instance) {s : RTree} {y : ℕ} {q : Option ℕ}
    (h : At (instT i) 0 none s y q) : AllNodes GoodNode s :=
  h.allNodes (good_instT i)

/-- The root label is at position `0` only. -/
theorem root_iff (i : Instance) {s : RTree} {y : ℕ} {q : Option ℕ}
    (h : At (instT i) 0 none s y q) : s.lab = .root ↔ y = 0 := by
  have hk := nonroot_instT i
  generalize ht : instT i = t at h hk
  unfold instT at ht
  cases h with
  | self => subst ht; simp [RTree.lab]
  | child k hk' h' =>
    cases ht
    have := (h'.allNodes (hk _ (List.getElem_mem hk'))).head
    obtain ⟨b1, _⟩ := h'.bounds
    constructor
    · intro h; exact absurd h this
    · intro h; omega

/-- A positive maximum is attained. -/
theorem foldr_max_attained {α : Type} (l : List α) (f : α → ℕ) (h : 0 < (l.map f).foldr max 0) :
    ∃ a ∈ l, f a = (l.map f).foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons] at h ⊢
    rcases le_total (f a) ((l.map f).foldr max 0) with hle | hle
    · rw [max_eq_right hle]
      obtain ⟨b, hb, hb'⟩ := ih (by rw [max_eq_right hle] at h; exact h)
      exact ⟨b, by simp [hb], hb'⟩
    · rw [max_eq_left hle]
      exact ⟨a, by simp, rfl⟩

/-- The largest binary length is attained. -/
theorem mb_attained : ∀ (t : RTree) (o : ℕ) (p : Option ℕ), 0 < t.mb →
    ∃ s x q, At t o p s x q ∧ Nat.size s.val = t.mb := by
  intro t
  induction t using RTree.ind with
  | h l v cs ih =>
    intro o p hpos
    simp only [RTree.mb] at hpos ⊢
    rcases le_total ((cs.map RTree.mb).foldr max 0) (Nat.size v) with hle | hle
    · exact ⟨_, _, _, At.self _ _ _, by simp [RTree.val, max_eq_left hle]⟩
    · rw [max_eq_right hle] at hpos ⊢
      obtain ⟨c, hc, hcm⟩ := foldr_max_attained cs RTree.mb hpos
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hc
      obtain ⟨s, x, q, hs, hsz⟩ := ih _ hc (o + 1 + offs cs k) (some o) (by omega)
      exact ⟨s, x, q, At.child k hk hs, by rw [hsz, hcm]⟩

/-- The highest bit of a positive number is set. -/
theorem testBit_size_pred (v : ℕ) (h : 0 < v) : v.testBit (Nat.size v - 1) = true := by
  have hs : 0 < Nat.size v := Nat.size_pos.2 h
  have h1 : 2 ^ (Nat.size v - 1) ≤ v := Nat.lt_size.1 (by omega)
  have h2 : v < 2 ^ (Nat.size v - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hs]; exact Nat.lt_size_self v
  have hq : v / 2 ^ (Nat.size v - 1) = 1 := by
    have hp : 0 < 2 ^ (Nat.size v - 1) := by positivity
    have e1 : 1 ≤ v / 2 ^ (Nat.size v - 1) := (Nat.le_div_iff_mul_le hp).2 (by omega)
    have e2 : v / 2 ^ (Nat.size v - 1) < 2 := (Nat.div_lt_iff_lt_mul hp).2 (by linarith)
    omega
  rw [Nat.testBit_eq_decide_div_mod_eq, hq]
  rfl

/-- At the highest bit where `a < b` differ, `b` has a set bit and `a` has not. -/
theorem bits_lt (a b : ℕ) (h : a < b) : ∃ m, a.testBit m = false ∧ b.testBit m = true ∧
    ∀ j, m < j → a.testBit j = b.testBit j := by
  have hne : a ^^^ b ≠ 0 := by
    intro h0
    have : a = b := Nat.eq_of_testBit_eq fun j => by
      have := congrArg (fun n => n.testBit j) h0
      simp only [Nat.testBit_xor, Nat.zero_testBit] at this
      revert this; cases a.testBit j <;> cases b.testBit j <;> simp
    omega
  obtain ⟨m, hm, hm'⟩ := Nat.exists_most_significant_bit hne
  have hj : ∀ j, m < j → a.testBit j = b.testBit j := by
    intro j hj
    have := hm' j hj
    rw [Nat.testBit_xor] at this
    revert this; cases a.testBit j <;> cases b.testBit j <;> simp
  rw [Nat.testBit_xor] at hm
  cases ha : a.testBit m <;> cases hb : b.testBit m <;> rw [ha, hb] at hm <;> simp at hm
  · exact ⟨m, ha, hb, hj⟩
  · exfalso
    have := Nat.lt_of_testBit m hb ha (fun j hjm => (hj j hjm).symm)
    omega


section Kids

variable {i : Instance} {x : encoding.Univ i} {l : Lbl} {v : ℕ} {cs : List RTree} {q : Option ℕ}

/-- Children are in range. -/
theorem kid_lt (h : At (instT i) 0 none (.node l v cs) (ix x) q) (k : ℕ) (hk : k < cs.length) :
    ix x + 1 + offs cs k < N i := by
  have := cell_lt i _ _ (h.kid k hk).look_at
  simp only [N]; omega

/-- The element of the `k`-th child of the subtree at `x`. -/
def kidU (h : At (instT i) 0 none (.node l v cs) (ix x) q) (k : ℕ) (hk : k < cs.length) :
    encoding.Univ i := mkU i (ix x + 1 + offs cs k) (kid_lt h k hk)

/-- The elements pointing to `x` are its children. -/
theorem par_kid_iff (h : At (instT i) 0 none (.node l v cs) (ix x) q) (y : encoding.Univ i) :
    Par x y ↔ ∃ k, ∃ hk : k < cs.length, y = kidU h k hk := by
  rw [enc_par]
  have := h.children (fun a ha => by cases ha) (ix y)
  unfold cellOf
  rw [this]
  constructor
  · rintro ⟨k, hk, e⟩; exact ⟨k, hk, ix_inj (by simp [kidU, e])⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, by simp [kidU]⟩

/-- Labels of children. -/
theorem lab_kid_iff (h : At (instT i) 0 none (.node l v cs) (ix x) q) (k : ℕ)
    (hk : k < cs.length) (m : Lbl) : Lab m (kidU h k hk) ↔ m = cs[k].lab := by
  rw [enc_lab]
  have := (h.kid k hk).look_at
  simp only [kidU, ix_mkU, cellOf, this, Option.some.injEq]
  constructor
  · rintro ⟨c, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨_, rfl, rfl⟩

/-- Bits of children. -/
theorem bit_kid_iff (h : At (instT i) 0 none (.node l v cs) (ix x) q) (k : ℕ)
    (hk : k < cs.length) (p : encoding.Univ i) :
    Bit (kidU h k hk) p ↔ T i ≤ ix p ∧ cs[k].val.testBit (ix p - T i) = true := by
  rw [enc_bit]
  have := (h.kid k hk).look_at
  simp only [kidU, ix_mkU, cellOf, this, Option.some.injEq]
  constructor
  · rintro ⟨h1, c, rfl, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, _, rfl, h2⟩

/-- Children are ordered by index. -/
theorem lt_kid_iff (h : At (instT i) 0 none (.node l v cs) (ix x) q) (k k' : ℕ)
    (hk : k < cs.length) (hk' : k' < cs.length) :
    Lt (kidU h k hk) (kidU h k' hk') ↔ k < k' := by
  rw [enc_lt]
  simp only [kidU, ix_mkU]
  constructor
  · intro hlt
    by_contra hc
    have := offs_mono cs (show k' ≤ k by omega)
    omega
  · intro hlt
    have := offs_strict cs hlt (by omega)
    omega

/-- Classes of children. -/
theorem cls_kid (h : At (instT i) 0 none (.node l v cs) (ix x) q) (k : ℕ)
    (hk : k < cs.length) (a : Cls) (ha : a.holds cs[k].lab) : ClsR a (kidU h k hk) := by
  cases a with
  | is m => exact (lab_kid_iff h k hk m).2 ha.symm
  | expr => exact ⟨⟨cs[k].lab, ha⟩, (lab_kid_iff h k hk _).2 rfl⟩

/-- The children of a node of an encoded structure have the shape of the
corresponding subtree. -/
theorem shape_sound (h : At (instT i) 0 none (.node l v cs) (ix x) q) (sh : Shape)
    (hs : SpecOK sh cs) : ShapeR sh x := by
  have hpar := par_kid_iff h
  cases sh with
  | leaf =>
    simp only [SpecOK] at hs
    subst hs
    intro y hy
    obtain ⟨k, hk, _⟩ := (hpar y).1 hy
    simp at hk
  | one a =>
    obtain ⟨c, rfl, hc⟩ := hs
    refine ⟨kidU h 0 (by simp), (hpar _).2 ⟨0, by simp, rfl⟩, cls_kid h 0 (by simp) a hc, ?_⟩
    intro y hy
    obtain ⟨k, hk, rfl⟩ := (hpar y).1 hy
    obtain rfl : k = 0 := by simpa using hk
    rfl
  | two a b =>
    obtain ⟨c, d, rfl, hc, hd⟩ := hs
    refine ⟨kidU h 0 (by simp), kidU h 1 (by simp), (hpar _).2 ⟨0, by simp, rfl⟩,
      (hpar _).2 ⟨1, by simp, rfl⟩, (lt_kid_iff h 0 1 _ _).2 (by omega),
      cls_kid h 0 (by simp) a hc, cls_kid h 1 (by simp) b hd, ?_⟩
    intro y hy
    obtain ⟨k, hk, rfl⟩ := (hpar y).1 hy
    simp only [List.length_cons, List.length_nil] at hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  | three a b e =>
    obtain ⟨c, d, f, rfl, hc, hd, hf⟩ := hs
    refine ⟨kidU h 0 (by simp), kidU h 1 (by simp), kidU h 2 (by simp),
      (hpar _).2 ⟨0, by simp, rfl⟩, (hpar _).2 ⟨1, by simp, rfl⟩, (hpar _).2 ⟨2, by simp, rfl⟩,
      (lt_kid_iff h 0 1 _ _).2 (by omega), (lt_kid_iff h 1 2 _ _).2 (by omega),
      cls_kid h 0 (by simp) a hc, cls_kid h 1 (by simp) b hd, cls_kid h 2 (by simp) e hf, ?_⟩
    intro y hy
    obtain ⟨k, hk, rfl⟩ := (hpar y).1 hy
    simp only [List.length_cons, List.length_nil] at hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  | many a =>
    intro y hy
    obtain ⟨k, hk, rfl⟩ := (hpar y).1 hy
    exact cls_kid h k hk a (hs _ (List.getElem_mem hk))
  | sorted =>
    obtain ⟨hnum, hsort⟩ := hs
    refine ⟨fun y hy => ?_, fun y z ⟨hy, hz, hyz⟩ => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := (hpar y).1 hy
      exact (lab_kid_iff h k hk _).2 (hnum _ (List.getElem_mem hk)).symm
    · obtain ⟨k, hk, rfl⟩ := (hpar y).1 hy
      obtain ⟨k', hk', rfl⟩ := (hpar z).1 hz
      have hkk := (lt_kid_iff h k k' hk hk').1 hyz
      have hv : cs[k].val < cs[k'].val := by
        have := List.pairwise_iff_getElem.1 hsort k k' (by simpa using hk) (by simpa using hk') hkk
        simpa using this
      have hbound : cs[k'].val < 2 ^ B i := by
        have := look_val_lt _ _ _ (h.kid k' hk').look_at
        simpa [B] using this
      obtain ⟨m, hm1, hm2, hm3⟩ := bits_lt _ _ hv
      have hmB : m < B i := by
        by_contra hc
        have : cs[k'].val < 2 ^ m :=
          lt_of_lt_of_le hbound (Nat.pow_le_pow_right (by norm_num) (by omega))
        rw [Nat.testBit_eq_false_of_lt this] at hm2
        cases hm2
      refine ⟨mkU i (T i + m) (by simp only [N]; omega), ?_, ?_, ?_, ?_⟩
      · rw [enc_pos]; simp
      · rw [bit_kid_iff]; simp [hm1]
      · rw [bit_kid_iff]; simp [hm2]
      · rintro p ⟨hp1, hp2⟩
        rw [enc_pos] at hp1
        rw [enc_lt, ix_mkU] at hp2
        rw [bit_kid_iff, bit_kid_iff, hm3 _ (by omega)]

end Kids


/-- Encoded structures satisfy `WFProp`. -/
theorem wfProp_enc (i : Instance) : WFProp (encoding.Univ i) where
  irrefl x := by rw [enc_lt]; omega
  trans x y z h := by rw [enc_lt, enc_lt] at h; rw [enc_lt]; omega
  total x y := by
    simp only [enc_lt]
    rcases lt_trichotomy (ix x) (ix y) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (ix_inj h))
    · exact Or.inr (Or.inr h)
  part x := by
    simp only [enc_pos, enc_lab]
    refine ⟨?_, ?_, ?_⟩
    · by_cases hx : T i ≤ ix x
      · exact Or.inl hx
      · obtain ⟨c, hc⟩ := cell_some i (ix x) (by omega)
        exact Or.inr ⟨c.lab, c, hc, rfl⟩
    · rintro hx l ⟨c, hc, _⟩
      rw [cell_none i _ hx] at hc
      cases hc
    · rintro ⟨⟨l, m⟩, hlm⟩ ⟨⟨c, hc, rfl⟩, ⟨c', hc', rfl⟩⟩
      rw [hc] at hc'
      cases hc'
      exact hlm rfl
  tok x y h := by
    rw [enc_pos, enc_pos] at h; rw [enc_lt]; omega
  bit x y h := by
    rw [enc_bit] at h
    obtain ⟨h1, c, hc, hb⟩ := h
    refine ⟨?_, (enc_pos y).2 h1⟩
    rw [enc_lab]
    refine ⟨c, hc, ?_⟩
    by_contra hne
    obtain ⟨s, q, hs, rfl⟩ := cell_at i _ _ hc
    have := (cell_good i hs).head.2 hne
    simp only at hb
    rw [this, Nat.zero_testBit] at hb
    cases hb
  canon p hp := by
    rw [enc_pos] at hp
    by_cases hlast : ix p + 1 < N i
    · exact Or.inl ⟨mkU i (ix p + 1) hlast, (enc_pos _).2 (by simp; omega),
        (enc_lt _ _).2 (by simp)⟩
    · right
      have hpN := ix_lt p
      have hB : 0 < (instT i).mb := by simp only [N, B] at hpN hlast; omega
      obtain ⟨s, y, q, hs, hsz⟩ := mb_attained (instT i) 0 none hB
      have hy : y < N i := by
        have := cell_lt i y _ hs.look_at
        simp only [N]; omega
      refine ⟨mkU i y hy, (enc_bit _ _).2 ⟨hp, ⟨s.lab, s.val, q⟩, hs.look_at, ?_⟩⟩
      have hv : 0 < s.val := by
        by_contra h0
        have : s.val = 0 := by omega
        rw [this] at hsz; simp at hsz; omega
      have : ix p - T i = Nat.size s.val - 1 := by
        rw [hsz]; simp only [N, B] at hpN hlast; omega
      rw [this]
      exact testBit_size_pred _ hv
  par x y h := by
    rw [enc_par] at h
    obtain ⟨c, hc, hpar⟩ := h
    have hyT := cell_lt i _ _ hc
    rcases look_par _ 0 none _ c hc with ⟨_, h2⟩ | ⟨_, a, h2, _, h4⟩
    · rw [hpar] at h2; cases h2
    · rw [hpar] at h2; cases h2
      simp only [enc_pos, enc_lt]
      omega
  root y := by
    constructor
    · intro hy
      rw [enc_pos] at hy
      obtain ⟨c, hc⟩ := cell_some i (ix y) (by omega)
      obtain ⟨s, q, hs, rfl⟩ := cell_at i _ _ hc
      have hr := root_iff i hs
      rw [enc_lab]
      simp only [hc, Option.some.injEq, exists_eq_left', hr]
      constructor
      · intro h0 ⟨x, hx⟩
        rw [enc_par, hc] at hx
        obtain ⟨c', hc', hp⟩ := hx
        cases hc'
        rcases look_par _ 0 none _ _ hs.look_at with ⟨_, h2⟩ | ⟨h1, _⟩
        · simp only at hp h2; rw [hp] at h2; cases h2
        · omega
      · intro hno
        by_contra hne
        rcases look_par _ 0 none _ _ hs.look_at with ⟨h1, _⟩ | ⟨h1, a, h2, _, h4⟩
        · exact hne h1
        · apply hno
          refine ⟨mkU i a (by have := ix_lt y; omega), ?_⟩
          rw [enc_par, hc]
          exact ⟨_, rfl, by simpa using h2⟩
    · intro hy z hz
      rw [enc_lab] at hy
      obtain ⟨c, hc, hl⟩ := hy
      obtain ⟨s, q, hs, rfl⟩ := cell_at i _ _ hc
      have := (root_iff i hs).1 hl
      rw [enc_lt] at hz
      omega
  uniq x x' y h := by
    obtain ⟨h1, h2⟩ := h
    rw [enc_par] at h1 h2
    obtain ⟨c, hc, hp⟩ := h1
    obtain ⟨c', hc', hp'⟩ := h2
    rw [hc] at hc'
    cases hc'
    rw [hp] at hp'
    exact ix_inj (Option.some.inj hp')
  nest x y z w h := by
    obtain ⟨hxy, hxz, hzy, hwz⟩ := h
    rw [enc_par] at hxy hwz
    rw [enc_lt] at hxz hzy ⊢
    obtain ⟨c, hc, hp⟩ := hxy
    obtain ⟨c', hc', hp'⟩ := hwz
    obtain ⟨cx, hcx⟩ := cell_some i (ix x) (by have := cell_lt i _ _ hc; omega)
    obtain ⟨s, q, hs, rfl⟩ := cell_at i _ _ hcx
    obtain ⟨_, hy2⟩ := hs.par_into (fun a ha => by cases ha) _ c hc _ hp le_rfl
      (by have := s.size_pos; omega)
    have e := hs.look_eq (ix z) (by omega) (by omega)
    unfold cellOf at hc'
    rw [e] at hc'
    rcases look_par _ _ _ _ _ hc' with ⟨h1, _⟩ | ⟨_, a, h2, h3, _⟩
    · omega
    · rw [hp'] at h2; cases h2; omega
  kids x l hl := by
    rw [enc_lab] at hl
    obtain ⟨c, hc, rfl⟩ := hl
    obtain ⟨s, q, hs, rfl⟩ := cell_at i _ _ hc
    obtain ⟨l', v', cs⟩ := s
    exact shape_sound hs _ (cell_good i hs).head.1

/-- Encoded structures are well formed. -/
theorem wf_enc (i : Instance) : wellFormed (encoding.Univ i) :=
  realize_wfSentence.2 (wfProp_enc i)


/-! ## The statement -/

/-- The encoding is faithful for the well-formed instances of `problem`: an
instance is a yes-instance exactly when its encoded structure is well formed
and is a yes-instance of `problem`. -/
theorem faithful : encoding.Faithful IsYes (wellFormed ⊓ problem) := fun i =>
  ⟨fun h => ⟨wf_enc i, (problem_enc i).2 h⟩, fun h => (problem_enc i).1 h.2⟩

/-- The decoding of presented structures into instances. -/
def decoding : Decoding L wellFormed IsYes problem where
  dec := decode
  sound := decode_sound
  total _ _ _ := rfl

/-! ## Tests: the encoder and the decoder run -/

/-- A small instance: `π_{1,1}(R₀) ∪ σ_{1=2}(L₀ × (5))`. -/
def example₁ : Instance :=
  ⟨[2, 1], [⟨2, [⟨{1}, {2}⟩]⟩],
    .union (.proj [1, 1] (.rel 0)) (.sel 1 2 (.prod (.ext 0) (.const [5])))⟩

#guard N example₁ = 32
#guard rel1 (n := N example₁) (fun R v => encoding.relBool example₁ R v) (.lab .root) 0
#guard rel2 (n := N example₁) (fun R v => encoding.relBool example₁ R v) .par 0 1
#guard !rel2 (n := N example₁) (fun R v => encoding.relBool example₁ R v) .par 1 0
#guard (decode (presentEnc example₁)).map (fun x => (N x, (List.range 40).map (cellOf x))) =
  some (N example₁, (List.range 40).map (cellOf example₁))
#guard (decode ⟨3, fun _ _ => false⟩).map (fun x => (N x, (List.range 5).map (cellOf x))) =
  some (N junk, (List.range 5).map (cellOf junk))

end Spec

/-- Proposition 18, item 3, for effective safety: deciding whether an RA
expression is effectively safe is co-RE-hard, on the well-formed structures
encoding instances. -/
def MainStatement : Prop := DescriptiveComplexity.coRE.Hard (Spec.wellFormed ⊓ Spec.problem)
