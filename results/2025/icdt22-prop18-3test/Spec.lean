import Problem
import Coding
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.RecursivelyEnumerable
import DescriptiveComplexity.Syntax

/-!
# Testability of RA expressions, on finite structures

An instance of `Problem` (a database schema, an access schema, and an RA expression) is a finite
labelled ordered tree: one element per node, a unary relation per node label (`Spec.Tok`), a
binary relation `child`, and a linear order `le` on all elements, which orders the children of a
node. Numbers are written in binary (one element per bit, least significant bit first), except
predicate indices, which are capped at the size of the instance and then written in unary (as
the number of `tally` children of the `db`/`ext` node). See `Spec.NOTES.md`.

* `Spec.L`: the vocabulary;
* `Spec.RT`, `Spec.toRT`, `Spec.fromRT`: labelled ordered trees, the serialization of instances
  as trees, and the reading of a tree as an instance;
* `Spec.Rep`: an element of a structure is the root of a given tree;
* `Spec.problem`: the structure is a tree whose decoded instance is a yes-instance;
* `Spec.wfSentence`, `Spec.wellFormed`: the first-order well-formedness condition;
* `Spec.encoding`, `Spec.faithful`, `Spec.decoding`.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-! ## Vocabulary -/

/-- Node labels. -/
inductive Tok
  /-- the root: `[dbSchema, accessSchema, expr]` -/
  | inst
  /-- a list of numbers (children: `num` nodes) -/
  | numList
  /-- the access schema (children: `entry` nodes) -/
  | accList
  /-- an external predicate: `[arity, patterns]` -/
  | entry
  /-- the access patterns of an external predicate (children: `pat` nodes) -/
  | patList
  /-- an access pattern `I ⇝ O`: `[I, O]`, two `numList` nodes -/
  | pat
  /-- a number in binary (children: its bits, least significant first) -/
  | num
  /-- a `0` bit -/
  | b0
  /-- a `1` bit -/
  | b1
  /-- a unit of a unary number -/
  | tally
  /-- `R_r`, `r` being the number of `tally` children -/
  | db
  /-- `L_l`, `l` being the number of `tally` children -/
  | ext
  /-- a constant tuple (children: its values, `num` nodes) -/
  | const
  /-- `E₁ ∪ E₂`: `[E₁, E₂]` -/
  | union
  /-- `E₁ − E₂`: `[E₁, E₂]` -/
  | diff
  /-- `E₁ × E₂`: `[E₁, E₂]` -/
  | prod
  /-- `σ_{i=j}(E)`: `[i, j, E]` -/
  | select
  /-- `π_s(E)`: `[s, E]`, `s` a `numList` node -/
  | proj
  deriving DecidableEq

/-- All the node labels. -/
def allToks : List Tok :=
  [.inst, .numList, .accList, .entry, .patList, .pat, .num, .b0, .b1, .tally, .db, .ext, .const,
    .union, .diff, .prod, .select, .proj]

theorem mem_allToks (t : Tok) : t ∈ allToks := by
  cases t <;> simp [allToks]

/-- Relation symbols: the order `le`, the tree edges `child`, and one label predicate per
label. -/
inductive Rel : ℕ → Type
  /-- `le x y`: the linear order on all elements -/
  | le : Rel 2
  /-- `child x y`: `y` is a child of `x` -/
  | child : Rel 2
  /-- `lab t x`: the node `x` has label `t` -/
  | lab (t : Tok) : Rel 1

/-- The vocabulary of encoded instances. -/
def L : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

instance : L.IsRelational := fun _ => ⟨fun f => Empty.elim f⟩

/-- The order symbol. -/
abbrev leSym : L.Relations 2 := Rel.le
/-- The child symbol. -/
abbrev childSym : L.Relations 2 := Rel.child
/-- The label symbols. -/
abbrev labSym (t : Tok) : L.Relations 1 := Rel.lab t

/-! ## Labelled ordered trees -/

/-- A finite tree whose nodes are labelled by `Tok`, the children of a node being ordered. -/
inductive RT
  | node (t : Tok) (cs : List RT)

/-- The label of the root of a tree. -/
def RT.tok : RT → Tok
  | .node t _ => t

/-- The subtrees of the root of a tree. -/
def RT.cs : RT → List RT
  | .node _ cs => cs

/-! ### Instances as trees -/

/-- A bit. -/
def bitRT (b : Bool) : RT := .node (if b then .b1 else .b0) []

/-- A number in binary, least significant bit first (`0` has no bits). -/
def numRT (n : ℕ) : RT := .node .num (n.bits.map bitRT)

/-- A list of numbers. -/
def numsRT (l : List ℕ) : RT := .node .numList (l.map numRT)

/-- A node with `m` `tally` children: the number `m` in unary. -/
def tallyRT (t : Tok) (m : ℕ) : RT := .node t (List.replicate m (.node .tally []))

/-- An expression, the predicate indices being capped at `B` and written in unary. -/
def exprRT (B : ℕ) : Problem.Expr → RT
  | .db r => tallyRT .db (min r B)
  | .ext l => tallyRT .ext (min l B)
  | .const a => .node .const (a.map numRT)
  | .union e₁ e₂ => .node .union [exprRT B e₁, exprRT B e₂]
  | .diff e₁ e₂ => .node .diff [exprRT B e₁, exprRT B e₂]
  | .prod e₁ e₂ => .node .prod [exprRT B e₁, exprRT B e₂]
  | .select i j e => .node .select [numRT i, numRT j, exprRT B e]
  | .proj s e => .node .proj [numsRT s, exprRT B e]

/-- A finite set of positions, as the list of its elements in increasing order. -/
def finsetRT (s : Finset ℕ) : RT := numsRT (s.sort (· ≤ ·))

/-- An access pattern `I ⇝ O`. -/
def patRT (p : Problem.AccessPattern) : RT := .node .pat [finsetRT p.1, finsetRT p.2]

/-- An external predicate: its arity and its access patterns. -/
def entryRT (le : ℕ × List Problem.AccessPattern) : RT :=
  .node .entry [numRT le.1, .node .patList (le.2.map patRT)]

/-- An instance as a tree; the predicate indices of the expression are capped at the size of
the instance. -/
def toRT (x : Problem.Instance) : RT :=
  .node .inst [numsRT x.dbSchema, .node .accList (x.accessSchema.map entryRT),
    exprRT (Problem.size x) x.expr]

/-! ### Trees as instances -/

/-- The number written by a list of bits, least significant first. -/
def ofBits : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (ofBits bs)

/-- The number written by a `num` node: its children are read as bits (`b1` is `1`, any other
label is `0`). -/
def numOf (t : RT) : ℕ := ofBits (t.cs.map fun c => decide (c.tok = .b1))

/-- The list of numbers written by the children of a node. -/
def numsOf (t : RT) : List ℕ := t.cs.map numOf

/-- The expression written by a tree; a tree of the wrong shape is read as the empty constant
tuple. -/
def exprOf : RT → Problem.Expr
  | .node .db cs => .db cs.length
  | .node .ext cs => .ext cs.length
  | .node .const cs => .const (cs.map numOf)
  | .node .union [a, b] => .union (exprOf a) (exprOf b)
  | .node .diff [a, b] => .diff (exprOf a) (exprOf b)
  | .node .prod [a, b] => .prod (exprOf a) (exprOf b)
  | .node .select [i, j, e] => .select (numOf i) (numOf j) (exprOf e)
  | .node .proj [s, e] => .proj (numsOf s) (exprOf e)
  | _ => .const []

/-- The access pattern written by a tree. -/
def patOf : RT → Problem.AccessPattern
  | .node _ [i, o] => ((numsOf i).toFinset, (numsOf o).toFinset)
  | _ => (∅, ∅)

/-- The external predicate written by a tree. -/
def entryOf : RT → ℕ × List Problem.AccessPattern
  | .node _ [n, ps] => (numOf n, ps.cs.map patOf)
  | _ => (0, [])

/-- The instance written by a tree. -/
def fromRT : RT → Problem.Instance
  | .node _ [s, a, e] => ⟨numsOf s, a.cs.map entryOf, exprOf e⟩
  | _ => ⟨[], [], .const []⟩

/-! ### Capping predicate indices -/

/-- Cap every predicate index of an expression at `B`. -/
def capExpr (B : ℕ) : Problem.Expr → Problem.Expr
  | .db r => .db (min r B)
  | .ext l => .ext (min l B)
  | .const a => .const a
  | .union e₁ e₂ => .union (capExpr B e₁) (capExpr B e₂)
  | .diff e₁ e₂ => .diff (capExpr B e₁) (capExpr B e₂)
  | .prod e₁ e₂ => .prod (capExpr B e₁) (capExpr B e₂)
  | .select i j e => .select i j (capExpr B e)
  | .proj s e => .proj s (capExpr B e)

/-- The instance with the predicate indices of its expression capped at its size. -/
def capInst (x : Problem.Instance) : Problem.Instance :=
  { x with expr := capExpr (Problem.size x) x.expr }

/-! ### Reading back a serialized instance -/

theorem ofBits_bits (n : ℕ) : ofBits n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [ofBits]
  | bit b n h ih => rw [Nat.bits_append_bit _ _ h]; simp [ofBits, ih]

@[simp] theorem numOf_numRT (n : ℕ) : numOf (numRT n) = n := by
  have : (n.bits.map bitRT).map (fun c => decide (c.tok = .b1)) = n.bits := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id n.bits]
    exact List.map_congr_left fun b _ => by cases b <;> rfl
  simp only [numOf, numRT, RT.cs, this, ofBits_bits]

@[simp] theorem numsOf_numsRT (l : List ℕ) : numsOf (numsRT l) = l := by
  simp [numsOf, numsRT, RT.cs, List.map_map, Function.comp_def]

@[simp] theorem exprOf_exprRT (B : ℕ) (e : Problem.Expr) : exprOf (exprRT B e) = capExpr B e := by
  induction e with
  | db r => simp [exprRT, tallyRT, exprOf, capExpr]
  | ext l => simp [exprRT, tallyRT, exprOf, capExpr]
  | const a => simp [exprRT, exprOf, capExpr, List.map_map, Function.comp_def]
  | union e₁ e₂ ih₁ ih₂ => simp [exprRT, exprOf, capExpr, ih₁, ih₂]
  | diff e₁ e₂ ih₁ ih₂ => simp [exprRT, exprOf, capExpr, ih₁, ih₂]
  | prod e₁ e₂ ih₁ ih₂ => simp [exprRT, exprOf, capExpr, ih₁, ih₂]
  | select i j e ih => simp [exprRT, exprOf, capExpr, ih]
  | proj s e ih => simp [exprRT, exprOf, capExpr, ih]

@[simp] theorem patOf_patRT (p : Problem.AccessPattern) : patOf (patRT p) = p := by
  simp [patOf, patRT, finsetRT]

@[simp] theorem entryOf_entryRT (le : ℕ × List Problem.AccessPattern) :
    entryOf (entryRT le) = le := by
  simp [entryOf, entryRT, RT.cs, List.map_map, Function.comp_def]

theorem fromRT_toRT (x : Problem.Instance) : fromRT (toRT x) = capInst x := by
  simp [fromRT, toRT, capInst, RT.cs, List.map_map, Function.comp_def]



theorem length_le_sum_map {α : Type*} (l : List α) (f : α → ℕ) (h : ∀ a ∈ l, 1 ≤ f a) :
    l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := h a (by simp)
    have := ih fun b hb => h b (by simp [hb])
    omega

theorem dbSchema_length_le (x : Problem.Instance) : x.dbSchema.length ≤ Problem.size x := by
  have := length_le_sum_map x.dbSchema (fun k => 1 + Problem.bits k) (fun _ _ => by omega)
  unfold Problem.size
  omega

theorem accessSchema_length_le (x : Problem.Instance) :
    x.accessSchema.length ≤ Problem.size x := by
  have := length_le_sum_map x.accessSchema
    (fun le => 1 + Problem.bits le.1 + (le.2.map Problem.patternSize).sum) (fun _ _ => by omega)
  unfold Problem.size
  omega

section Cap
variable (x : Problem.Instance) (B : ℕ)

theorem arity_capExpr (h₁ : x.dbSchema.length ≤ B) (h₂ : x.accessSchema.length ≤ B)
    (e : Problem.Expr) : (capExpr B e).arity x = e.arity x := by
  induction e with
  | db r =>
    simp only [capExpr, Problem.Expr.arity]
    rcases le_total r B with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  | ext l =>
    simp only [capExpr, Problem.Expr.arity]
    rcases le_total l B with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  | const a => rfl
  | union e₁ e₂ ih₁ ih₂ => simp only [capExpr, Problem.Expr.arity, ih₁, ih₂]
  | diff e₁ e₂ ih₁ ih₂ => simp only [capExpr, Problem.Expr.arity, ih₁, ih₂]
  | prod e₁ e₂ ih₁ ih₂ => simp only [capExpr, Problem.Expr.arity, ih₁, ih₂]
  | select i j e ih => simp only [capExpr, Problem.Expr.arity, ih]
  | proj s e ih => simp only [capExpr, Problem.Expr.arity, ih]

theorem capExpr_eq_self (h₁ : x.dbSchema.length ≤ B) (h₂ : x.accessSchema.length ≤ B)
    (e : Problem.Expr) (h : (e.arity x).isSome) : capExpr B e = e := by
  induction e with
  | db r =>
    simp only [Problem.Expr.arity] at h
    have h : r < x.dbSchema.length := by simpa using h
    simp only [capExpr, min_eq_left (by omega : r ≤ B)]
  | ext l =>
    simp only [Problem.Expr.arity] at h
    have h : l < x.accessSchema.length := by simpa using h
    simp only [capExpr, min_eq_left (by omega : l ≤ B)]
  | const a => rfl
  | union e₁ e₂ ih₁ ih₂ =>
    simp only [Problem.Expr.arity] at h
    cases h₁' : e₁.arity x <;> cases h₂' : e₂.arity x <;> simp_all [capExpr]
  | diff e₁ e₂ ih₁ ih₂ =>
    simp only [Problem.Expr.arity] at h
    cases h₁' : e₁.arity x <;> cases h₂' : e₂.arity x <;> simp_all [capExpr]
  | prod e₁ e₂ ih₁ ih₂ =>
    simp only [Problem.Expr.arity] at h
    cases h₁' : e₁.arity x <;> cases h₂' : e₂.arity x <;> simp_all [capExpr]
  | select i j e ih =>
    simp only [Problem.Expr.arity] at h
    cases h' : e.arity x <;> simp_all [capExpr]
  | proj s e ih =>
    simp only [Problem.Expr.arity] at h
    cases h' : e.arity x <;> simp_all [capExpr]

end Cap

theorem arity_capInst (x : Problem.Instance) (e : Problem.Expr) :
    e.arity (capInst x) = e.arity x := by
  induction e <;> simp_all [Problem.Expr.arity, capInst]

/-- Capping the predicate indices at the size of the instance does not change the answer. -/
theorem isYes_capInst (x : Problem.Instance) : Problem.IsYes (capInst x) ↔ Problem.IsYes x := by
  have h₁ := dbSchema_length_le x
  have h₂ := accessSchema_length_le x
  constructor
  · rintro ⟨hwf, k, hk, ht⟩
    have hk' : x.expr.arity x = some k := by
      rw [← arity_capExpr x _ h₁ h₂, ← arity_capInst]; exact hk
    have he := capExpr_eq_self x _ h₁ h₂ x.expr (by rw [hk']; rfl)
    have hx : capInst x = x := by
      cases x; simp only [capInst] at he ⊢; rw [he]
    rw [hx] at hwf ht
    exact ⟨hwf, k, hk', ht⟩
  · rintro ⟨hwf, k, hk, ht⟩
    have he := capExpr_eq_self x _ h₁ h₂ x.expr (by rw [hk]; rfl)
    have hx : capInst x = x := by
      cases x; simp only [capInst] at he ⊢; rw [he]
    rw [hx]
    exact ⟨hwf, k, hk, ht⟩

/-! ## Reading a structure as a tree -/

section Reading

variable {A : Type} [L.Structure A]

/-- `le x y`. -/
def Le (a b : A) : Prop := RelMap leSym ![a, b]
/-- `child x y`. -/
def Child (a b : A) : Prop := RelMap childSym ![a, b]
/-- `lab t x`. -/
def Lab (t : Tok) (a : A) : Prop := RelMap (labSym t) ![a]
/-- The strict order. -/
def Lt (a b : A) : Prop := Le a b ∧ a ≠ b
/-- A root: an element with no parent. -/
def IsRoot (a : A) : Prop := ∀ b, ¬ Child b a

mutual
/-- `Rep x t`: the element `x` is the root of the tree `t`: `x` has the label of the root of
`t`, and its children, listed in increasing order, are the roots of the subtrees of `t`. -/
def Rep : A → RT → Prop
  | x, .node t cs =>
    Lab t x ∧ ∃ ys : List A, ys.Pairwise Lt ∧ (∀ y, Child x y ↔ y ∈ ys) ∧ RepL ys cs
/-- `RepL ys cs`: the elements of `ys` are the roots of the trees of `cs`, pointwise. -/
def RepL : List A → List RT → Prop
  | [], [] => True
  | y :: ys, c :: cs => Rep y c ∧ RepL ys cs
  | _, _ => False
end

/-- The structural conditions of a tree representation: `le` is a linear order, children come
after their parent, every element has exactly one label, and there is exactly one root. -/
def IsTree (A : Type) [L.Structure A] : Prop :=
  (∀ a b c : A, Le a a ∧ (Le a b → Le b c → Le a c) ∧ (Le a b → Le b a → a = b) ∧
    (Le a b ∨ Le b a)) ∧
  (∀ a b : A, Child a b → Lt a b) ∧
  (∀ a : A, ∃ t, Lab t a ∧ ∀ t', Lab t' a → t' = t) ∧
  ∃ r : A, IsRoot r ∧ ∀ r', IsRoot r' → r' = r

/-- Two lists, increasing for a strict order, with the same elements, are equal. -/
theorem pairwise_lt_ext (hanti : ∀ a b : A, Le a b → Le b a → a = b) {ys ys' : List A}
    (h : ys.Pairwise Lt) (h' : ys'.Pairwise Lt) (hmem : ∀ y, y ∈ ys ↔ y ∈ ys') : ys = ys' := by
  have hnd : ys.Nodup := h.imp fun h => h.2
  have hnd' : ys'.Nodup := h'.imp fun h => h.2
  refine List.Perm.eq_of_pairwise (le := Lt) (fun a b _ _ hab hba => ?_) h h'
    ((List.perm_ext_iff_of_nodup hnd hnd').mpr hmem)
  exact absurd (hanti a b hab.1 hba.1) hab.2

mutual
/-- An element is the root of at most one tree. -/
theorem rep_unique (hanti : ∀ a b : A, Le a b → Le b a → a = b)
    (hlab : ∀ (a : A) t t', Lab t a → Lab t' a → t = t') :
    ∀ (t : RT) (x : A) (t' : RT), Rep x t → Rep x t' → t = t'
  | .node a cs, x, .node a' cs', h, h' => by
    obtain ⟨hl, ys, hys, hch, hr⟩ := h
    obtain ⟨hl', ys', hys', hch', hr'⟩ := h'
    have : ys = ys' := pairwise_lt_ext hanti hys hys' fun y => (hch y).symm.trans (hch' y)
    subst this
    rw [hlab x a a' hl hl', repL_unique hanti hlab cs ys cs' hr hr']
/-- Pointwise version of `rep_unique`. -/
theorem repL_unique (hanti : ∀ a b : A, Le a b → Le b a → a = b)
    (hlab : ∀ (a : A) t t', Lab t a → Lab t' a → t = t') :
    ∀ (cs : List RT) (ys : List A) (cs' : List RT), RepL ys cs → RepL ys cs' → cs = cs'
  | [], [], [], _, _ => rfl
  | c :: cs, y :: ys, c' :: cs', h, h' => by
    rw [rep_unique hanti hlab c y c' h.1 h'.1, repL_unique hanti hlab cs ys cs' h.2 h'.2]
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | [], [], _ :: _, _, h => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim
end

end Reading

/-! ### Transport along isomorphisms -/

section Iso

variable {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B)

theorem relMap_iso₂ (R : L.Relations 2) (a b : A) :
    RelMap R ![e a, e b] ↔ RelMap R ![a, b] := by
  have h := e.map_rel R ![a, b]
  have hc : (e ∘ ![a, b]) = ![e a, e b] := by
    funext i; fin_cases i <;> rfl
  rw [hc] at h
  exact h

theorem relMap_iso₁ (R : L.Relations 1) (a : A) :
    RelMap R ![e a] ↔ RelMap R ![a] := by
  have h := e.map_rel R ![a]
  have hc : (e ∘ ![a]) = ![e a] := by
    funext i; fin_cases i; rfl
  rw [hc] at h
  exact h

theorem le_iso (a b : A) : Le (e a) (e b) ↔ Le a b := relMap_iso₂ e _ a b
theorem child_iso (a b : A) : Child (e a) (e b) ↔ Child a b := relMap_iso₂ e _ a b
theorem lab_iso (t : Tok) (a : A) : Lab t (e a) ↔ Lab t a := relMap_iso₁ e _ a
theorem lt_iso (a b : A) : Lt (e a) (e b) ↔ Lt a b := by
  simp only [Lt, le_iso, ne_eq, EmbeddingLike.apply_eq_iff_eq]
theorem isRoot_iso (a : A) : IsRoot (e a) ↔ IsRoot a := by
  constructor
  · intro h b hb; exact h (e b) ((child_iso e b a).mpr hb)
  · intro h b hb
    have : Child (e (e.symm b)) (e a) := by simpa using hb
    exact h _ ((child_iso e _ a).mp this)

mutual
theorem rep_iso : ∀ (t : RT) (x : A), Rep x t → Rep (e x) t
  | .node a cs, x, ⟨hl, ys, hys, hch, hr⟩ => by
    refine ⟨(lab_iso e a x).mpr hl, ys.map e, ?_, fun y => ?_, repL_iso cs ys hr⟩
    · exact List.pairwise_map.mpr (hys.imp fun h => (lt_iso e _ _).mpr h)
    · have : Child (e x) y ↔ Child x (e.symm y) := by
        rw [← child_iso e x (e.symm y)]; simp
      rw [this, hch]
      constructor
      · intro h; exact List.mem_map.mpr ⟨_, h, by simp⟩
      · intro h
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
        simpa using hz
theorem repL_iso : ∀ (cs : List RT) (ys : List A), RepL ys cs → RepL (ys.map e) cs
  | [], [], _ => trivial
  | c :: cs, y :: ys, ⟨h₁, h₂⟩ => ⟨rep_iso c y h₁, repL_iso cs ys h₂⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
end

theorem isTree_iso (e : A ≃[L] B) (h : IsTree A) : IsTree B := by
  obtain ⟨hlin, hch, hlab, r, hr, hru⟩ := h
  refine ⟨fun a b c => ?_, fun a b hab => ?_, fun a => ?_, e r, (isRoot_iso e r).mpr hr,
    fun r' hr' => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hlin (e.symm a) (e.symm b) (e.symm c)
    have k : ∀ u v : B, Le u v ↔ Le (e.symm u) (e.symm v) := fun u v => by
      rw [← le_iso e]; simp
    simp only [k]
    refine ⟨h1, h2, fun x y => e.symm.injective (h3 x y), h4⟩
  · have : Child (e (e.symm a)) (e (e.symm b)) := by simpa using hab
    have := (lt_iso e _ _).mpr (hch _ _ ((child_iso e _ _).mp this))
    simpa using this
  · obtain ⟨t, ht, htu⟩ := hlab (e.symm a)
    refine ⟨t, by simpa using (lab_iso e t (e.symm a)).mpr ht, fun t' ht' => htu t' ?_⟩
    rw [← lab_iso e]; simpa using ht'
  · have : IsRoot (e (e.symm r')) := by simpa using hr'
    have := hru _ ((isRoot_iso e _).mp this)
    rw [← this]; simp

end Iso

/-! ## The problem -/

/-- A structure is a yes-instance when it is a tree (`IsTree`) whose root represents a tree
`t` (`Rep`) such that the instance `fromRT t` written by `t` is a yes-instance of
`Problem.IsYes`. -/
def Holds (A : Type) [L.Structure A] : Prop :=
  IsTree A ∧ ∃ r : A, IsRoot r ∧ ∃ t, Rep r t ∧ Problem.IsYes (fromRT t)

theorem holds_iso {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B) :
    Holds A → Holds B := by
  rintro ⟨ht, r, hr, t, hrep, hy⟩
  exact ⟨isTree_iso e ht, e r, (isRoot_iso e r).mpr hr, t, rep_iso e t r hrep, hy⟩

/-- Testability of encoded RA expressions, on finite structures. -/
def problem : DecisionProblem L where
  Holds A _ := Holds A
  iso_invariant e := ⟨holds_iso e, fun h => by simpa using holds_iso e.symm h⟩

/-! ## Well-formedness -/

/-- The shape of the children of a node, according to its label. -/
inductive Shape
  /-- no child -/
  | leaf
  /-- any number of children, each with a label in the list -/
  | all (S : List Tok)
  /-- exactly two children, in this order, with labels in the two lists -/
  | seq2 (S₁ S₂ : List Tok)
  /-- exactly three children, in this order, with labels in the three lists -/
  | seq3 (S₁ S₂ S₃ : List Tok)

/-- The labels of expression nodes. -/
def exprToks : List Tok := [.db, .ext, .const, .union, .diff, .prod, .select, .proj]

/-- The grammar of encoded instances: the shape of the children of a node of each label. -/
def Tok.shape : Tok → Shape
  | .inst => .seq3 [.numList] [.accList] exprToks
  | .numList => .all [.num]
  | .accList => .all [.entry]
  | .entry => .seq2 [.num] [.patList]
  | .patList => .all [.pat]
  | .pat => .seq2 [.numList] [.numList]
  | .num => .all [.b0, .b1]
  | .b0 => .leaf
  | .b1 => .leaf
  | .tally => .leaf
  | .db => .all [.tally]
  | .ext => .all [.tally]
  | .const => .all [.num]
  | .union => .seq2 exprToks exprToks
  | .diff => .seq2 exprToks exprToks
  | .prod => .seq2 exprToks exprToks
  | .select => .seq3 [.num] [.num] exprToks
  | .proj => .seq2 [.numList] exprToks

section Semantic

variable {A : Type} [L.Structure A]

/-- The element has one of the labels of the list. -/
def LabIn (S : List Tok) (a : A) : Prop := ∃ s ∈ S, Lab s a

/-- The children of `x` have the shape `s`. -/
def ShapeSem (x : A) : Shape → Prop
  | .leaf => ∀ y, ¬ Child x y
  | .all S => ∀ y, Child x y → LabIn S y
  | .seq2 S₁ S₂ => ∃ y₁ y₂, Lt y₁ y₂ ∧ LabIn S₁ y₁ ∧ LabIn S₂ y₂ ∧
      ∀ z, Child x z ↔ z = y₁ ∨ z = y₂
  | .seq3 S₁ S₂ S₃ => ∃ y₁ y₂ y₃, Lt y₁ y₂ ∧ Lt y₂ y₃ ∧ LabIn S₁ y₁ ∧ LabIn S₂ y₂ ∧
      LabIn S₃ y₃ ∧ ∀ z, Child x z ↔ z = y₁ ∨ z = y₂ ∨ z = y₃

/-- Well-formedness, semantically: a tree (`IsTree`) in which every element has at most one
parent, the root is labelled `inst`, and the children of every node have the shape prescribed
by its label. -/
def WF (A : Type) [L.Structure A] : Prop :=
  IsTree A ∧ (∀ a b c : A, Child a c → Child b c → a = b) ∧
    (∀ r : A, IsRoot r → Lab .inst r) ∧ ∀ (x : A) (t : Tok), Lab t x → ShapeSem x t.shape

end Semantic

section Formulas

variable {α : Type}

/-- `x` has one of the labels of `S`. -/
noncomputable def labInF (S : List Tok) (x : α) : L.Formula α :=
  S.foldr (fun t φ => (labSym t).formula₁ (Term.var x) ⊔ φ) ⊥

set_option linter.unusedVariables false in
/-- The children of `x` have the shape `s`. -/
noncomputable def shapeF : Shape → α → L.Formula α
  | .leaf, x => fo%[x] ∀ y, ¬ childSym(x, y)
  | .all S, x => fo%[x] ∀ y, childSym(x, y) → (labInF S)⟨y⟩
  | .seq2 S₁ S₂, x => fo%[x] ∃ y₁ y₂, (leSym(y₁, y₂) ∧ ¬ y₁ ≐ y₂) ∧ (labInF S₁)⟨y₁⟩ ∧
      (labInF S₂)⟨y₂⟩ ∧ ∀ z, childSym(x, z) ↔ z ≐ y₁ ∨ z ≐ y₂
  | .seq3 S₁ S₂ S₃, x => fo%[x] ∃ y₁ y₂ y₃, (leSym(y₁, y₂) ∧ ¬ y₁ ≐ y₂) ∧
      (leSym(y₂, y₃) ∧ ¬ y₂ ≐ y₃) ∧ (labInF S₁)⟨y₁⟩ ∧ (labInF S₂)⟨y₂⟩ ∧ (labInF S₃)⟨y₃⟩ ∧
      ∀ z, childSym(x, z) ↔ z ≐ y₁ ∨ z ≐ y₂ ∨ z ≐ y₃

/-- For every label `t`: if `x` has label `t`, it has no other label, and its children have the
shape prescribed by `t`. -/
noncomputable def labelClausesF (x : α) : L.Formula α :=
  allToks.foldr (fun t φ => (((labSym t).formula₁ (Term.var x)).imp
    ((labInF (allToks.filter (· ≠ t)) x).not ⊓ shapeF t.shape x)) ⊓ φ) ⊤

end Formulas

/-- `le` is a linear order. -/
noncomputable def linSentence : L.Sentence :=
  fo% ∀ a b c, leSym(a, a) ∧ (leSym(a, b) → leSym(b, c) → leSym(a, c)) ∧
    (leSym(a, b) → leSym(b, a) → a ≐ b) ∧ (leSym(a, b) ∨ leSym(b, a))

/-- A child comes strictly after its parent. -/
noncomputable def childLtSentence : L.Sentence :=
  fo% ∀ a b, childSym(a, b) → leSym(a, b) ∧ ¬ a ≐ b

/-- Every element has a label, a single one, and children of the shape it prescribes. -/
noncomputable def labelSentence : L.Sentence :=
  fo% ∀ a, (labInF allToks)⟨a⟩ ∧ labelClausesF⟨a⟩

/-- There is exactly one element without a parent. -/
noncomputable def rootSentence : L.Sentence :=
  fo% ∃ r, (∀ y, ¬ childSym(y, r)) ∧ ∀ s, (∀ y, ¬ childSym(y, s)) → s ≐ r

/-- The element without a parent is labelled `inst`. -/
noncomputable def rootInstSentence : L.Sentence :=
  fo% ∀ r, (∀ y, ¬ childSym(y, r)) → (labSym Tok.inst)(r)

/-- Every element has at most one parent. -/
noncomputable def parentSentence : L.Sentence :=
  fo% ∀ a b c, childSym(a, c) ∧ childSym(b, c) → a ≐ b

/-- **Well-formedness**: the structure is a labelled ordered tree following the grammar
`Tok.shape` of encoded instances, ordered by a linear order in which children come after their
parent. -/
noncomputable def wfSentence : L.Sentence :=
  linSentence ⊓ childLtSentence ⊓ labelSentence ⊓ rootSentence ⊓ rootInstSentence ⊓
    parentSentence

/-- The well-formed structures. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

section Realize

variable {A : Type} [L.Structure A] {α : Type}

theorem realize_labInF (S : List Tok) (x : α) (v : α → A) :
    (labInF S x).Realize v ↔ LabIn S (v x) := by
  induction S with
  | nil => simp [labInF, LabIn]
  | cons t S ih =>
    simp only [labInF, List.foldr_cons] at ih ⊢
    rw [Formula.realize_sup, ih]
    simp [LabIn, Lab, Formula.realize_rel₁]

omit [L.Structure A] in
theorem fin2_exists (P : A → A → Prop) : (∃ i : Fin 2 → A, P (i 0) (i 1)) ↔ ∃ a b, P a b :=
  ⟨fun ⟨_, h⟩ => ⟨_, _, h⟩, fun ⟨a, b, h⟩ => ⟨![a, b], h⟩⟩

omit [L.Structure A] in
theorem fin3_exists (P : A → A → A → Prop) :
    (∃ i : Fin 3 → A, P (i 0) (i 1) (i 2)) ↔ ∃ a b c, P a b c :=
  ⟨fun ⟨_, h⟩ => ⟨_, _, _, h⟩, fun ⟨a, b, c, h⟩ => ⟨![a, b, c], h⟩⟩

omit [L.Structure A] in
theorem fin1_forall (P : A → Prop) : (∀ i : Fin 1 → A, P (i 0)) ↔ ∀ a, P a :=
  ⟨fun h a => h ![a], fun h _ => h _⟩

theorem realize_shapeF (s : Shape) (x : α) (v : α → A) :
    (shapeF s x).Realize v ↔ ShapeSem (v x) s := by
  cases s with
  | leaf =>
    simp only [shapeF, ShapeSem, Formula.realize_iAlls, Formula.realize_not, Formula.realize_rel₂,
      Term.realize_var, Sum.elim_inr, Sum.elim_inl]
    exact fin1_forall (fun y => ¬ Child (v x) y)
  | all S =>
    simp only [shapeF, ShapeSem, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₂,
      Term.realize_var, Sum.elim_inr, Sum.elim_inl, realize_labInF]
    exact fin1_forall (fun y => Child (v x) y → LabIn S y)
  | seq2 S₁ S₂ =>
    simp only [shapeF, ShapeSem, Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_inf,
      Formula.realize_not, Formula.realize_iff, Formula.realize_sup, Formula.realize_rel₂,
      Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl, realize_labInF]
    refine (fin2_exists (fun y₁ y₂ => (Le y₁ y₂ ∧ ¬ y₁ = y₂) ∧ LabIn S₁ y₁ ∧ LabIn S₂ y₂ ∧
      ∀ i : Fin 1 → A, Child (v x) (i 0) ↔ i 0 = y₁ ∨ i 0 = y₂)).trans ?_
    refine exists_congr fun a => exists_congr fun b => ?_
    rw [fin1_forall (fun z => Child (v x) z ↔ z = a ∨ z = b)]
    rfl
  | seq3 S₁ S₂ S₃ =>
    simp only [shapeF, ShapeSem, Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_inf,
      Formula.realize_not, Formula.realize_iff, Formula.realize_sup, Formula.realize_rel₂,
      Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl, realize_labInF]
    refine (fin3_exists (fun y₁ y₂ y₃ => (Le y₁ y₂ ∧ ¬ y₁ = y₂) ∧ (Le y₂ y₃ ∧ ¬ y₂ = y₃) ∧
      LabIn S₁ y₁ ∧ LabIn S₂ y₂ ∧ LabIn S₃ y₃ ∧
      ∀ i : Fin 1 → A, Child (v x) (i 0) ↔ i 0 = y₁ ∨ i 0 = y₂ ∨ i 0 = y₃)).trans ?_
    refine exists_congr fun a => exists_congr fun b => exists_congr fun c => ?_
    rw [fin1_forall (fun z => Child (v x) z ↔ z = a ∨ z = b ∨ z = c)]
    simp only [Lt, and_assoc]

theorem realize_clauses (U ts : List Tok) (x : α) (v : α → A) :
    (ts.foldr (fun t φ => (((labSym t).formula₁ (Term.var x)).imp
      ((labInF (U.filter (· ≠ t)) x).not ⊓ shapeF t.shape x)) ⊓ φ) ⊤).Realize v ↔
      ∀ t ∈ ts, Lab t (v x) → ¬ LabIn (U.filter (· ≠ t)) (v x) ∧ ShapeSem (v x) t.shape := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.foldr_cons, Formula.realize_inf, ih, Formula.realize_imp, Formula.realize_inf,
      Formula.realize_not, realize_labInF, realize_shapeF, Formula.realize_rel₁, Term.realize_var]
    simp only [List.mem_cons, forall_eq_or_imp]
    rfl

theorem realize_labelClausesF (x : α) (v : α → A) :
    (labelClausesF x).Realize v ↔ ∀ t ∈ allToks, Lab t (v x) →
      ¬ LabIn (allToks.filter (· ≠ t)) (v x) ∧ ShapeSem (v x) t.shape :=
  realize_clauses allToks allToks x v

end Realize

section RealizeSentence

variable {A : Type} [L.Structure A]

@[simp] theorem relMap_le (a b : A) : RelMap leSym ![a, b] ↔ Le a b := Iff.rfl
@[simp] theorem relMap_child (a b : A) : RelMap childSym ![a, b] ↔ Child a b := Iff.rfl
@[simp] theorem relMap_lab (t : Tok) (a : A) : RelMap (labSym t) ![a] ↔ Lab t a := Iff.rfl

omit [L.Structure A] in
@[simp] theorem fin_cons_two {n : ℕ} (a : A) (g : Fin (n + 2) → A) :
    (Fin.cons a g : Fin (n + 3) → A) 2 = g 1 := rfl

/-- The unique-label condition, from the label clauses. -/
theorem uniqueLabel_iff (a : A) :
    (LabIn allToks a ∧ ∀ t ∈ allToks, Lab t a → ¬ LabIn (allToks.filter (· ≠ t)) a ∧
      ShapeSem a t.shape) ↔
    (∃ t, Lab t a ∧ ∀ t', Lab t' a → t' = t) ∧ ∀ t, Lab t a → ShapeSem a t.shape := by
  constructor
  · rintro ⟨⟨t, -, ht⟩, h⟩
    refine ⟨⟨t, ht, fun t' ht' => ?_⟩, fun t' ht' => (h t' (mem_allToks t') ht').2⟩
    by_contra hne
    exact (h t (mem_allToks t) ht).1 ⟨t', by simp [mem_allToks, hne], ht'⟩
  · rintro ⟨⟨t, ht, hu⟩, hs⟩
    refine ⟨⟨t, mem_allToks t, ht⟩, fun t' _ ht' => ⟨?_, hs t' ht'⟩⟩
    rintro ⟨s, hs', hls⟩
    simp only [List.mem_filter, decide_eq_true_eq] at hs'
    exact hs'.2 ((hu s hls).trans (hu t' ht').symm)

theorem realize_wfSentence : A ⊨ wfSentence ↔ WF A := by
  simp only [wfSentence, linSentence, childLtSentence, labelSentence, rootSentence,
    rootInstSentence, parentSentence, Sentence.Realize, Formula.realize_inf,
    Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_not, Formula.realize_imp,
    Formula.realize_sup, Formula.realize_rel₂, Formula.realize_rel₁, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, realize_labInF, realize_labelClausesF,
    relMap_le, relMap_child, relMap_lab, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi,
    Fin.forall_fin_zero_pi, Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, fin_cons_two,
    uniqueLabel_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨hlin, hch⟩, hlab⟩, hroot⟩, hri⟩, hpar⟩
    exact ⟨⟨hlin, hch, fun a => (hlab a).1, hroot⟩, fun a b c h₁ h₂ => hpar a b c ⟨h₁, h₂⟩,
      hri, fun a => (hlab a).2⟩
  · rintro ⟨⟨hlin, hch, hlab, hroot⟩, hpar, hri, hsh⟩
    exact ⟨⟨⟨⟨⟨hlin, hch⟩, fun a => ⟨hlab a, hsh a⟩⟩, hroot⟩, hri⟩,
      fun a b c h => hpar a b c h.1 h.2⟩

end RealizeSentence

/-! ## Addresses in a tree -/

mutual
/-- The addresses of the nodes of a tree, in preorder: an address is the list of the indices of
the children followed from the root. -/
def paths : RT → List (List ℕ)
  | .node _ cs => [] :: pathsL 0 cs
/-- The addresses of the nodes of the trees `cs`, the first tree being numbered `k`. -/
def pathsL : ℕ → List RT → List (List ℕ)
  | _, [] => []
  | k, c :: cs => (paths c).map (k :: ·) ++ pathsL (k + 1) cs
end

mutual
/-- The subtree at an address. -/
def sub : RT → List ℕ → Option RT
  | t, [] => some t
  | .node _ cs, k :: q => subL cs k q
/-- The subtree at address `q` of the `k`-th tree of `cs`. -/
def subL : List RT → ℕ → List ℕ → Option RT
  | [], _, _ => none
  | c :: _, 0, q => sub c q
  | _ :: cs, k + 1, q => subL cs k q
end

mutual
/-- The number of nodes of a tree. -/
def nodes : RT → ℕ
  | .node _ cs => 1 + nodesL cs
/-- The number of nodes of a list of trees. -/
def nodesL : List RT → ℕ
  | [] => 0
  | c :: cs => nodes c + nodesL cs
end

theorem subL_eq (cs : List RT) (k : ℕ) (q : List ℕ) : subL cs k q = cs[k]?.bind (sub · q) := by
  induction cs generalizing k with
  | nil => simp [subL]
  | cons c cs ih => cases k <;> simp [subL, ih]

theorem sub_cons (a : Tok) (cs : List RT) (k : ℕ) (q : List ℕ) :
    sub (.node a cs) (k :: q) = cs[k]?.bind (sub · q) := by
  rw [sub, subL_eq]

theorem sub_append (t : RT) (p : List ℕ) (k : ℕ) :
    sub t (p ++ [k]) = (sub t p).bind (fun s => s.cs[k]?) := by
  induction p generalizing t with
  | nil => cases t; simp [sub, subL_eq, RT.cs]
  | cons j p ih =>
    obtain ⟨a, cs⟩ := t
    simp only [List.cons_append, sub_cons]
    cases cs[j]? with
    | none => rfl
    | some c => exact ih c

mutual
theorem mem_paths : ∀ (t : RT) (p : List ℕ), p ∈ paths t ↔ (sub t p).isSome
  | .node a cs, [] => by simp [paths, sub]
  | .node a cs, k :: q => by
    rw [paths, List.mem_cons, sub, mem_pathsL cs 0 k q]
    simp
theorem mem_pathsL : ∀ (cs : List RT) (j k : ℕ) (q : List ℕ),
    k :: q ∈ pathsL j cs ↔ j ≤ k ∧ (subL cs (k - j) q).isSome
  | [], j, k, q => by simp [pathsL, subL]
  | c :: cs, j, k, q => by
    rw [pathsL, List.mem_append, mem_pathsL cs (j + 1) k q, List.mem_map]
    constructor
    · rintro (⟨r, hr, he⟩ | ⟨hjk, hs⟩)
      · obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp he
        simp only [le_refl, Nat.sub_self, subL, true_and]
        exact (mem_paths c r).mp hr
      · refine ⟨by omega, ?_⟩
        have : k - j = (k - (j + 1)) + 1 := by omega
        rw [this, subL]
        exact hs
    · rintro ⟨hjk, hs⟩
      rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
      · left
        refine ⟨q, ?_, rfl⟩
        rw [Nat.sub_self, subL] at hs
        exact (mem_paths c q).mpr hs
      · right
        refine ⟨hlt, ?_⟩
        have : k - j = (k - (j + 1)) + 1 := by omega
        rw [this, subL] at hs
        exact hs
end

theorem head_ge_of_mem_pathsL : ∀ (cs : List RT) (j : ℕ) (p : List ℕ), p ∈ pathsL j cs →
    ∃ k q, p = k :: q ∧ j ≤ k
  | [], _, _, h => by simp [pathsL] at h
  | c :: cs, j, p, h => by
    rw [pathsL, List.mem_append, List.mem_map] at h
    rcases h with ⟨r, -, rfl⟩ | h
    · exact ⟨j, r, rfl, le_refl _⟩
    · obtain ⟨k, q, rfl, hk⟩ := head_ge_of_mem_pathsL cs (j + 1) p h
      exact ⟨k, q, rfl, by omega⟩

mutual
theorem paths_nodup : ∀ t : RT, (paths t).Nodup
  | .node _ cs => by
    rw [paths, List.nodup_cons]
    refine ⟨fun h => ?_, pathsL_nodup cs 0⟩
    obtain ⟨k, q, h, -⟩ := head_ge_of_mem_pathsL cs 0 [] h
    exact List.cons_ne_nil k q h.symm
theorem pathsL_nodup : ∀ (cs : List RT) (j : ℕ), (pathsL j cs).Nodup
  | [], _ => by simp [pathsL]
  | c :: cs, j => by
    rw [pathsL, List.nodup_append]
    refine ⟨(paths_nodup c).map (fun _ _ h => List.cons_injective h), pathsL_nodup cs (j + 1),
      fun a ha b hb hab => ?_⟩
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨k, q, rfl, hk⟩ := head_ge_of_mem_pathsL cs (j + 1) b hb
    obtain ⟨rfl, -⟩ := List.cons_eq_cons.mp hab
    omega
end

mutual
theorem length_paths : ∀ t : RT, (paths t).length = nodes t
  | .node _ cs => by rw [paths, nodes, List.length_cons, length_pathsL cs 0]; omega
theorem length_pathsL : ∀ (cs : List RT) (j : ℕ), (pathsL j cs).length = nodesL cs
  | [], _ => rfl
  | c :: cs, j => by
    rw [pathsL, nodesL, List.length_append, List.length_map, length_paths c, length_pathsL cs]
end

theorem nodesL_map {β : Type*} (l : List β) (f : β → RT) :
    nodesL (l.map f) = (l.map fun b => nodes (f b)).sum := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [nodesL, ih]

/-! ## Serialized instances follow the grammar -/

/-- The subtrees `cs` of a node have the shape `s`. -/
def ShapeOK (cs : List RT) : Shape → Prop
  | .leaf => cs = []
  | .all S => ∀ c ∈ cs, c.tok ∈ S
  | .seq2 S₁ S₂ => ∃ c₁ c₂, cs = [c₁, c₂] ∧ c₁.tok ∈ S₁ ∧ c₂.tok ∈ S₂
  | .seq3 S₁ S₂ S₃ => ∃ c₁ c₂ c₃, cs = [c₁, c₂, c₃] ∧ c₁.tok ∈ S₁ ∧ c₂.tok ∈ S₂ ∧ c₃.tok ∈ S₃

mutual
/-- Every node of the tree follows the grammar `Tok.shape`. -/
def AllOK : RT → Prop
  | .node a cs => ShapeOK cs a.shape ∧ AllOKL cs
/-- Every node of the trees of the list follows the grammar. -/
def AllOKL : List RT → Prop
  | [] => True
  | c :: cs => AllOK c ∧ AllOKL cs
end

theorem allOKL_iff (cs : List RT) : AllOKL cs ↔ ∀ c ∈ cs, AllOK c := by
  induction cs with
  | nil => simp [AllOKL]
  | cons c cs ih => simp [AllOKL, ih]

theorem allOK_node (a : Tok) (cs : List RT) :
    AllOK (.node a cs) ↔ ShapeOK cs a.shape ∧ ∀ c ∈ cs, AllOK c := by
  rw [AllOK, allOKL_iff]

theorem allOK_sub : ∀ (t : RT) (p : List ℕ) (s : RT), AllOK t → sub t p = some s → AllOK s
  | t, [], s, h, hs => by simp only [sub, Option.some.injEq] at hs; exact hs ▸ h
  | .node a cs, k :: q, s, h, hs => by
    rw [sub_cons] at hs
    cases hk : cs[k]? with
    | none => rw [hk] at hs; simp at hs
    | some c =>
      rw [hk] at hs
      exact allOK_sub c q s (((allOK_node a cs).mp h).2 c (List.mem_of_getElem? hk)) hs

theorem allOK_numRT (n : ℕ) : AllOK (numRT n) := by
  rw [numRT, allOK_node]
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩ <;>
  · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hc
    cases b <;> simp [bitRT, RT.tok, allOK_node, ShapeOK, Tok.shape]

theorem allOK_numsRT (l : List ℕ) : AllOK (numsRT l) := by
  rw [numsRT, allOK_node]
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩ <;>
  · obtain ⟨n, -, rfl⟩ := List.mem_map.mp hc
    first | exact allOK_numRT n | simp [numRT, RT.tok]

theorem allOK_tallyRT (t : Tok) (ht : t.shape = .all [.tally]) (m : ℕ) : AllOK (tallyRT t m) := by
  rw [tallyRT, allOK_node, ht]
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩ <;>
  · rw [List.eq_of_mem_replicate hc]
    simp [RT.tok, allOK_node, ShapeOK, Tok.shape]

theorem tok_exprRT (B : ℕ) (e : Problem.Expr) : (exprRT B e).tok ∈ exprToks := by
  cases e <;> simp [exprRT, tallyRT, RT.tok, exprToks]

theorem allOK_exprRT (B : ℕ) (e : Problem.Expr) : AllOK (exprRT B e) := by
  induction e with
  | db r => exact allOK_tallyRT _ rfl _
  | ext l => exact allOK_tallyRT _ rfl _
  | const a =>
    rw [exprRT, allOK_node]
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩ <;>
    · obtain ⟨n, -, rfl⟩ := List.mem_map.mp hc
      first | exact allOK_numRT n | simp [numRT, RT.tok]
  | union e₁ e₂ ih₁ ih₂ =>
    rw [exprRT, allOK_node]
    refine ⟨⟨_, _, rfl, tok_exprRT B e₁, tok_exprRT B e₂⟩, ?_⟩
    simp [ih₁, ih₂]
  | diff e₁ e₂ ih₁ ih₂ =>
    rw [exprRT, allOK_node]
    refine ⟨⟨_, _, rfl, tok_exprRT B e₁, tok_exprRT B e₂⟩, ?_⟩
    simp [ih₁, ih₂]
  | prod e₁ e₂ ih₁ ih₂ =>
    rw [exprRT, allOK_node]
    refine ⟨⟨_, _, rfl, tok_exprRT B e₁, tok_exprRT B e₂⟩, ?_⟩
    simp [ih₁, ih₂]
  | select i j e ih =>
    rw [exprRT, allOK_node]
    refine ⟨⟨_, _, _, rfl, by simp [numRT, RT.tok], by simp [numRT, RT.tok], tok_exprRT B e⟩, ?_⟩
    simp [ih, allOK_numRT]
  | proj s e ih =>
    rw [exprRT, allOK_node]
    refine ⟨⟨_, _, rfl, by simp [numsRT, RT.tok], tok_exprRT B e⟩, ?_⟩
    simp [ih, allOK_numsRT]

theorem allOK_patRT (p : Problem.AccessPattern) : AllOK (patRT p) := by
  rw [patRT, allOK_node]
  refine ⟨⟨_, _, rfl, by simp [finsetRT, numsRT, RT.tok], by simp [finsetRT, numsRT, RT.tok]⟩, ?_⟩
  simp [finsetRT, allOK_numsRT]

theorem allOK_entryRT (le : ℕ × List Problem.AccessPattern) : AllOK (entryRT le) := by
  rw [entryRT, allOK_node]
  refine ⟨⟨_, _, rfl, by simp [numRT, RT.tok], by simp [RT.tok]⟩, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    allOK_numRT, true_and, allOK_node]
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩ <;>
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hc
    first | exact allOK_patRT p | simp [patRT, RT.tok]

theorem allOK_toRT (x : Problem.Instance) : AllOK (toRT x) := by
  rw [toRT, allOK_node]
  refine ⟨⟨_, _, _, rfl, by simp [numsRT, RT.tok], by simp [RT.tok], tok_exprRT _ _⟩, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    allOK_numsRT, allOK_exprRT, true_and, and_true, allOK_node]
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩ <;>
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hc
    first | exact allOK_entryRT p | simp [entryRT, RT.tok]

/-! ## Number of nodes of a serialized instance -/

section Sizes

theorem bits_le (n : ℕ) : Problem.bits n ≤ 1 + n.size := by
  unfold Problem.bits; omega

theorem one_le_bits (n : ℕ) : 1 ≤ Problem.bits n := le_max_left _ _

theorem size_le_bits (n : ℕ) : n.size ≤ Problem.bits n := le_max_right _ _

theorem bits_le_self (n : ℕ) : Problem.bits n ≤ n + 1 := by
  have := Nat.size_le.mpr n.lt_two_pow_self
  unfold Problem.bits; omega

theorem sum_sort (s : Finset ℕ) (f : ℕ → ℕ) : ((s.sort (· ≤ ·)).map f).sum = s.sum f := by
  rw [← Finset.sum_map_toList]; exact ((s.sort_perm_toList (· ≤ ·)).map f).sum_eq

@[simp] theorem nodes_bitRT (b : Bool) : nodes (bitRT b) = 1 := by
  cases b <;> rfl

theorem nodes_numRT (n : ℕ) : nodes (numRT n) = 1 + n.size := by
  rw [numRT, nodes, nodesL_map]
  simp [← Nat.size_eq_bits_len]

theorem nodes_numsRT (l : List ℕ) : nodes (numsRT l) = 1 + (l.map fun n => 1 + n.size).sum := by
  rw [numsRT, nodes, nodesL_map]
  simp [nodes_numRT]

theorem nodes_tallyRT (t : Tok) (m : ℕ) : nodes (tallyRT t m) = 1 + m := by
  rw [tallyRT, nodes]
  congr 1
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, nodesL, ih]; simp [nodes, nodesL]; omega

theorem nodes_finsetRT (s : Finset ℕ) : nodes (finsetRT s) = 1 + s.sum fun n => 1 + n.size := by
  rw [finsetRT, nodes_numsRT, sum_sort]

theorem nodes_patRT (p : Problem.AccessPattern) :
    nodes (patRT p) = 3 + (p.1.sum fun n => 1 + n.size) + p.2.sum fun n => 1 + n.size := by
  simp only [patRT, nodes, nodesL]
  rw [nodes_finsetRT, nodes_finsetRT]
  omega

theorem nodes_entryRT (le : ℕ × List Problem.AccessPattern) :
    nodes (entryRT le) = 3 + le.1.size + (le.2.map fun p => nodes (patRT p)).sum := by
  simp only [entryRT, nodes, nodesL, nodesL_map, nodes_numRT]
  omega

theorem finset_bounds (s : Finset ℕ) :
    s.sum Problem.bits ≤ (s.sum fun n => 1 + n.size) ∧
      (s.sum fun n => 1 + n.size) ≤ 2 * s.sum Problem.bits := by
  refine ⟨Finset.sum_le_sum fun n _ => bits_le n, ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ => by have := one_le_bits n; have := size_le_bits n; omega

theorem list_bounds (l : List ℕ) :
    (l.map Problem.bits).sum ≤ (l.map fun n => 1 + n.size).sum ∧
      (l.map fun n => 1 + n.size).sum ≤ 2 * (l.map Problem.bits).sum := by
  refine ⟨List.sum_le_sum fun n _ => bits_le n, ?_⟩
  rw [← List.sum_map_mul_left]
  exact List.sum_le_sum fun n _ => by have := one_le_bits n; have := size_le_bits n; omega

theorem patRT_bounds (p : Problem.AccessPattern) :
    Problem.patternSize p ≤ nodes (patRT p) ∧ nodes (patRT p) ≤ 3 * Problem.patternSize p := by
  rw [nodes_patRT, Problem.patternSize]
  have h₁ := finset_bounds p.1
  have h₂ := finset_bounds p.2
  omega

/-- The size of an external predicate in `Problem.size`. -/
def entrySize (le : ℕ × List Problem.AccessPattern) : ℕ :=
  1 + Problem.bits le.1 + (le.2.map Problem.patternSize).sum

theorem entryRT_bounds (le : ℕ × List Problem.AccessPattern) :
    entrySize le ≤ nodes (entryRT le) ∧ nodes (entryRT le) ≤ 3 * entrySize le := by
  rw [nodes_entryRT, entrySize]
  have h₁ : (le.2.map Problem.patternSize).sum ≤ (le.2.map fun p => nodes (patRT p)).sum :=
    List.sum_le_sum fun p _ => (patRT_bounds p).1
  have h₂ : (le.2.map fun p => nodes (patRT p)).sum ≤ 3 * (le.2.map Problem.patternSize).sum := by
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum fun p _ => (patRT_bounds p).2
  have := bits_le le.1
  have := size_le_bits le.1
  omega

theorem exprRT_lower (B : ℕ) (e : Problem.Expr) (h : e.size ≤ B) :
    e.size ≤ 2 * nodes (exprRT B e) := by
  induction e with
  | db r =>
    simp only [Problem.Expr.size, exprRT, nodes_tallyRT] at h ⊢
    have := bits_le_self r
    rcases le_total r B with hr | hr
    · rw [min_eq_left hr]; omega
    · rw [min_eq_right hr]; omega
  | ext l =>
    simp only [Problem.Expr.size, exprRT, nodes_tallyRT] at h ⊢
    have := bits_le_self l
    rcases le_total l B with hr | hr
    · rw [min_eq_left hr]; omega
    · rw [min_eq_right hr]; omega
  | const a =>
    simp only [Problem.Expr.size, exprRT, nodes, nodesL_map, nodes_numRT]
    have := (list_bounds a).1
    omega
  | union e₁ e₂ ih₁ ih₂ =>
    simp only [Problem.Expr.size, exprRT, nodes, nodesL] at h ⊢
    have := ih₁ (by omega); have := ih₂ (by omega); omega
  | diff e₁ e₂ ih₁ ih₂ =>
    simp only [Problem.Expr.size, exprRT, nodes, nodesL] at h ⊢
    have := ih₁ (by omega); have := ih₂ (by omega); omega
  | prod e₁ e₂ ih₁ ih₂ =>
    simp only [Problem.Expr.size, exprRT, nodes, nodesL] at h ⊢
    have := ih₁ (by omega); have := ih₂ (by omega); omega
  | select i j e ih =>
    simp only [Problem.Expr.size, exprRT, nodes, nodesL] at h ⊢
    rw [nodes_numRT, nodes_numRT]
    have := ih (by omega); have := bits_le i; have := bits_le j; omega
  | proj s e ih =>
    simp only [Problem.Expr.size, exprRT, nodes, nodesL] at h ⊢
    rw [nodes_numsRT]
    have := ih (by omega); have := (list_bounds s).1; omega

theorem exprRT_upper (B : ℕ) (e : Problem.Expr) : nodes (exprRT B e) ≤ (B + 3) * e.size := by
  induction e with
  | db r =>
    simp only [Problem.Expr.size, exprRT, nodes_tallyRT]
    have := one_le_bits r
    have : min r B ≤ B := min_le_right _ _
    nlinarith
  | ext l =>
    simp only [Problem.Expr.size, exprRT, nodes_tallyRT]
    have := one_le_bits l
    have : min l B ≤ B := min_le_right _ _
    nlinarith
  | const a =>
    simp only [Problem.Expr.size, exprRT, nodes, nodesL_map, nodes_numRT]
    have := (list_bounds a).2
    have : 3 * (1 + (a.map Problem.bits).sum) ≤ (B + 3) * (1 + (a.map Problem.bits).sum) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  | union e₁ e₂ ih₁ ih₂ =>
    simp only [Problem.Expr.size, exprRT, nodes, nodesL] at ih₁ ih₂ ⊢
    nlinarith
  | diff e₁ e₂ ih₁ ih₂ =>
    simp only [Problem.Expr.size, exprRT, nodes, nodesL] at ih₁ ih₂ ⊢
    nlinarith
  | prod e₁ e₂ ih₁ ih₂ =>
    simp only [Problem.Expr.size, exprRT, nodes, nodesL] at ih₁ ih₂ ⊢
    nlinarith
  | select i j e ih =>
    simp only [Problem.Expr.size, exprRT, nodes, nodesL] at ih ⊢
    rw [nodes_numRT, nodes_numRT]
    have := one_le_bits i; have := size_le_bits i
    have := one_le_bits j; have := size_le_bits j
    nlinarith
  | proj s e ih =>
    simp only [Problem.Expr.size, exprRT, nodes, nodesL] at ih ⊢
    rw [nodes_numsRT]
    have := (list_bounds s).2
    have : 3 * (1 + (s.map Problem.bits).sum) ≤ (B + 3) * (1 + (s.map Problem.bits).sum) :=
      Nat.mul_le_mul_right _ (by omega)
    have : (B + 3) * (1 + (s.map Problem.bits).sum + e.size) =
      (B + 3) * (1 + (s.map Problem.bits).sum) + (B + 3) * e.size := by ring
    omega

theorem size_eq (x : Problem.Instance) : Problem.size x =
    (x.dbSchema.map fun k => 1 + Problem.bits k).sum + (x.accessSchema.map entrySize).sum +
      x.expr.size := rfl

theorem nodes_toRT (x : Problem.Instance) : nodes (toRT x) =
    3 + (x.dbSchema.map fun n => 1 + n.size).sum + (x.accessSchema.map fun le => nodes (entryRT le)).sum +
      nodes (exprRT (Problem.size x) x.expr) := by
  simp only [toRT, nodes, nodesL, nodesL_map]
  rw [nodes_numsRT]
  omega

theorem toRT_lower (x : Problem.Instance) : Problem.size x ≤ 2 * nodes (toRT x) := by
  have hX := exprRT_lower (Problem.size x) x.expr (by rw [size_eq]; omega)
  have hD : (x.dbSchema.map fun k => 1 + Problem.bits k).sum ≤
      2 * (x.dbSchema.map fun n => 1 + n.size).sum := by
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum fun n _ => by have := bits_le n; omega
  have hE : (x.accessSchema.map entrySize).sum ≤
      (x.accessSchema.map fun le => nodes (entryRT le)).sum :=
    List.sum_le_sum fun le _ => (entryRT_bounds le).1
  rw [nodes_toRT, size_eq]
  rw [size_eq] at hX
  omega

theorem toRT_upper (x : Problem.Instance) : nodes (toRT x) ≤ 6 * (Problem.size x + 1) ^ 2 := by
  have hX := exprRT_upper (Problem.size x) x.expr
  have hD : (x.dbSchema.map fun n => 1 + n.size).sum ≤
      2 * (x.dbSchema.map fun k => 1 + Problem.bits k).sum := by
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum fun n _ => by have := size_le_bits n; omega
  have hE : (x.accessSchema.map fun le => nodes (entryRT le)).sum ≤
      3 * (x.accessSchema.map entrySize).sum := by
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum fun le _ => (entryRT_bounds le).2
  have hs := size_eq x
  have hXs : x.expr.size ≤ Problem.size x := by omega
  have : (Problem.size x + 3) * x.expr.size ≤ (Problem.size x + 3) * Problem.size x :=
    Nat.mul_le_mul_left _ hXs
  have h1 : nodes (toRT x) ≤ 3 + 3 * Problem.size x + (Problem.size x + 3) * Problem.size x := by
    rw [nodes_toRT]; omega
  have h2 : 3 + 3 * Problem.size x + (Problem.size x + 3) * Problem.size x ≤
      6 * (Problem.size x + 1) ^ 2 := by nlinarith
  exact h1.trans h2

end Sizes

/-! ## The encoding -/

/-- The universe of the encoding of an instance: the addresses of the nodes of its tree. -/
abbrev Univ (x : Problem.Instance) : Type := {p : List ℕ // p ∈ (paths (toRT x)).toFinset}

theorem card_univ (x : Problem.Instance) : Nat.card (Univ x) = nodes (toRT x) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup (paths_nodup _),
    length_paths]

/-- **The encoding.** The universe is the set of nodes of the tree `toRT x` (as addresses);
`le` is the lexicographic order of addresses (the preorder of the tree), `child p q` holds when
`q` is `p` followed by one more index, and `lab t p` when the node at `p` has label `t`. -/
def encoding : Encoding L Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun x {n} R =>
    match n, R with
    | _, .le => fun v => decide ((v 0).1 ≤ (v 1).1)
    | _, .child => fun v => decide ((v 1).1.dropLast = (v 0).1 ∧ (v 1).1 ≠ [])
    | _, .lab t => fun v => decide ((sub (toRT x) (v 0).1).map RT.tok = some t)
  card_le := ⟨6, 2, fun x => by rw [card_univ]; exact toRT_upper x⟩
  le_card := Encoding.linear_bound (c := 2) fun x => by
    rw [card_univ]; have := toRT_lower x; omega

theorem encoding_size : encoding.size = Problem.size := rfl

/-! ### The encoded structures -/

section Encoded

variable {x : Problem.Instance}

theorem enc_le (a b : encoding.Univ x) : Le a b ↔ a.1 ≤ b.1 := by
  change encoding.relBool x leSym ![a, b] = true ↔ _
  exact decide_eq_true_iff

theorem enc_child (a b : encoding.Univ x) : Child a b ↔ b.1.dropLast = a.1 ∧ b.1 ≠ [] := by
  change encoding.relBool x childSym ![a, b] = true ↔ _
  exact decide_eq_true_iff

theorem enc_lab (t : Tok) (a : encoding.Univ x) :
    Lab t a ↔ (sub (toRT x) a.1).map RT.tok = some t := by
  change encoding.relBool x (labSym t) ![a] = true ↔ _
  simp [encoding]

theorem enc_valid (a : encoding.Univ x) : (sub (toRT x) a.1).isSome :=
  (mem_paths _ _).mp (List.mem_toFinset.mp a.2)

theorem mem_univ_iff (p : List ℕ) : p ∈ (paths (toRT x)).toFinset ↔ (sub (toRT x) p).isSome := by
  rw [List.mem_toFinset, mem_paths]

theorem lt_append_single (p : List ℕ) (k : ℕ) : p < p ++ [k] := by
  induction p with
  | nil => exact List.nil_lt_cons _ _
  | cons a p ih => exact List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, ih⟩)

theorem append_single_lt (p : List ℕ) {k k' : ℕ} (h : k < k') : p ++ [k] < p ++ [k'] := by
  induction p with
  | nil => exact List.cons_lt_cons_iff.mpr (Or.inl h)
  | cons a p ih => exact List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, ih⟩)

theorem enc_lt_iff (a b : encoding.Univ x) : Lt a b ↔ a.1 < b.1 := by
  rw [Lt, enc_le]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact lt_of_le_of_ne h₁ fun h => h₂ (Subtype.ext h)
  · intro h
    exact ⟨h.le, fun e => h.ne (congrArg Subtype.val e)⟩

/-- The child at index `k` of the node at a valid address. -/
theorem enc_child_mem {p : List ℕ} {a : Tok} {cs : List RT} (hs : sub (toRT x) p = some (.node a cs))
    {k : ℕ} (hk : k < cs.length) : p ++ [k] ∈ (paths (toRT x)).toFinset := by
  rw [mem_univ_iff, sub_append, hs]
  simp [RT.cs, hk]

theorem enc_sub_child {p : List ℕ} {a : Tok} {cs : List RT}
    (hs : sub (toRT x) p = some (.node a cs)) (k : ℕ) :
    sub (toRT x) (p ++ [k]) = cs[k]? := by
  rw [sub_append, hs]; rfl

/-- The children of the node at a valid address. -/
theorem enc_child_iff {a : Tok} {cs : List RT} (u : encoding.Univ x)
    (hs : sub (toRT x) u.1 = some (.node a cs)) (y : encoding.Univ x) :
    Child u y ↔ ∃ k < cs.length, y.1 = u.1 ++ [k] := by
  rw [enc_child]
  constructor
  · rintro ⟨hd, hne⟩
    refine ⟨y.1.getLast hne, ?_, ?_⟩
    · have hv := enc_valid y
      have hy : y.1 = u.1 ++ [y.1.getLast hne] := by
        rw [← hd]; exact (List.dropLast_append_getLast hne).symm
      rw [hy, enc_sub_child hs] at hv
      simpa using hv
    · rw [← hd]; exact (List.dropLast_append_getLast hne).symm
  · rintro ⟨k, -, hk⟩
    rw [hk]
    simp

theorem enc_lab_child {a : Tok} {cs : List RT} (u : encoding.Univ x)
    (hs : sub (toRT x) u.1 = some (.node a cs)) (y : encoding.Univ x) {k : ℕ} (hk : k < cs.length)
    (hy : y.1 = u.1 ++ [k]) (t : Tok) : Lab t y ↔ cs[k].tok = t := by
  rw [enc_lab, hy, enc_sub_child hs, List.getElem?_eq_getElem hk]
  simp

theorem repL_iff {A : Type} [L.Structure A] :
    ∀ (ys : List A) (cs : List RT), RepL ys cs ↔ ys.length = cs.length ∧
      ∀ (i : ℕ) (h : i < ys.length) (h' : i < cs.length), Rep ys[i] cs[i]
  | [], [] => by simp [RepL]
  | [], _ :: _ => by simp [RepL]
  | _ :: _, [] => by simp [RepL]
  | y :: ys, c :: cs => by
    rw [RepL, repL_iff ys cs]
    constructor
    · rintro ⟨h, hl, hr⟩
      refine ⟨by simp [hl], fun i h₁ h₂ => ?_⟩
      cases i with
      | zero => exact h
      | succ i => exact hr i (by simpa using h₁) (by simpa using h₂)
    · rintro ⟨hl, hr⟩
      exact ⟨hr 0 (by simp) (by simp), by simpa using hl, fun i h₁ h₂ =>
        hr (i + 1) (by simpa using h₁) (by simpa using h₂)⟩

/-- The node at a valid address represents the subtree at that address. -/
theorem rep_enc (s : RT) (u : encoding.Univ x) (hs : sub (toRT x) u.1 = some s) : Rep u s := by
  match s, hs with
  | .node a cs, hs =>
    let f : Fin cs.length → encoding.Univ x := fun k => ⟨u.1 ++ [(k : ℕ)], enc_child_mem hs k.2⟩
    refine ⟨?_, List.ofFn f, ?_, fun y => ?_, ?_⟩
    · rw [enc_lab, hs]; rfl
    · rw [List.pairwise_ofFn]
      intro i j hij
      rw [enc_lt_iff]
      exact append_single_lt _ hij
    · rw [enc_child_iff u hs, List.mem_ofFn]
      constructor
      · rintro ⟨k, hk, hy⟩
        exact ⟨⟨k, hk⟩, Subtype.ext hy.symm⟩
      · rintro ⟨k, rfl⟩
        exact ⟨k, k.2, rfl⟩
    · rw [repL_iff]
      refine ⟨List.length_ofFn, fun i h₁ h₂ => ?_⟩
      simp only [List.getElem_ofFn]
      exact rep_enc cs[i] (f ⟨i, h₂⟩) (by
        change sub (toRT x) (u.1 ++ [i]) = _
        rw [enc_sub_child hs, List.getElem?_eq_getElem h₂])
termination_by sizeOf s
decreasing_by
  have := List.sizeOf_lt_of_mem (List.getElem_mem h₂)
  simp only [RT.node.sizeOf_spec]
  omega

/-- The root of an encoded structure. -/
def encRoot (x : Problem.Instance) : encoding.Univ x :=
  ⟨[], (mem_univ_iff (x := x) []).mpr (by simp [sub])⟩

theorem enc_isRoot_iff (r : encoding.Univ x) : IsRoot r ↔ r = encRoot x := by
  constructor
  · intro hr
    apply Subtype.ext
    by_contra hne
    have hv : (sub (toRT x) r.1.dropLast).isSome := by
      have := enc_valid r
      rw [← List.dropLast_append_getLast hne, sub_append] at this
      cases h : sub (toRT x) r.1.dropLast <;> simp_all
    exact hr ⟨r.1.dropLast, (mem_univ_iff _).mpr hv⟩ ((enc_child _ _).mpr ⟨rfl, hne⟩)
  · rintro rfl b hb
    exact ((enc_child _ _).mp hb).2 rfl

theorem enc_shape {a : Tok} {cs : List RT} (u : encoding.Univ x)
    (hs : sub (toRT x) u.1 = some (.node a cs)) (sh : Shape) (h : ShapeOK cs sh) :
    ShapeSem u sh := by
  have mk : ∀ k (hk : k < cs.length), ∃ y : encoding.Univ x, y.1 = u.1 ++ [k] :=
    fun k hk => ⟨⟨_, enc_child_mem hs hk⟩, rfl⟩
  cases sh with
  | leaf =>
    intro y hy
    obtain ⟨k, hk, -⟩ := (enc_child_iff u hs y).mp hy
    simp [ShapeOK] at h; subst h; simp at hk
  | all S =>
    intro y hy
    obtain ⟨k, hk, hyk⟩ := (enc_child_iff u hs y).mp hy
    exact ⟨cs[k].tok, h _ (List.getElem_mem hk), (enc_lab_child u hs y hk hyk _).mpr rfl⟩
  | seq2 S₁ S₂ =>
    obtain ⟨c₁, c₂, rfl, h₁, h₂⟩ := h
    obtain ⟨y₁, hy₁⟩ := mk 0 (by simp)
    obtain ⟨y₂, hy₂⟩ := mk 1 (by simp)
    refine ⟨y₁, y₂, ?_, ⟨_, h₁, (enc_lab_child u hs y₁ (by simp) hy₁ _).mpr rfl⟩,
      ⟨_, h₂, (enc_lab_child u hs y₂ (by simp) hy₂ _).mpr rfl⟩, fun z => ?_⟩
    · rw [enc_lt_iff, hy₁, hy₂]; exact append_single_lt _ (by decide)
    · rw [enc_child_iff u hs z]
      constructor
      · rintro ⟨k, hk, hz⟩
        simp only [List.length_cons, List.length_nil] at hk
        interval_cases k
        · left; exact Subtype.ext (hz.trans hy₁.symm)
        · right; exact Subtype.ext (hz.trans hy₂.symm)
      · rintro (rfl | rfl)
        · exact ⟨0, by simp, hy₁⟩
        · exact ⟨1, by simp, hy₂⟩
  | seq3 S₁ S₂ S₃ =>
    obtain ⟨c₁, c₂, c₃, rfl, h₁, h₂, h₃⟩ := h
    obtain ⟨y₁, hy₁⟩ := mk 0 (by simp)
    obtain ⟨y₂, hy₂⟩ := mk 1 (by simp)
    obtain ⟨y₃, hy₃⟩ := mk 2 (by simp)
    refine ⟨y₁, y₂, y₃, ?_, ?_, ⟨_, h₁, (enc_lab_child u hs y₁ (by simp) hy₁ _).mpr rfl⟩,
      ⟨_, h₂, (enc_lab_child u hs y₂ (by simp) hy₂ _).mpr rfl⟩,
      ⟨_, h₃, (enc_lab_child u hs y₃ (by simp) hy₃ _).mpr rfl⟩, fun z => ?_⟩
    · rw [enc_lt_iff, hy₁, hy₂]; exact append_single_lt _ (by decide)
    · rw [enc_lt_iff, hy₂, hy₃]; exact append_single_lt _ (by decide)
    · rw [enc_child_iff u hs z]
      constructor
      · rintro ⟨k, hk, hz⟩
        simp only [List.length_cons, List.length_nil] at hk
        interval_cases k
        · left; exact Subtype.ext (hz.trans hy₁.symm)
        · right; left; exact Subtype.ext (hz.trans hy₂.symm)
        · right; right; exact Subtype.ext (hz.trans hy₃.symm)
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by simp, hy₁⟩
        · exact ⟨1, by simp, hy₂⟩
        · exact ⟨2, by simp, hy₃⟩

theorem enc_isTree : IsTree (encoding.Univ x) := by
  refine ⟨fun a b c => ?_, fun a b hab => ?_, fun a => ?_, encRoot x,
    (enc_isRoot_iff _).mpr rfl, fun r hr => (enc_isRoot_iff r).mp hr⟩
  · simp only [enc_le]
    exact ⟨le_refl _, le_trans, fun h₁ h₂ => Subtype.ext (le_antisymm h₁ h₂), le_total _ _⟩
  · obtain ⟨hd, hne⟩ := (enc_child a b).mp hab
    rw [enc_lt_iff, ← hd, ← List.dropLast_append_getLast hne, List.dropLast_concat]
    exact lt_append_single _ _
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (enc_valid a)
    refine ⟨s.tok, (enc_lab _ _).mpr (by rw [hs]; rfl), fun t ht => ?_⟩
    rw [enc_lab, hs] at ht
    simpa using ht.symm

theorem enc_wf : WF (encoding.Univ x) := by
  refine ⟨enc_isTree, fun a b c h₁ h₂ => ?_, fun r hr => ?_, fun u t ht => ?_⟩
  · exact Subtype.ext (((enc_child a c).mp h₁).1.symm.trans ((enc_child b c).mp h₂).1)
  · rw [(enc_isRoot_iff r).mp hr, enc_lab]
    simp [encRoot, sub, toRT, RT.tok]
  · obtain ⟨⟨a, cs⟩, hs⟩ := Option.isSome_iff_exists.mp (enc_valid u)
    have hta : a = t := by rw [enc_lab, hs] at ht; simpa [RT.tok] using ht
    subst hta
    have hok := allOK_sub (toRT x) u.1 _ (allOK_toRT x) hs
    exact enc_shape u hs _ ((allOK_node a cs).mp hok).1

theorem holds_enc : Holds (encoding.Univ x) ↔ Problem.IsYes x := by
  have hrep : Rep (encRoot x) (toRT x) := rep_enc _ _ (by simp [encRoot, sub])
  constructor
  · rintro ⟨-, r, hr, t, hrt, hy⟩
    rw [(enc_isRoot_iff r).mp hr] at hrt
    have hanti : ∀ a b : encoding.Univ x, Le a b → Le b a → a = b := fun a b h₁ h₂ =>
      (enc_isTree.1 a b b).2.2.1 h₁ h₂
    have hlab : ∀ (a : encoding.Univ x) t t', Lab t a → Lab t' a → t = t' := fun a t t' h h' => by
      obtain ⟨s, -, hs⟩ := enc_isTree.2.2.1 a
      exact (hs t h).trans (hs t' h').symm
    rw [rep_unique hanti hlab t _ _ hrt hrep, fromRT_toRT, isYes_capInst] at hy
    exact hy
  · intro hy
    refine ⟨enc_isTree, encRoot x, (enc_isRoot_iff _).mpr rfl, toRT x, hrep, ?_⟩
    rw [fromRT_toRT, isYes_capInst]
    exact hy

end Encoded

/-- **Faithfulness**: an encoded instance is well formed, and is a yes-instance of `problem`
exactly when the instance is a yes-instance. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := fun _ =>
  ⟨fun h => ⟨realize_wfSentence.mpr enc_wf, holds_enc.mpr h⟩, fun h => holds_enc.mp h.2⟩

/-! ## The decoding -/

instance : Fintype Tok := ⟨allToks.toFinset, fun t => List.mem_toFinset.mpr (mem_allToks t)⟩

section Decoder

variable (S : FinPresentation L)

instance decLe (a b : Fin S.card) : Decidable (Le a b) :=
  inferInstanceAs (Decidable (S.relBool leSym ![a, b] = true))

instance decChild (a b : Fin S.card) : Decidable (Child a b) :=
  inferInstanceAs (Decidable (S.relBool childSym ![a, b] = true))

instance decLab (t : Tok) (a : Fin S.card) : Decidable (Lab t a) :=
  inferInstanceAs (Decidable (S.relBool (labSym t) ![a] = true))

instance decLt (a b : Fin S.card) : Decidable (Lt a b) :=
  inferInstanceAs (Decidable (Le a b ∧ a ≠ b))

instance decIsRoot (a : Fin S.card) : Decidable (IsRoot a) :=
  inferInstanceAs (Decidable (∀ b, ¬ Child b a))

instance decIsTree : Decidable (IsTree (Fin S.card)) := by
  unfold IsTree; infer_instance

/-- The label of an element (the first one, in the order of `allToks`). -/
def labelOf (a : Fin S.card) : Tok :=
  (allToks.find? fun t => decide (Lab t a)).getD .tally

/-- The children of an element, in increasing order. -/
def childrenOf (a : Fin S.card) : List (Fin S.card) :=
  ((List.finRange S.card).filter fun b => decide (Child a b)).mergeSort
    fun b c => decide (Le b c)

/-- The tree below an element: the label of the element, and the trees below its children, in
increasing order. Every call spends one unit of the budget. -/
def buildB (a : Fin S.card) : Coding.Budget RT :=
  Coding.Budget.fix (fun rec a => do
    let cs ← (childrenOf S a).mapM rec
    pure (.node (labelOf S a) cs)) a

/-- The expression written by a tree, as `exprOf`. Every call spends one unit of the budget. -/
def exprOfB (t : RT) : Coding.Budget Problem.Expr :=
  Coding.Budget.fix (fun rec t => match t with
    | .node .db cs => pure (.db cs.length)
    | .node .ext cs => pure (.ext cs.length)
    | .node .const cs => pure (.const (cs.map numOf))
    | .node .union [a, b] => do
        let x ← rec a
        let y ← rec b
        pure (.union x y)
    | .node .diff [a, b] => do
        let x ← rec a
        let y ← rec b
        pure (.diff x y)
    | .node .prod [a, b] => do
        let x ← rec a
        let y ← rec b
        pure (.prod x y)
    | .node .select [i, j, e] => do
        let x ← rec e
        pure (.select (numOf i) (numOf j) x)
    | .node .proj [s, e] => do
        let x ← rec e
        pure (.proj (numsOf s) x)
    | _ => pure (.const [])) t

/-- The instance written by a tree, as `fromRT`. -/
def fromRTB (t : RT) : Coding.Budget Problem.Instance :=
  match t with
  | .node _ [s, a, e] => do
      let x ← exprOfB e
      pure ⟨numsOf s, a.cs.map entryOf, x⟩
  | _ => pure ⟨[], [], .const []⟩

/-- The roots of a presented structure. -/
def roots : List (Fin S.card) := (List.finRange S.card).filter fun a => decide (IsRoot a)

/-- **The decoder**: on a presented tree (`IsTree`), read the tree below its root, and the
instance it writes, each on a budget of `S.card` calls; `none` otherwise, or when a budget does
not suffice. -/
def decode : Option Problem.Instance :=
  if IsTree (Fin S.card) then
    match roots S with
    | r :: _ =>
      match (buildB S r).run S.card with
      | some t => (fromRTB t).run S.card
      | none => none
    | [] => none
  else none

variable {S}

theorem labelOf_spec (h : IsTree (Fin S.card)) (a : Fin S.card) : Lab (labelOf S a) a := by
  obtain ⟨t, ht, -⟩ := h.2.2.1 a
  have hs : (allToks.find? fun t => decide (Lab t a)).isSome :=
    List.find?_isSome.mpr ⟨t, mem_allToks t, decide_eq_true ht⟩
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp hs
  rw [labelOf, ht', Option.getD_some]
  have := List.find?_some ht'
  exact of_decide_eq_true this

/-- The number of elements above `a`. -/
def above (a : Fin S.card) : ℕ := (Finset.univ.filter fun z => Lt a z).card

theorem lt_trans' (h : IsTree (Fin S.card)) {a b c : Fin S.card} (hab : Lt a b) (hbc : Lt b c) :
    Lt a c := by
  refine ⟨(h.1 a b c).2.1 hab.1 hbc.1, fun hac => ?_⟩
  subst hac
  exact hab.2 ((h.1 a b b).2.2.1 hab.1 hbc.1)

theorem above_lt (h : IsTree (Fin S.card)) {a b : Fin S.card} (hab : Lt a b) :
    above b < above a := by
  apply Finset.card_lt_card
  refine ⟨fun z hz => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact lt_trans' h hab hz
  · have : b ∈ Finset.univ.filter fun z => Lt b z :=
      hsub (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hab)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.2 rfl

theorem above_lt_card (a : Fin S.card) : above a < S.card := by
  have : (Finset.univ.filter fun z => Lt a z) ⊂ Finset.univ :=
    ⟨Finset.subset_univ _, fun hsub => by
      have := hsub (Finset.mem_univ a)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this.2 rfl⟩
  simpa [above] using Finset.card_lt_card this

theorem repL_map {A : Type} [L.Structure A] (f : A → RT) :
    ∀ ys : List A, (∀ y ∈ ys, Rep y (f y)) → RepL ys (ys.map f)
  | [], _ => trivial
  | y :: ys, h => ⟨h y (by simp), repL_map f ys fun z hz => h z (by simp [hz])⟩

theorem childrenOf_pairwise (h : IsTree (Fin S.card)) (a : Fin S.card) :
    (childrenOf S a).Pairwise Lt := by
  have hle : (childrenOf S a).Pairwise fun b c => decide (Le b c) = true :=
    List.pairwise_mergeSort (fun b c d hbc hcd => decide_eq_true
      ((h.1 b c d).2.1 (of_decide_eq_true hbc) (of_decide_eq_true hcd)))
      (fun b c => by
        rcases (h.1 b c c).2.2.2 with hbc | hcb
        · simp [hbc]
        · simp [hcb]) _
  have hnd : (childrenOf S a).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr ((List.nodup_finRange _).filter _)
  exact (hle.and hnd).imp fun ⟨h₁, h₂⟩ => ⟨of_decide_eq_true h₁, h₂⟩

theorem mem_childrenOf (a b : Fin S.card) : b ∈ childrenOf S a ↔ Child a b := by
  simp [childrenOf, List.mem_mergeSort]

/-! ### Budgets: the expression reader -/

/-- The step of `exprOfB`. -/
def exprF : (RT → Coding.Budget Problem.Expr) → RT → Coding.Budget Problem.Expr :=
  fun rec t => match t with
    | .node .db cs => pure (.db cs.length)
    | .node .ext cs => pure (.ext cs.length)
    | .node .const cs => pure (.const (cs.map numOf))
    | .node .union [a, b] => do
        let x ← rec a
        let y ← rec b
        pure (.union x y)
    | .node .diff [a, b] => do
        let x ← rec a
        let y ← rec b
        pure (.diff x y)
    | .node .prod [a, b] => do
        let x ← rec a
        let y ← rec b
        pure (.prod x y)
    | .node .select [i, j, e] => do
        let x ← rec e
        pure (.select (numOf i) (numOf j) x)
    | .node .proj [s, e] => do
        let x ← rec e
        pure (.proj (numsOf s) x)
    | _ => pure (.const [])

theorem exprOfB_eq (t : RT) : exprOfB t = Coding.Budget.fix exprF t := rfl

theorem nodes_pos (t : RT) : 1 ≤ nodes t := by
  cases t; simp [nodes]

/-- With a budget and a depth at least the number of nodes, the reader of expressions returns
`exprOf`. -/
theorem exprF_total : ∀ (k : ℕ) (t : RT) (n : ℕ), nodes t ≤ k → nodes t ≤ n →
    ∃ m, (Coding.Budget.fixAux exprF k t).raw n = some (exprOf t, m) ∧ n - nodes t ≤ m
  | 0, t, _, hk, _ => absurd hk (by have := nodes_pos t; omega)
  | k + 1, t, 0, _, hn => absurd hn (by have := nodes_pos t; omega)
  | k + 1, .node tok cs, n + 1, hk, hn => by
    rw [Coding.Budget.raw_fixAux_succ]
    have two : ∀ (a b : RT) (f : Problem.Expr → Problem.Expr → Problem.Expr) (N : ℕ),
        1 + nodes a + nodes b ≤ N → N ≤ k + 1 → N ≤ n + 1 →
        ∃ m, (do
          let x ← Coding.Budget.fixAux exprF k a
          let y ← Coding.Budget.fixAux exprF k b
          pure (f x y) : Coding.Budget Problem.Expr).raw n = some (f (exprOf a) (exprOf b), m) ∧
          n + 1 - N ≤ m := by
      intro a b f N hN hk hn
      obtain ⟨m₁, h₁, hm₁⟩ := exprF_total k a n (by omega) (by omega)
      obtain ⟨m₂, h₂, hm₂⟩ := exprF_total k b m₁ (by omega) (by omega)
      exact ⟨m₂, by simp only [Coding.Budget.raw_bind, h₁, h₂, Coding.Budget.raw_pure],
        by omega⟩
    have one : ∀ (e : RT) (f : Problem.Expr → Problem.Expr) (N : ℕ),
        1 + nodes e ≤ N → N ≤ k + 1 → N ≤ n + 1 →
        ∃ m, (do
          let x ← Coding.Budget.fixAux exprF k e
          pure (f x) : Coding.Budget Problem.Expr).raw n = some (f (exprOf e), m) ∧
          n + 1 - N ≤ m := by
      intro e f N hN hk hn
      obtain ⟨m₁, h₁, hm₁⟩ := exprF_total k e n (by omega) (by omega)
      exact ⟨m₁, by simp only [Coding.Budget.raw_bind, h₁, Coding.Budget.raw_pure], by omega⟩
    simp only [nodes] at hk hn ⊢
    cases tok <;>
      first
      | exact ⟨n, rfl, by omega⟩
      | (rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, cs⟩⟩⟩⟩ <;>
          first
          | exact ⟨n, rfl, by omega⟩
          | (simp only [nodesL] at hk hn ⊢
             first
             | exact two _ _ _ _ (by omega) hk hn
             | exact one _ _ _ (by omega) hk hn))

theorem exprOfB_run (t : RT) (n : ℕ) (h : nodes t ≤ n) :
    (exprOfB t).run n = some (exprOf t) := by
  obtain ⟨m, hm, -⟩ := exprF_total n t n h h
  rw [Coding.Budget.run_eq_some, exprOfB_eq]
  exact ⟨m, hm⟩

theorem fromRTB_run (t : RT) (n : ℕ) (h : nodes t ≤ n) :
    (fromRTB t).run n = some (fromRT t) := by
  rcases t with ⟨tok, _ | ⟨s, _ | ⟨a, _ | ⟨e, _ | ⟨f, cs⟩⟩⟩⟩⟩ <;> try rfl
  simp only [nodes, nodesL] at h
  obtain ⟨m, hm⟩ := Coding.Budget.run_eq_some.mp (exprOfB_run e n (by omega))
  rw [Coding.Budget.run_eq_some]
  exact ⟨m, by simp only [fromRTB, Coding.Budget.raw_bind, hm, Coding.Budget.raw_pure]; rfl⟩

/-! ### Budgets: the tree reader -/

/-- The step of `buildB`. -/
def buildF : (Fin S.card → Coding.Budget RT) → Fin S.card → Coding.Budget RT :=
  fun rec a => do
    let cs ← (childrenOf S a).mapM rec
    pure (.node (labelOf S a) cs)

theorem buildB_eq (a : Fin S.card) : buildB S a = Coding.Budget.fix buildF a := rfl

/-- What the tree reader returns is represented by the element, and spends one unit per
node. -/
theorem buildF_sound (h : IsTree (Fin S.card)) : ∀ (k : ℕ) (a : Fin S.card) (n : ℕ) (t : RT)
    (m : ℕ), (Coding.Budget.fixAux buildF k a).raw n = some (t, m) →
    Rep a t ∧ m + nodes t = n
  | 0, _, _, _, _, hr => by simp at hr
  | k + 1, _, 0, _, _, hr => by simp at hr
  | k + 1, a, n + 1, t, m, hr => by
    rw [Coding.Budget.raw_fixAux_succ] at hr
    have hl : ∀ (ys : List (Fin S.card)) (n : ℕ) (cs : List RT) (m : ℕ),
        (ys.mapM (Coding.Budget.fixAux buildF k)).raw n = some (cs, m) →
        RepL ys cs ∧ m + nodesL cs = n := by
      intro ys
      induction ys with
      | nil =>
        intro n cs m hr
        simp only [List.mapM_nil, Coding.Budget.raw_pure, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact ⟨trivial, by simp [nodesL]⟩
      | cons y ys ih =>
        intro n cs m hr
        simp only [List.mapM_cons, Coding.Budget.raw_bind] at hr
        rcases h₁ : (Coding.Budget.fixAux buildF k y).raw n with _ | ⟨c, m₁⟩ <;>
          rw [h₁] at hr
        · exact absurd hr (by simp)
        simp only at hr
        rcases h₂ : (ys.mapM (Coding.Budget.fixAux buildF k)).raw m₁ with _ | ⟨cs', m₂⟩ <;>
          rw [h₂] at hr
        · exact absurd hr (by simp)
        simp only [Coding.Budget.raw_pure, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨r₁, e₁⟩ := buildF_sound h k y n c m₁ h₁
        obtain ⟨r₂, e₂⟩ := ih _ _ _ h₂
        exact ⟨⟨r₁, r₂⟩, by simp only [nodesL]; omega⟩
    simp only [buildF, Coding.Budget.raw_bind] at hr
    rcases h₁ : ((childrenOf S a).mapM (Coding.Budget.fixAux buildF k)).raw n with _ | ⟨cs, m₁⟩ <;>
      rw [h₁] at hr
    · exact absurd hr (by simp)
    simp only [Coding.Budget.raw_pure, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨r₁, e₁⟩ := hl _ _ _ _ h₁
    exact ⟨⟨labelOf_spec h a, childrenOf S a, childrenOf_pairwise h a,
      fun y => (mem_childrenOf a y).symm, r₁⟩, by simp only [nodes]; omega⟩

/-- The elements met when reading the tree below `a`, up to depth `j`. -/
def visit : ℕ → Fin S.card → List (Fin S.card)
  | 0, a => [a]
  | j + 1, a => a :: (childrenOf S a).flatMap (visit j)

/-- The tree reader succeeds on a budget and a depth at least the number of elements met. -/
theorem buildF_total (h : IsTree (Fin S.card)) : ∀ (j : ℕ) (a : Fin S.card), above a < j →
    ∀ (k n : ℕ), (visit j a).length ≤ k → (visit j a).length ≤ n →
    ∃ p, (Coding.Budget.fixAux buildF k a).raw n = some p ∧ n - (visit j a).length ≤ p.2
  | 0, _, ha, _, _, _, _ => absurd ha (Nat.not_lt_zero _)
  | j + 1, a, ha, k, n, hk, hn => by
    have hlen : (visit (j + 1) a).length =
        1 + ((childrenOf S a).map fun c => (visit j c).length).sum := by
      simp [visit, List.length_flatMap, Nat.add_comm]
    rw [hlen] at hk hn
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Coding.Budget.raw_fixAux_succ]
    have hl : ∀ (ys : List (Fin S.card)), (∀ y ∈ ys, Child a y) → ∀ (n : ℕ),
        (∀ y ∈ ys, (visit j y).length ≤ k) → (ys.map fun c => (visit j c).length).sum ≤ n →
        ∃ p, (ys.mapM (Coding.Budget.fixAux buildF k)).raw n = some p ∧
          n - (ys.map fun c => (visit j c).length).sum ≤ p.2 := by
      intro ys
      induction ys with
      | nil => intro _ n _ _; exact ⟨([], n), rfl, by simp⟩
      | cons y ys ih =>
        intro hch n hk hn
        simp only [List.map_cons, List.sum_cons] at hn ⊢
        have hy : above y < j := by
          have := above_lt h (h.2.1 a y (hch y (by simp))); omega
        obtain ⟨⟨c, m₁⟩, h₁, hm₁⟩ :=
          buildF_total h j y hy k n (hk y (by simp)) (by omega)
        obtain ⟨⟨cs, m₂⟩, h₂, hm₂⟩ :=
          ih (fun z hz => hch z (by simp [hz])) m₁ (fun z hz => hk z (by simp [hz])) (by omega)
        refine ⟨(c :: cs, m₂), ?_, by simp only at hm₁ hm₂ ⊢; omega⟩
        simp only [List.mapM_cons, Coding.Budget.raw_bind, h₁, h₂, Coding.Budget.raw_pure]
    have hsum : ∀ y ∈ childrenOf S a, (visit j y).length ≤ k := by
      intro y hy
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun c => (visit j c).length) hy)
      omega
    obtain ⟨⟨cs, m₁⟩, h₁, hm₁⟩ :=
      hl (childrenOf S a) (fun y hy => (mem_childrenOf a y).mp hy) n hsum (by omega)
    refine ⟨(.node (labelOf S a) cs, m₁), ?_, by simp only at hm₁ ⊢; omega⟩
    simp only [buildF, Coding.Budget.raw_bind, h₁, Coding.Budget.raw_pure]

/-! ### Well-formed structures: no element is met twice -/

theorem le_refl' (h : IsTree (Fin S.card)) (a : Fin S.card) : Le a a := (h.1 a a a).1

theorem le_trans' (h : IsTree (Fin S.card)) {a b c : Fin S.card} (hab : Le a b) (hbc : Le b c) :
    Le a c := (h.1 a b c).2.1 hab hbc

theorem le_antisymm' (h : IsTree (Fin S.card)) {a b : Fin S.card} (hab : Le a b) (hba : Le b a) :
    a = b := (h.1 a b b).2.2.1 hab hba

theorem le_of_mem_visit (h : IsTree (Fin S.card)) :
    ∀ (j : ℕ) (a z : Fin S.card), z ∈ visit j a → Le a z
  | 0, a, z, hz => by simp [visit] at hz; rw [hz]; exact le_refl' h a
  | j + 1, a, z, hz => by
    simp only [visit, List.mem_cons, List.mem_flatMap] at hz
    rcases hz with rfl | ⟨c, hc, hz⟩
    · exact le_refl' h z
    · exact le_trans' h (h.2.1 a c ((mem_childrenOf a c).mp hc)).1 (le_of_mem_visit h j c z hz)

theorem parent_of_mem_visit : ∀ (j : ℕ) (a z : Fin S.card), z ∈ visit j a →
    z = a ∨ ∃ p, Child p z ∧ p ∈ visit j a
  | 0, a, z, hz => by simp [visit] at hz; exact Or.inl hz
  | j + 1, a, z, hz => by
    simp only [visit, List.mem_cons, List.mem_flatMap] at hz
    rcases hz with rfl | ⟨c, hc, hz⟩
    · exact Or.inl rfl
    · right
      rcases parent_of_mem_visit j c z hz with rfl | ⟨p, hp, hpv⟩
      · exact ⟨a, (mem_childrenOf a z).mp hc, by simp [visit]⟩
      · refine ⟨p, hp, ?_⟩
        simp only [visit, List.mem_cons, List.mem_flatMap]
        exact Or.inr ⟨c, hc, hpv⟩

/-- The number of elements below `a`. -/
def below (a : Fin S.card) : ℕ := (Finset.univ.filter fun z => Lt z a).card

theorem below_lt (h : IsTree (Fin S.card)) {a b : Fin S.card} (hab : Lt a b) :
    below a < below b := by
  apply Finset.card_lt_card
  refine ⟨fun z hz => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact lt_trans' h hz hab
  · have : a ∈ Finset.univ.filter fun z => Lt z a :=
      hsub (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hab)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.2 rfl

theorem visit_disjoint (hW : WF (Fin S.card)) (j : ℕ) {a c c' : Fin S.card}
    (hc : Child a c) (hc' : Child a c') :
    ∀ (N : ℕ) (z : Fin S.card), below z < N → z ∈ visit j c → z ∈ visit j c' → c = c'
  | 0, _, hN, _, _ => absurd hN (Nat.not_lt_zero _)
  | N + 1, z, hN, hz, hz' => by
    have h := hW.1
    have hup := hW.2.1
    have side : ∀ {c c' : Fin S.card}, Child a c → Child a c' → z = c →
        ∀ p, Child p z → p ∈ visit j c' → False := by
      intro c c' hc hc' hzc p hp hpv
      subst hzc
      have : p = a := hup p a z hp hc
      subst this
      have hlt := h.2.1 p c' hc'
      exact hlt.2 (le_antisymm' h hlt.1 (le_of_mem_visit h j c' p hpv))
    rcases parent_of_mem_visit j c z hz with hzc | ⟨p, hp, hpv⟩ <;>
      rcases parent_of_mem_visit j c' z hz' with hzc' | ⟨p', hp', hpv'⟩
    · exact hzc.symm.trans hzc'
    · exact (side hc hc' hzc p' hp' hpv').elim
    · exact (side hc' hc hzc' p hp hpv).elim
    · have : p' = p := hup p' p z hp' hp
      subst this
      have := below_lt h (h.2.1 p' z hp)
      exact visit_disjoint hW j hc hc' N p' (by omega) hpv hpv'

theorem visit_nodup (hW : WF (Fin S.card)) : ∀ (j : ℕ) (a : Fin S.card), (visit j a).Nodup
  | 0, a => by simp [visit]
  | j + 1, a => by
    have h := hW.1
    simp only [visit, List.nodup_cons, List.mem_flatMap, not_exists, not_and]
    refine ⟨fun c hc ha => ?_, ?_⟩
    · have hlt := h.2.1 a c ((mem_childrenOf a c).mp hc)
      exact hlt.2 (le_antisymm' h hlt.1 (le_of_mem_visit h j c a ha))
    · rw [List.nodup_flatMap]
      refine ⟨fun c _ => visit_nodup hW j c, ?_⟩
      refine (childrenOf_pairwise h a).imp_of_mem fun {c c'} hc hc' hlt => ?_
      intro z hz hz'
      exact hlt.2 (visit_disjoint hW j ((mem_childrenOf a c).mp hc)
        ((mem_childrenOf a c').mp hc') _ z (Nat.lt_succ_self _) hz hz')

theorem length_visit_le (hW : WF (Fin S.card)) (j : ℕ) (a : Fin S.card) :
    (visit j a).length ≤ S.card := by
  simpa using (visit_nodup hW j a).length_le_card

/-! ### Soundness and totality of the decoder -/

theorem holds_iff_rep (h : IsTree (Fin S.card)) {r : Fin S.card} (hr : IsRoot r) {t : RT}
    (hrep : Rep r t) : Holds (Fin S.card) ↔ Problem.IsYes (fromRT t) := by
  obtain ⟨r₀, -, hr₀⟩ := h.2.2.2
  have hanti : ∀ a b : Fin S.card, Le a b → Le b a → a = b := fun a b h₁ h₂ =>
    (h.1 a b b).2.2.1 h₁ h₂
  have hlab : ∀ (a : Fin S.card) t t', Lab t a → Lab t' a → t = t' := fun a t t' h₁ h₂ => by
    obtain ⟨s, -, hs⟩ := h.2.2.1 a
    exact (hs t h₁).trans (hs t' h₂).symm
  constructor
  · rintro ⟨-, r', hr', t', hrt, hy⟩
    have : r' = r := (hr₀ r' hr').trans (hr₀ r hr).symm
    subst this
    rwa [rep_unique hanti hlab t' r' _ hrt hrep] at hy
  · intro hy
    exact ⟨h, r, hr, _, hrep, hy⟩

theorem buildB_run (h : IsTree (Fin S.card)) {r : Fin S.card} {t : RT}
    (ht : (buildB S r).run S.card = some t) : Rep r t ∧ nodes t ≤ S.card := by
  obtain ⟨m, hm⟩ := Coding.Budget.run_eq_some.mp ht
  rw [buildB_eq, Coding.Budget.raw_fix] at hm
  obtain ⟨h₁, h₂⟩ := buildF_sound h S.card r S.card t m hm
  exact ⟨h₁, by omega⟩

theorem decode_sound (x : Problem.Instance) (hx : x ∈ decode S) :
    Problem.IsYes x ↔ problem (Fin S.card) := by
  unfold decode at hx
  split_ifs at hx with h
  swap
  · simp at hx
  split at hx
  · next r rs hrs =>
    have hr : IsRoot r := by
      have : r ∈ roots S := by rw [hrs]; simp
      simpa [roots] using this
    split at hx
    · next t ht =>
      obtain ⟨hrep, hn⟩ := buildB_run h ht
      rw [fromRTB_run t S.card hn, Option.mem_def, Option.some.injEq] at hx
      subst hx
      exact (holds_iff_rep h hr hrep).symm
    · simp at hx
  · simp at hx

theorem decode_total (_hpos : 0 < S.card) (hW : wellFormed (Fin S.card)) :
    (decode S).isSome := by
  have hwf := realize_wfSentence.mp hW
  have h := hwf.1
  obtain ⟨r, hr, -⟩ := h.2.2.2
  have hmem : r ∈ roots S := by simpa [roots] using hr
  unfold decode
  simp only [h, ↓reduceIte]
  split
  · next r' rs hrs =>
    have hlen := length_visit_le hwf S.card r'
    obtain ⟨⟨t, m⟩, hp, -⟩ := buildF_total h S.card r' (above_lt_card r') S.card S.card hlen hlen
    have ht : (buildB S r').run S.card = some t := by
      rw [Coding.Budget.run_eq_some, buildB_eq, Coding.Budget.raw_fix]
      exact ⟨m, hp⟩
    rw [ht]
    simp only
    rw [fromRTB_run t S.card (buildB_run h ht).2]
    rfl
  · next hrs => rw [hrs] at hmem; simp at hmem

end Decoder

/-- **The decoding** of well-formed structures into instances. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec := decode
  sound _ := decode_sound
  total _ := decode_total

end Spec

/-- **Proposition 18, item 3 (testability)**: deciding whether an RA expression is testable is
co-RE-hard, on well-formed encoded instances. -/
def MainStatement : Prop := DescriptiveComplexity.coRE.Hard (Spec.wellFormed ⊓ Spec.problem)
