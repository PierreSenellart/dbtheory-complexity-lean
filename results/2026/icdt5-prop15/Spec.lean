import Problem
import DescriptiveComplexity
import Coding

/-!
# Entailment of arithmetic filter formulas, on finite structures

The decision problem of `Problem.lean` (does `F ⊨ G` hold for filter formulas `F, G ∈ F_k`
over the filter predicates `x = y + z`, `x = y · z` and `x = n`?) as a problem on finite
relational structures, with an encoding of the concrete instances, a well-formedness
sentence, a faithfulness proof, a computable decoding, and the statement of Proposition 15
of Hanisch and Krötzsch (ICDT 2026) as co-RE-hardness on well-formed structures.

## The structures

A structure has two sorts of elements, told apart by unary *kind* predicates:

* **bit positions** (`fePos`), linearly ordered by `feLt`. A natural number is written in
  binary as a set of positions: the position of rank `j` (the `j`-th position in the order,
  from `0`) carries the place value `2 ^ j`;
* **formula nodes**, each of exactly one kind: an atom `i ≈ j + l` (`feIsAdd`), an atom
  `i ≈ j · l` (`feIsMul`), an atom `i ≈ n` (`feIsEq`), the constants `⊤` (`feIsTop`) and
  `⊥` (`feIsBot`), or a connective `∧` (`feIsAnd`) or `∨` (`feIsOr`). A connective node points
  to its two operands with `feLeft` and `feRight`. The formulas `F` and `G` are the trees
  below the nodes marked `feRootF` and `feRootG`.

Numbers are written in binary, on the positions:

* the arity `k` is the set of positions marked `feKBit`;
* the markers of an atom node `x` are the sets `{p | feBit1 x p}`, `{p | feBit2 x p}` and
  `{p | feBit3 x p}` (first, second and third marker; an atom `i ≈ n` has one marker, `i`,
  written with `feBit1`);
* the constant `n` of an atom `i ≈ n` at node `x` is the set `{p | feCBit x p}`.

## The semantics (`problem`)

`Accepts` reads the instance off the structure: the arity `k` is the number written by
`feKBit`, and a tuple `c ∈ C^k` satisfies a node by the clauses of `Problem.Formula.Holds`,
an atom node being evaluated as the filter atom of `Problem.lean` whose markers and constant
are the numbers written at the node. The trees are unfolded to depth at most the number of
elements of the structure (`eval`, `inRange`), so that the semantics is a total predicate on
all structures; on well-formed structures, where operands come strictly later in a linear
order, no tree is deeper than that. A structure is a yes-instance when, for its roots of `F`
and `G`, `k > 0`, every marker lies in `N_k = {1, …, k}`, and `F ⊨ G`.

## Well-formedness (`wfSentence`)

`feLt` is a strict linear order; each element has exactly one kind; operands are formula
nodes that come after their connective, which has exactly one first and one second operand;
each node is an operand of at most one connective, in one direction; the parentless formula
nodes are exactly the two roots, one for `F` and one for `G`, distinct; binary digits sit on
positions and belong to atom nodes of the matching kinds. The formula nodes thus form two
disjoint finite trees.

## The encoding and the decoding

`encoding` puts on an instance `⟨k, F, G⟩` one element per node of `F` and of `G` (addressed
by its path from the root) and the bit positions `0, …, size x`, ordered after the nodes;
the nodes are ordered so that operands come after their connective. `decoding` reads a
presented structure back: if each element has at most one kind, connectives have unique
operands and roots are unique, it returns the arity written by `feKBit` and the two formulas
read off the trees below the roots; otherwise `none`. Each formula is read by a recursion on a
budget (`Coding.Budget.fix`) of the number of elements, one unit per node read; the decoder
returns `none` when a budget does not suffice.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace FirstOrder.Language

/-- The relational vocabulary of filter-entailment instances: bit positions with their
order, the kinds of formula nodes, the operand pointers of connectives, the two roots, and
the binary digits of the arity, of the markers and of the constants. -/
fo_language filterEntailment with fe where
  /-- `lt p q`: `p` comes strictly before `q` in the order of the structure. -/
  lt : 2
  /-- `pos p`: `p` is a bit position. -/
  pos : 1
  /-- `kBit p`: the binary digit of the arity `k` at position `p` is `1`. -/
  kBit : 1
  /-- `isAdd x`: `x` is an atom `i ≈ j + l`. -/
  isAdd : 1
  /-- `isMul x`: `x` is an atom `i ≈ j · l`. -/
  isMul : 1
  /-- `isEq x`: `x` is an atom `i ≈ n`. -/
  isEq : 1
  /-- `isTop x`: `x` is the constant `⊤`. -/
  isTop : 1
  /-- `isBot x`: `x` is the constant `⊥`. -/
  isBot : 1
  /-- `isAnd x`: `x` is a conjunction. -/
  isAnd : 1
  /-- `isOr x`: `x` is a disjunction. -/
  isOr : 1
  /-- `left x y`: `y` is the first operand of the connective `x`. -/
  left : 2
  /-- `right x y`: `y` is the second operand of the connective `x`. -/
  right : 2
  /-- `rootF x`: `x` is the root of the formula `F`. -/
  rootF : 1
  /-- `rootG x`: `x` is the root of the formula `G`. -/
  rootG : 1
  /-- `bit1 x p`: the binary digit at position `p` of the first marker of the atom `x`
  (the marker `i` of `i ≈ j + l`, `i ≈ j · l` and `i ≈ n`) is `1`. -/
  bit1 : 2
  /-- `bit2 x p`: the binary digit at position `p` of the second marker of the atom `x`
  (the marker `j` of `i ≈ j + l` and `i ≈ j · l`) is `1`. -/
  bit2 : 2
  /-- `bit3 x p`: the binary digit at position `p` of the third marker of the atom `x`
  (the marker `l` of `i ≈ j + l` and `i ≈ j · l`) is `1`. -/
  bit3 : 2
  /-- `cBit x p`: the binary digit at position `p` of the constant `n` of the atom
  `x = (i ≈ n)` is `1`. -/
  cBit : 2

end FirstOrder.Language

namespace Spec

open Problem

/-- The vocabulary of the problem. -/
abbrev L : FirstOrder.Language := Language.filterEntailment

/-! ### Kinds of elements -/

/-- The kind of an element: a bit position, or a formula node of one of seven kinds. -/
inductive Kind : Type
  | pos
  | add
  | mul
  | eq
  | top
  | bot
  | and
  | or
  deriving DecidableEq

instance : Fintype Kind :=
  ⟨{.pos, .add, .mul, .eq, .top, .bot, .and, .or}, by intro κ; cases κ <;> simp⟩

/-- All kinds, in a fixed order. -/
def Kind.all : List Kind := [.pos, .add, .mul, .eq, .top, .bot, .and, .or]

theorem Kind.mem_all (κ : Kind) : κ ∈ Kind.all := by cases κ <;> simp [Kind.all]

/-- The unary predicate of the vocabulary marking the elements of a kind. -/
def kindSym : Kind → L.Relations 1
  | .pos => fePos
  | .add => feIsAdd
  | .mul => feIsMul
  | .eq => feIsEq
  | .top => feIsTop
  | .bot => feIsBot
  | .and => feIsAnd
  | .or => feIsOr

/-! ### Subformulas and their addresses

A node of a formula is addressed by the path from the root to it, a list of directions
(`false` for the first operand, `true` for the second), stored **in reverse**: the last
step comes first, so that the operands of the node at `r` are at `false :: r` and
`true :: r`. -/

/-- The operand of a connective in direction `c` (`false`: first, `true`: second). -/
def child : Bool → Formula → Option Formula
  | false, .and F _ => some F
  | true, .and _ G => some G
  | false, .or F _ => some F
  | true, .or _ G => some G
  | _, _ => none

/-- The subformula at a reversed path, if the path exists. -/
def subAt (φ : Formula) : List Bool → Option Formula
  | [] => some φ
  | c :: r => (subAt φ r).bind (child c)

/-- All reversed paths of a formula. -/
def paths : Formula → List (List Bool)
  | .and F G => [] :: ((paths F).map (· ++ [false]) ++ (paths G).map (· ++ [true]))
  | .or F G => [] :: ((paths F).map (· ++ [false]) ++ (paths G).map (· ++ [true]))
  | _ => [ [] ]

theorem subAt_append (φ : Formula) (c : Bool) :
    ∀ r : List Bool, subAt φ (r ++ [c]) = (child c φ).bind fun ψ => subAt ψ r
  | [] => by simp [subAt]
  | d :: r => by
    simp only [List.cons_append, subAt, subAt_append φ c r, Option.bind_assoc]

theorem subAt_leaf {φ : Formula} (h : ∀ c, child c φ = none) :
    ∀ r : List Bool, (subAt φ r).isSome ↔ r = [] := by
  intro r
  rcases List.eq_nil_or_concat r with rfl | ⟨r', c, rfl⟩
  · simp [subAt]
  · simp [subAt_append, h]

theorem mem_paths : ∀ (φ : Formula) (r : List Bool), r ∈ paths φ ↔ (subAt φ r).isSome
  | .atom _, r => by rw [subAt_leaf (fun c => by cases c <;> rfl)]; simp [paths]
  | .top, r => by rw [subAt_leaf (fun c => by cases c <;> rfl)]; simp [paths]
  | .bot, r => by rw [subAt_leaf (fun c => by cases c <;> rfl)]; simp [paths]
  | .and F G, r => by
    rcases List.eq_nil_or_concat r with rfl | ⟨r', c, rfl⟩
    · simp [paths, subAt]
    · have hF := mem_paths F r'
      have hG := mem_paths G r'
      cases c <;> simp [paths, subAt_append, child, hF, hG]
  | .or F G, r => by
    rcases List.eq_nil_or_concat r with rfl | ⟨r', c, rfl⟩
    · simp [paths, subAt]
    · have hF := mem_paths F r'
      have hG := mem_paths G r'
      cases c <;> simp [paths, subAt_append, child, hF, hG]

theorem one_le_size : ∀ φ : Formula, 1 ≤ φ.size
  | .atom a => by cases a <;> simp [Formula.size, FilterAtom.size] <;> omega
  | .top => le_rfl
  | .bot => le_rfl
  | .and _ _ => by simp [Formula.size]; omega
  | .or _ _ => by simp [Formula.size]; omega

theorem length_paths_le : ∀ φ : Formula, (paths φ).length ≤ φ.size
  | .atom a => by simpa [paths] using one_le_size (.atom a)
  | .top => le_rfl
  | .bot => le_rfl
  | .and F G => by
    have := length_paths_le F
    have := length_paths_le G
    simp [paths, Formula.size]
    omega
  | .or F G => by
    have := length_paths_le F
    have := length_paths_le G
    simp [paths, Formula.size]
    omega

theorem size_child {c : Bool} {φ ψ : Formula} (h : child c φ = some ψ) : ψ.size < φ.size := by
  cases c <;> cases φ <;> simp [child] at h <;> subst h <;> simp [Formula.size] <;> omega

theorem size_subAt (φ : Formula) : ∀ {r : List Bool} {ψ : Formula}, subAt φ r = some ψ →
    ψ.size ≤ φ.size
  | [], ψ, h => by simp [subAt] at h; subst h; exact le_rfl
  | c :: r, ψ, h => by
    simp only [subAt, Option.bind_eq_some_iff] at h
    obtain ⟨ψ', h1, h2⟩ := h
    exact (size_child h2).le.trans (size_subAt φ h1)

/-! ### The encoding -/

/-- The first marker of an atom. -/
def FilterAtom.m1 : FilterAtom → ℕ
  | .add i _ _ => i
  | .mul i _ _ => i
  | .eqNat _ i => i

/-- The second marker of an atom (`0` for an atom `i ≈ n`, which has none). -/
def FilterAtom.m2 : FilterAtom → ℕ
  | .add _ j _ => j
  | .mul _ j _ => j
  | .eqNat _ _ => 0

/-- The third marker of an atom (`0` for an atom `i ≈ n`, which has none). -/
def FilterAtom.m3 : FilterAtom → ℕ
  | .add _ _ l => l
  | .mul _ _ l => l
  | .eqNat _ _ => 0

/-- The constant `n` of an atom `i ≈ n` (`0` for the other atoms, which have none). -/
def FilterAtom.cst : FilterAtom → ℕ
  | .add _ _ _ => 0
  | .mul _ _ _ => 0
  | .eqNat n _ => n

/-- The kind of the root node of a formula. -/
def formulaKind : Formula → Kind
  | .atom (.add _ _ _) => .add
  | .atom (.mul _ _ _) => .mul
  | .atom (.eqNat _ _) => .eq
  | .top => .top
  | .bot => .bot
  | .and _ _ => .and
  | .or _ _ => .or

/-- The subformula of an instance at an address: `(false, r)` is the reversed path `r` in
`F`, `(true, r)` the reversed path `r` in `G`. -/
def subOf (x : Instance) (q : Bool × List Bool) : Option Formula :=
  subAt (bif q.1 then x.G else x.F) q.2

/-- The formula nodes of an instance: the addresses of the nodes of `F` and of `G`. -/
def NodeOf (x : Instance) : Type := {q : Bool × List Bool // (subOf x q).isSome}

instance (x : Instance) : DecidableEq (NodeOf x) :=
  inferInstanceAs (DecidableEq {q : Bool × List Bool // (subOf x q).isSome})

/-- The list of all addresses of nodes of an instance. -/
def nodeList (x : Instance) : List (Bool × List Bool) :=
  (paths x.F).map (fun r => (false, r)) ++ (paths x.G).map (fun r => (true, r))

theorem mem_nodeList (x : Instance) (q : Bool × List Bool) :
    q ∈ nodeList x ↔ (subOf x q).isSome := by
  obtain ⟨b, r⟩ := q
  cases b <;> simp [nodeList, subOf, mem_paths]

instance (x : Instance) : Fintype (NodeOf x) :=
  Fintype.subtype (nodeList x).toFinset (fun q => by simp [mem_nodeList])

/-- The universe of the encoding of an instance: its formula nodes, and the bit positions
`0, …, size x`. -/
abbrev U (x : Instance) : Type := NodeOf x ⊕ Fin (Problem.size x + 1)

/-- A numbering of reversed paths, injective, under which the operands of a node come after
the node: the binary number `1 c_m … c_1` for the reversed path `[c_1, …, c_m]`. -/
def code : List Bool → ℕ
  | [] => 1
  | c :: r => 2 * code r + c.toNat

/-- A numbering of addresses, injective, under which the operands of a node come after the
node. -/
def key (q : Bool × List Bool) : ℕ := 2 * code q.2 + q.1.toNat

/-- The kind of an element of the encoding. -/
def elemKind (x : Instance) : U x → Kind
  | .inl n => match subOf x n.1 with
    | some ψ => formulaKind ψ
    | none => .bot
  | .inr _ => .pos

/-- A number attached to an atom node of the encoding (`0` at other nodes). -/
def nodeNum (x : Instance) (sel : FilterAtom → ℕ) (n : NodeOf x) : ℕ :=
  match subOf x n.1 with
  | some (.atom a) => sel a
  | _ => 0

/-- The order of the encoding: nodes by `key`, then positions by value. -/
def ltB (x : Instance) : U x → U x → Bool
  | .inl a, .inl b => decide (key a.1 < key b.1)
  | .inl _, .inr _ => true
  | .inr _, .inl _ => false
  | .inr p, .inr q => decide (p < q)

/-- `childB x c u v`: `v` is the operand of `u` in direction `c`. -/
def childB (x : Instance) (c : Bool) : U x → U x → Bool
  | .inl a, .inl b => decide (b.1 = (a.1.1, c :: a.1.2))
  | _, _ => false

/-- `bitB x sel u v`: `u` is an atom node and the number `sel` of its atom has a `1` at the
position `v`. -/
def bitB (x : Instance) (sel : FilterAtom → ℕ) : U x → U x → Bool
  | .inl n, .inr p => (nodeNum x sel n).testBit p
  | _, _ => false

/-- `rootB x b u`: `u` is the root of `F` (`b = false`) or of `G` (`b = true`). -/
def rootB (x : Instance) (b : Bool) : U x → Bool
  | .inl n => decide (n.1 = (b, []))
  | .inr _ => false

/-- `kBitB x u`: `u` is a position at which the arity `k` has a binary digit `1`. -/
def kBitB (x : Instance) : U x → Bool
  | .inl _ => false
  | .inr p => x.k.testBit p

/-- The encoder: the relations of the encoding of an instance. -/
def encRel (x : Instance) : ∀ {n : ℕ}, L.Relations n → (Fin n → U x) → Bool
  | _, .lt => fun v => ltB x (v 0) (v 1)
  | _, .pos => fun v => elemKind x (v 0) == .pos
  | _, .kBit => fun v => kBitB x (v 0)
  | _, .isAdd => fun v => elemKind x (v 0) == .add
  | _, .isMul => fun v => elemKind x (v 0) == .mul
  | _, .isEq => fun v => elemKind x (v 0) == .eq
  | _, .isTop => fun v => elemKind x (v 0) == .top
  | _, .isBot => fun v => elemKind x (v 0) == .bot
  | _, .isAnd => fun v => elemKind x (v 0) == .and
  | _, .isOr => fun v => elemKind x (v 0) == .or
  | _, .left => fun v => childB x false (v 0) (v 1)
  | _, .right => fun v => childB x true (v 0) (v 1)
  | _, .rootF => fun v => rootB x false (v 0)
  | _, .rootG => fun v => rootB x true (v 0)
  | _, .bit1 => fun v => bitB x FilterAtom.m1 (v 0) (v 1)
  | _, .bit2 => fun v => bitB x FilterAtom.m2 (v 0) (v 1)
  | _, .bit3 => fun v => bitB x FilterAtom.m3 (v 0) (v 1)
  | _, .cBit => fun v => bitB x FilterAtom.cst (v 0) (v 1)

theorem card_nodeOf_le (x : Instance) : Fintype.card (NodeOf x) ≤ Problem.size x := by
  have hc : Fintype.card (NodeOf x) = (nodeList x).toFinset.card :=
    @Fintype.card_of_subtype _ (fun q => (subOf x q).isSome) (nodeList x).toFinset
      (fun q => by simp [mem_nodeList]) (inferInstanceAs (Fintype (NodeOf x)))
  rw [hc]
  refine (List.toFinset_card_le _).trans ?_
  have hF := length_paths_le x.F
  have hG := length_paths_le x.G
  simp only [nodeList, List.length_append, List.length_map, Problem.size]
  omega

/-- The encoding of instances: the nodes of `F` and `G` and `size x + 1` bit positions, with
the relations computed by `encRel`. -/
def encoding : Encoding L Instance where
  size := Problem.size
  Univ := U
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun x {_} R v => encRel x R v
  card_le := Encoding.linear_bound (c := 2) fun x => by
    have := card_nodeOf_le x
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    omega
  le_card := Encoding.linear_bound (c := 1) fun x => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    omega

theorem encoding_size : encoding.size = Problem.size := rfl

/-! ### The problem on structures -/

section Semantics

variable {A : Type} [L.Structure A]

/-- `x` is an element of kind `κ`. -/
def IsKind (κ : Kind) (x : A) : Prop := RelMap (kindSym κ) ![x]

open Classical in
/-- The rank of an element in the order of the positions: the number of positions before
it. -/
noncomputable def rank (p : A) : ℕ := Nat.card {q : A // IsKind .pos q ∧ RelMap feLt ![q, p]}

open Classical in
/-- The number written in binary by a set `R` of positions: the sum of `2 ^ rank p` over
the positions `p` in `R`. -/
noncomputable def numOf (R : A → Prop) : ℕ :=
  ∑ᶠ p : A, if IsKind .pos p ∧ R p then 2 ^ rank p else 0

variable (A) in
/-- The arity `k`: the number written by the positions marked `feKBit`. -/
noncomputable def kVal : ℕ := numOf fun p : A => RelMap feKBit ![p]

/-- The number written at the node `x` by the binary relation `R` (`feBit1`, `feBit2`,
`feBit3` or `feCBit`). -/
noncomputable def bits (R : L.Relations 2) (x : A) : ℕ := numOf fun p => RelMap R ![x, p]

/-- `eval k c f x`: the tuple `c ∈ C^k` satisfies the formula rooted at the node `x`, the
tree being unfolded to depth at most `f` (deeper nodes count as `⊥`). An atom node is
evaluated with the filter atom of `Problem.lean` whose markers and constant are the numbers
written at the node. -/
noncomputable def eval (k : ℕ) (c : Fin k → Const) : ℕ → A → Prop
  | 0, _ => False
  | f + 1, x =>
    IsKind .top x ∨
    (IsKind .add x ∧ (FilterAtom.add (bits feBit1 x) (bits feBit2 x) (bits feBit3 x)).Holds c) ∨
    (IsKind .mul x ∧ (FilterAtom.mul (bits feBit1 x) (bits feBit2 x) (bits feBit3 x)).Holds c) ∨
    (IsKind .eq x ∧ (FilterAtom.eqNat (bits feCBit x) (bits feBit1 x)).Holds c) ∨
    (IsKind .and x ∧ ∃ y z, RelMap feLeft ![x, y] ∧ RelMap feRight ![x, z] ∧
      eval k c f y ∧ eval k c f z) ∨
    (IsKind .or x ∧ ∃ y z, RelMap feLeft ![x, y] ∧ RelMap feRight ![x, z] ∧
      (eval k c f y ∨ eval k c f z))

/-- `inRange k f x`: every marker of an atom node in the tree rooted at `x`, unfolded to
depth at most `f`, lies in `N_k = {1, …, k}`. -/
noncomputable def inRange (k : ℕ) : ℕ → A → Prop
  | 0, _ => True
  | f + 1, x =>
    ((IsKind .add x ∨ IsKind .mul x) →
      MarkerOk k (bits feBit1 x) ∧ MarkerOk k (bits feBit2 x) ∧ MarkerOk k (bits feBit3 x)) ∧
    (IsKind .eq x → MarkerOk k (bits feBit1 x)) ∧
    ((IsKind .and x ∨ IsKind .or x) → ∀ y z, RelMap feLeft ![x, y] → RelMap feRight ![x, z] →
      inRange k f y ∧ inRange k f z)

/-- The condition of `Problem.IsYes` on the trees rooted at `rf` and `rg`, unfolded to depth
`N`, for the arity `k`: `k > 0`, all markers in `N_k`, and entailment over `C^k`. -/
def AcceptsWith (k N : ℕ) (rf rg : A) : Prop :=
  0 < k ∧ inRange k N rf ∧ inRange k N rg ∧ ∀ c : Fin k → Const, eval k c N rf → eval k c N rg

variable (A) in
/-- The yes-instances: for a root `rf` of `F` and a root `rg` of `G`, with the arity `k`
written by `feKBit` and the trees unfolded to depth the number of elements, `k > 0`, the
markers of `F` and `G` lie in `N_k`, and `F ⊨ G`. -/
def Accepts : Prop :=
  ∃ rf rg : A, RelMap feRootF ![rf] ∧ RelMap feRootG ![rg] ∧
    AcceptsWith (kVal A) (Nat.card A) rf rg

end Semantics

section Iso

variable {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B)
include e

theorem toEquiv_apply (x : A) : e.toEquiv x = e x := rfl

theorem rel1_map (R : L.Relations 1) (x : A) : RelMap R ![e x] ↔ RelMap R ![x] :=
  (relMap_equiv₁ e R x).symm

theorem rel2_map (R : L.Relations 2) (x y : A) : RelMap R ![e x, e y] ↔ RelMap R ![x, y] :=
  (relMap_equiv₂ e R x y).symm

theorem isKind_map (κ : Kind) (x : A) : IsKind κ (e x) ↔ IsKind κ x := rel1_map e _ x

theorem exists_map (P : B → Prop) : (∃ y, P y) ↔ ∃ x, P (e x) :=
  ⟨fun ⟨y, h⟩ => ⟨e.symm y, by simpa using h⟩, fun ⟨x, h⟩ => ⟨e x, h⟩⟩

theorem forall_map (P : B → Prop) : (∀ y, P y) ↔ ∀ x, P (e x) :=
  ⟨fun h x => h (e x), fun h y => by simpa using h (e.symm y)⟩

theorem rank_map (p : A) : rank (e p) = rank p := by
  unfold rank
  refine Nat.card_congr (e.toEquiv.subtypeEquiv fun q => ?_).symm
  simp only [toEquiv_apply e, isKind_map e, rel2_map e]

theorem numOf_map {RA : A → Prop} {RB : B → Prop} (h : ∀ p, RB (e p) ↔ RA p) :
    numOf RB = numOf RA := by
  unfold numOf
  rw [← finsum_comp_equiv e.toEquiv]
  congr 1
  funext p
  have hc : (IsKind .pos (e.toEquiv p) ∧ RB (e.toEquiv p)) ↔ (IsKind .pos p ∧ RA p) := by
    rw [toEquiv_apply e, isKind_map e, h]
  by_cases hp : IsKind .pos p ∧ RA p
  · rw [ite_eq_left (hc.mpr hp), ite_eq_left hp, toEquiv_apply e, rank_map e]
  · rw [ite_eq_right (fun h' => hp (hc.mp h')), ite_eq_right hp]

theorem kVal_map : kVal B = kVal A := numOf_map e fun p => rel1_map e _ p

theorem bits_map (R : L.Relations 2) (x : A) : bits R (e x) = bits R x :=
  numOf_map e fun p => rel2_map e R x p

theorem eval_map (k : ℕ) (c : Fin k → Const) :
    ∀ (f : ℕ) (x : A), eval k c f (e x) ↔ eval k c f x
  | 0, _ => Iff.rfl
  | f + 1, x => by
    have ih := eval_map k c f
    simp only [eval, isKind_map e, bits_map e, exists_map e, rel2_map e, ih]

theorem inRange_map (k : ℕ) : ∀ (f : ℕ) (x : A), inRange k f (e x) ↔ inRange k f x
  | 0, _ => Iff.rfl
  | f + 1, x => by
    have ih := inRange_map k f
    simp only [inRange, isKind_map e, bits_map e, forall_map e, rel2_map e, ih]

theorem accepts_map : Accepts A ↔ Accepts B := by
  unfold Accepts AcceptsWith
  rw [kVal_map e, Nat.card_congr e.toEquiv]
  simp only [exists_map e, rel1_map e, inRange_map e, eval_map e]

end Iso

/-- The problem on finite structures: `Accepts`, the entailment `F ⊨ G` read off the
structure. -/
def problem : DecisionProblem L where
  Holds := fun A _ => Accepts A
  iso_invariant := fun e => accepts_map e

/-! ### Well-formedness -/

/-- The order `feLt` is a strict linear order: irreflexive, … -/
noncomputable def wfIrrefl : L.Sentence := fo% ∀ x, ¬ feLt(x, x)

/-- … transitive, … -/
noncomputable def wfTrans : L.Sentence :=
  fo% ∀ x, ∀ y, ∀ z, feLt(x, y) ∧ feLt(y, z) → feLt(x, z)

/-- … and total. -/
noncomputable def wfTotal : L.Sentence := fo% ∀ x, ∀ y, feLt(x, y) ∨ x ≐ y ∨ feLt(y, x)

/-- Every element has exactly one kind. -/
noncomputable def wfKind : L.Sentence :=
  fo% ∀ x, (⋁ κ : Kind, (kindSym κ)(x)) ∧
    ⋀ p : {p : Kind × Kind // p.1 ≠ p.2}, ¬ ((kindSym p.1.1)(x) ∧ (kindSym p.1.2)(x))

/-- Operands are formula nodes, of connectives, and come after them in the order. -/
noncomputable def wfOperand : L.Sentence :=
  fo% ∀ x, ∀ y, feLeft(x, y) ∨ feRight(x, y) →
    (feIsAnd(x) ∨ feIsOr(x)) ∧ ¬ fePos(y) ∧ feLt(x, y)

/-- A connective has exactly one first and exactly one second operand. -/
noncomputable def wfArity : L.Sentence :=
  fo% ∀ x, feIsAnd(x) ∨ feIsOr(x) →
    (∃ y, feLeft(x, y) ∧ ∀ z, feLeft(x, z) → z ≐ y) ∧
    (∃ y, feRight(x, y) ∧ ∀ z, feRight(x, z) → z ≐ y)

/-- A node is an operand of at most one connective, and in one direction only. -/
noncomputable def wfParent : L.Sentence :=
  fo% ∀ x, ∀ x', ∀ y, (feLeft(x, y) ∨ feRight(x, y)) ∧ (feLeft(x', y) ∨ feRight(x', y)) →
    x ≐ x' ∧ ¬ (feLeft(x, y) ∧ feRight(x', y))

/-- The roots are exactly the formula nodes that are operands of no connective. -/
noncomputable def wfOrphan : L.Sentence :=
  fo% ∀ y, ¬ fePos(y) → ((feRootF(y) ∨ feRootG(y)) ↔ (∀ x, ¬ feLeft(x, y) ∧ ¬ feRight(x, y)))

/-- There is exactly one root of `F` and exactly one root of `G`, … -/
noncomputable def wfRoots : L.Sentence :=
  fo% (∃ y, feRootF(y) ∧ ∀ z, feRootF(z) → z ≐ y) ∧ (∃ y, feRootG(y) ∧ ∀ z, feRootG(z) → z ≐ y)

/-- … they are distinct formula nodes. -/
noncomputable def wfRootKind : L.Sentence :=
  fo% ∀ y, (feRootF(y) → ¬ fePos(y) ∧ ¬ feRootG(y)) ∧ (feRootG(y) → ¬ fePos(y))

/-- Binary digits sit on positions, and belong to atom nodes of the right kinds: the first
marker to every atom, the second and third markers to `i ≈ j + l` and `i ≈ j · l`, the
constant to `i ≈ n`. -/
noncomputable def wfBits : L.Sentence :=
  fo% (∀ p, feKBit(p) → fePos(p)) ∧
    ∀ x, ∀ p, (feBit1(x, p) → (feIsAdd(x) ∨ feIsMul(x) ∨ feIsEq(x)) ∧ fePos(p)) ∧
      (feBit2(x, p) ∨ feBit3(x, p) → (feIsAdd(x) ∨ feIsMul(x)) ∧ fePos(p)) ∧
      (feCBit(x, p) → feIsEq(x) ∧ fePos(p))

/-- The well-formedness sentence: the conjunction of the clauses above. -/
noncomputable def wfSentence : L.Sentence :=
  wfIrrefl ⊓ wfTrans ⊓ wfTotal ⊓ wfKind ⊓ wfOperand ⊓ wfArity ⊓ wfParent ⊓ wfOrphan ⊓
    wfRoots ⊓ wfRootKind ⊓ wfBits

/-- The well-formed structures. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

section WF

variable (A : Type) [L.Structure A]

/-- The clauses of `wfSentence`, read as propositions. -/
structure WF : Prop where
  irrefl : ∀ x : A, ¬ RelMap feLt ![x, x]
  trans : ∀ x y z : A, RelMap feLt ![x, y] ∧ RelMap feLt ![y, z] → RelMap feLt ![x, z]
  total : ∀ x y : A, RelMap feLt ![x, y] ∨ x = y ∨ RelMap feLt ![y, x]
  kind_ex : ∀ x : A, ∃ κ, IsKind κ x
  kind_uniq : ∀ (x : A) (p : {p : Kind × Kind // p.1 ≠ p.2}),
    ¬ (IsKind p.1.1 x ∧ IsKind p.1.2 x)
  operand : ∀ x y : A, RelMap feLeft ![x, y] ∨ RelMap feRight ![x, y] →
    (IsKind .and x ∨ IsKind .or x) ∧ ¬ IsKind .pos y ∧ RelMap feLt ![x, y]
  arity : ∀ x : A, IsKind .and x ∨ IsKind .or x →
    (∃ y, RelMap feLeft ![x, y] ∧ ∀ z, RelMap feLeft ![x, z] → z = y) ∧
    (∃ y, RelMap feRight ![x, y] ∧ ∀ z, RelMap feRight ![x, z] → z = y)
  parent : ∀ x x' y : A, (RelMap feLeft ![x, y] ∨ RelMap feRight ![x, y]) ∧
    (RelMap feLeft ![x', y] ∨ RelMap feRight ![x', y]) →
    x = x' ∧ ¬ (RelMap feLeft ![x, y] ∧ RelMap feRight ![x', y])
  orphan : ∀ y : A, ¬ IsKind .pos y → ((RelMap feRootF ![y] ∨ RelMap feRootG ![y]) ↔
    ∀ x, ¬ RelMap feLeft ![x, y] ∧ ¬ RelMap feRight ![x, y])
  rootF : ∃ y : A, RelMap feRootF ![y] ∧ ∀ z, RelMap feRootF ![z] → z = y
  rootG : ∃ y : A, RelMap feRootG ![y] ∧ ∀ z, RelMap feRootG ![z] → z = y
  rootKind : ∀ y : A, (RelMap feRootF ![y] → ¬ IsKind .pos y ∧ ¬ RelMap feRootG ![y]) ∧
    (RelMap feRootG ![y] → ¬ IsKind .pos y)
  kBit : ∀ p : A, RelMap feKBit ![p] → IsKind .pos p
  bits : ∀ x p : A,
    (RelMap feBit1 ![x, p] → (IsKind .add x ∨ IsKind .mul x ∨ IsKind .eq x) ∧ IsKind .pos p) ∧
    (RelMap feBit2 ![x, p] ∨ RelMap feBit3 ![x, p] → (IsKind .add x ∨ IsKind .mul x) ∧
      IsKind .pos p) ∧
    (RelMap feCBit ![x, p] → IsKind .eq x ∧ IsKind .pos p)

set_option linter.unusedSimpArgs false in
theorem realize_wfSentence : A ⊨ wfSentence ↔ WF A := by
  simp only [wfSentence, wfIrrefl, wfTrans, wfTotal, wfKind, wfOperand, wfArity, wfParent,
    wfOrphan, wfRoots, wfRootKind, wfBits, Sentence.Realize, Formula.realize_inf,
    Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp, Formula.realize_iff,
    Formula.realize_rel₂, Formula.realize_rel₁, Formula.realize_equal, Formula.realize_not,
    Formula.realize_sup, Formula.realize_iInf, Formula.realize_iSup, Formula.realize_top,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
    exact ⟨h1, h2, h3, fun x => (h4 x).1, fun x => (h4 x).2, h5, h6, h7, h8, h9.1, h9.2,
      h10, h11.1, h11.2⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.irrefl, h.trans⟩, h.total⟩, fun x => ⟨h.kind_ex x, h.kind_uniq x⟩⟩,
      h.operand⟩, h.arity⟩, h.parent⟩, h.orphan⟩, ⟨h.rootF, h.rootG⟩⟩, h.rootKind⟩,
      ⟨h.kBit, h.bits⟩⟩

end WF

/-! ### Faithfulness -/

section Binary

/-- A number is the sum of its binary digits below a width that bounds it. -/
theorem sum_testBit {m w : ℕ} (hm : m < 2 ^ w) :
    ∑ i ∈ Finset.range w, (if m.testBit i then 2 ^ i else 0) = m := by
  have key : ∀ w, m % 2 ^ w = ∑ i ∈ Finset.range w, (if m.testBit i then 2 ^ i else 0) := by
    intro w
    induction w with
    | zero => simp [Nat.mod_one]
    | succ w ih =>
      rw [Finset.sum_range_succ, ← ih]
      have h := Nat.mod_pow_succ (x := m) (b := 2) (k := w)
      have hb : m.testBit w = decide (m / 2 ^ w % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
      have h2 : m / 2 ^ w % 2 < 2 := Nat.mod_lt _ (by norm_num)
      by_cases h1 : m / 2 ^ w % 2 = 1
      · simp only [hb, h1, decide_true, ite_true]
        rw [h, h1]
        ring
      · have h0 : m / 2 ^ w % 2 = 0 := by omega
        simp only [hb, h1, decide_false, Bool.false_eq_true, ite_false]
        rw [h, h0]
        ring
  rw [← key, Nat.mod_eq_of_lt hm]

end Binary

section Encoded

variable {x : Instance}

/-- The structure on the universe of an encoded instance. -/
instance encStr (x : Instance) : L.Structure (U x) := encoding.str x

theorem relMap_enc {n : ℕ} (R : L.Relations n) (v : Fin n → U x) :
    RelMap R v ↔ encRel x R v = true := Iff.rfl

theorem isKind_enc (κ : Kind) (u : U x) : IsKind κ u ↔ elemKind x u = κ := by
  cases κ <;> simp [IsKind, kindSym, relMap_enc, encRel]

theorem subOf_cons (b c : Bool) (r : List Bool) :
    subOf x (b, c :: r) = (subOf x (b, r)).bind (child c) := rfl

theorem elemKind_inl {n : NodeOf x} {ψ : Formula} (hn : subOf x n.1 = some ψ) :
    elemKind x (.inl n) = formulaKind ψ := by
  simp [elemKind, hn]

theorem formulaKind_ne_pos (ψ : Formula) : formulaKind ψ ≠ .pos := by
  rcases ψ with (a | _ | _ | _ | _) <;> try (cases a)
  all_goals simp [formulaKind]

theorem elemKind_inl_ne_pos (n : NodeOf x) : elemKind x (.inl n) ≠ .pos := by
  obtain ⟨q, hq⟩ := n
  obtain ⟨ψ, hψ⟩ := Option.isSome_iff_exists.mp hq
  rw [elemKind_inl (n := ⟨q, hq⟩) hψ]
  exact formulaKind_ne_pos ψ

theorem isPos_enc (u : U x) : IsKind .pos u ↔ u.isRight := by
  rw [isKind_enc]
  cases u with
  | inl n => simpa using elemKind_inl_ne_pos n
  | inr p => simp [elemKind]

theorem rank_enc (p : Fin (Problem.size x + 1)) : rank (Sum.inr p : U x) = p.val := by
  classical
  unfold rank
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : (Finset.univ.filter fun q : U x => IsKind .pos q ∧ RelMap feLt ![q, Sum.inr p]) =
      (Finset.univ.filter fun q : Fin (Problem.size x + 1) => q.val < p.val).map
        Function.Embedding.inr := by
    ext q
    cases q with
    | inl n => simp [isPos_enc]
    | inr q =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.inr_apply, Sum.inr.injEq, exists_eq_right, isPos_enc,
        Sum.isRight_inr]
      show decide (q < p) = true ↔ _
      rw [decide_eq_true_eq]
      exact Fin.lt_def
  rw [this, Finset.card_map, Fin.card_filter_val_lt]
  omega

theorem numOf_enc {R : U x → Prop} {m : ℕ} (hm : m < 2 ^ (Problem.size x + 1))
    (hR : ∀ p, R (.inr p) ↔ m.testBit p.val = true) : numOf R = m := by
  classical
  unfold numOf
  rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
  have h1 : ∀ n : NodeOf x, (if IsKind .pos (Sum.inl n : U x) ∧ R (.inl n) then
      2 ^ rank (Sum.inl n : U x) else 0) = 0 := fun n => by
    rw [ite_eq_right]
    simp [isPos_enc]
  have h2 : ∀ p : Fin (Problem.size x + 1), (if IsKind .pos (Sum.inr p : U x) ∧ R (.inr p) then
      2 ^ rank (Sum.inr p : U x) else 0) = if m.testBit p.val then 2 ^ p.val else 0 := fun p => by
    by_cases hp : m.testBit p.val = true
    · rw [ite_eq_left ⟨(isPos_enc _).mpr rfl, (hR p).mpr hp⟩, rank_enc, ite_eq_left hp]
    · rw [ite_eq_right (fun h => hp ((hR p).mp h.2)), ite_eq_right hp]
  simp only [h1, h2, Finset.sum_const_zero, zero_add]
  rw [Fin.sum_univ_eq_sum_range (fun i => if m.testBit i then 2 ^ i else 0), sum_testBit hm]

theorem kVal_enc : kVal (U x) = x.k := by
  refine numOf_enc ?_ fun p => by simp [relMap_enc, encRel, kBitB]
  have h1 : x.k.size ≤ bitLength x.k := le_max_right _ _
  have h2 : bitLength x.k ≤ Problem.size x := by simp only [Problem.size]; omega
  exact Nat.size_le.mp (by omega)

/-- The bit-length of the numbers of an atom is at most its size. -/
theorem size_sel_le (a : FilterAtom) :
    (FilterAtom.m1 a).size ≤ a.size ∧ (FilterAtom.m2 a).size ≤ a.size ∧
      (FilterAtom.m3 a).size ≤ a.size ∧ (FilterAtom.cst a).size ≤ a.size := by
  have hb : ∀ n, n.size ≤ bitLength n := fun n => le_max_right _ _
  cases a with
  | add i j l =>
    have := hb i; have := hb j; have := hb l
    simp only [FilterAtom.m1, FilterAtom.m2, FilterAtom.m3, FilterAtom.cst, FilterAtom.size,
      Nat.size_zero]
    omega
  | mul i j l =>
    have := hb i; have := hb j; have := hb l
    simp only [FilterAtom.m1, FilterAtom.m2, FilterAtom.m3, FilterAtom.cst, FilterAtom.size,
      Nat.size_zero]
    omega
  | eqNat n i =>
    have := hb n; have := hb i
    simp only [FilterAtom.m1, FilterAtom.m2, FilterAtom.m3, FilterAtom.cst, FilterAtom.size,
      Nat.size_zero]
    omega

theorem size_subOf_le {q : Bool × List Bool} {ψ : Formula} (h : subOf x q = some ψ) :
    ψ.size ≤ Problem.size x := by
  have := size_subAt _ h
  obtain ⟨b, r⟩ := q
  cases b <;> simp only [Bool.cond_false, Bool.cond_true] at this <;> simp only [Problem.size] <;> omega

theorem bits_enc {n : NodeOf x} {a : FilterAtom} (hn : subOf x n.1 = some (.atom a))
    (R : L.Relations 2) (sel : FilterAtom → ℕ) (hsel : sel a < 2 ^ (Problem.size x + 1))
    (hR : ∀ p, RelMap R ![(Sum.inl n : U x), Sum.inr p] ↔ bitB x sel (.inl n) (.inr p) = true) :
    bits R (Sum.inl n : U x) = sel a := by
  refine numOf_enc hsel fun p => ?_
  rw [hR p]
  simp [bitB, nodeNum, hn]

theorem sel_lt {n : NodeOf x} {a : FilterAtom} (hn : subOf x n.1 = some (.atom a))
    (sel : FilterAtom → ℕ) (hsel : (sel a).size ≤ a.size) :
    sel a < 2 ^ (Problem.size x + 1) := by
  have h1 := size_subOf_le hn
  have h2 : a.size = Formula.size (.atom a) := rfl
  exact Nat.size_le.mp (by omega)

theorem bits1_enc {n : NodeOf x} {a : FilterAtom} (hn : subOf x n.1 = some (.atom a)) :
    bits feBit1 (Sum.inl n : U x) = FilterAtom.m1 a :=
  bits_enc hn _ _ (sel_lt hn _ (size_sel_le a).1) fun _ => Iff.rfl

theorem bits2_enc {n : NodeOf x} {a : FilterAtom} (hn : subOf x n.1 = some (.atom a)) :
    bits feBit2 (Sum.inl n : U x) = FilterAtom.m2 a :=
  bits_enc hn _ _ (sel_lt hn _ (size_sel_le a).2.1) fun _ => Iff.rfl

theorem bits3_enc {n : NodeOf x} {a : FilterAtom} (hn : subOf x n.1 = some (.atom a)) :
    bits feBit3 (Sum.inl n : U x) = FilterAtom.m3 a :=
  bits_enc hn _ _ (sel_lt hn _ (size_sel_le a).2.2.1) fun _ => Iff.rfl

theorem bitsC_enc {n : NodeOf x} {a : FilterAtom} (hn : subOf x n.1 = some (.atom a)) :
    bits feCBit (Sum.inl n : U x) = FilterAtom.cst a :=
  bits_enc hn _ _ (sel_lt hn _ (size_sel_le a).2.2.2) fun _ => Iff.rfl

/-- The operand of the node `n` in direction `c`, when it exists. -/
def operand (n : NodeOf x) (c : Bool) (h : (subOf x (n.1.1, c :: n.1.2)).isSome) : NodeOf x :=
  ⟨(n.1.1, c :: n.1.2), h⟩

theorem childB_inl_iff (n : NodeOf x) (c : Bool) (y : U x) :
    childB x c (.inl n) y = true ↔ ∃ h, y = .inl (operand n c h) := by
  cases y with
  | inr p => simp [childB]
  | inl m =>
    simp only [childB, decide_eq_true_eq, operand]
    constructor
    · intro h
      exact ⟨h ▸ m.2, congrArg Sum.inl (Subtype.ext h)⟩
    · rintro ⟨_, h⟩
      rw [Sum.inl_injective h]

theorem operand_sub {n : NodeOf x} {ψ φ : Formula} {c : Bool} (hn : subOf x n.1 = some ψ)
    (hc : child c ψ = some φ) : subOf x (n.1.1, c :: n.1.2) = some φ := by
  rw [subOf_cons, hn]
  exact hc

theorem exists_operands {n : NodeOf x} {ψ F G : Formula} (hn : subOf x n.1 = some ψ)
    (hF : child false ψ = some F) (hG : child true ψ = some G) (P : U x → U x → Prop) :
    (∃ y z, RelMap feLeft ![(Sum.inl n : U x), y] ∧ RelMap feRight ![(Sum.inl n : U x), z] ∧
      P y z) ↔
    P (.inl (operand n false (by rw [operand_sub hn hF]; rfl)))
      (.inl (operand n true (by rw [operand_sub hn hG]; rfl))) := by
  simp only [relMap_enc, encRel, Matrix.cons_val_zero, Matrix.cons_val_one, childB_inl_iff]
  constructor
  · rintro ⟨y, z, ⟨_, rfl⟩, ⟨_, rfl⟩, h⟩
    exact h
  · intro h
    exact ⟨_, _, ⟨_, rfl⟩, ⟨_, rfl⟩, h⟩

theorem forall_operands {n : NodeOf x} {ψ F G : Formula} (hn : subOf x n.1 = some ψ)
    (hF : child false ψ = some F) (hG : child true ψ = some G) (P : U x → U x → Prop) :
    (∀ y z, RelMap feLeft ![(Sum.inl n : U x), y] → RelMap feRight ![(Sum.inl n : U x), z] →
      P y z) ↔
    P (.inl (operand n false (by rw [operand_sub hn hF]; rfl)))
      (.inl (operand n true (by rw [operand_sub hn hG]; rfl))) := by
  simp only [relMap_enc, encRel, Matrix.cons_val_zero, Matrix.cons_val_one, childB_inl_iff]
  constructor
  · intro h
    exact h _ _ ⟨_, rfl⟩ ⟨_, rfl⟩
  · rintro h y z ⟨_, rfl⟩ ⟨_, rfl⟩
    exact h

theorem eval_enc (k : ℕ) (c : Fin k → Const) :
    ∀ (f : ℕ) (n : NodeOf x) (ψ : Formula), subOf x n.1 = some ψ → ψ.size ≤ f →
      (eval k c f (Sum.inl n : U x) ↔ ψ.Holds c)
  | 0, n, ψ, _, hf => absurd hf (by have := one_le_size ψ; omega)
  | f + 1, n, ψ, hn, hf => by
    have hk := elemKind_inl hn
    rcases ψ with (a | _ | _ | ⟨F, G⟩ | ⟨F, G⟩)
    · cases a <;>
        simp [eval, isKind_enc, hk, formulaKind, bits1_enc hn, bits2_enc hn, bits3_enc hn,
          bitsC_enc hn, FilterAtom.m1, FilterAtom.m2, FilterAtom.m3, FilterAtom.cst,
          Formula.Holds]
    · simp [eval, isKind_enc, hk, formulaKind, Formula.Holds]
    · simp [eval, isKind_enc, hk, formulaKind, Formula.Holds]
    · have hF : child false (.and F G) = some F := rfl
      have hG : child true (.and F G) = some G := rfl
      have hsF : F.size ≤ f := by simp only [Formula.size] at hf; omega
      have hsG : G.size ≤ f := by simp only [Formula.size] at hf; omega
      simp only [eval, isKind_enc, hk, formulaKind, reduceCtorEq, false_and, false_or, true_and,
        or_false, Formula.Holds]
      rw [exists_operands hn hF hG (fun y z => eval k c f y ∧ eval k c f z),
        eval_enc k c f _ F (operand_sub hn hF) hsF, eval_enc k c f _ G (operand_sub hn hG) hsG]
    · have hF : child false (.or F G) = some F := rfl
      have hG : child true (.or F G) = some G := rfl
      have hsF : F.size ≤ f := by simp only [Formula.size] at hf; omega
      have hsG : G.size ≤ f := by simp only [Formula.size] at hf; omega
      simp only [eval, isKind_enc, hk, formulaKind, reduceCtorEq, false_and, false_or, true_and,
        Formula.Holds]
      rw [exists_operands hn hF hG (fun y z => eval k c f y ∨ eval k c f z),
        eval_enc k c f _ F (operand_sub hn hF) hsF, eval_enc k c f _ G (operand_sub hn hG) hsG]

theorem inRange_enc (k : ℕ) :
    ∀ (f : ℕ) (n : NodeOf x) (ψ : Formula), subOf x n.1 = some ψ → ψ.size ≤ f →
      (inRange k f (Sum.inl n : U x) ↔ ψ.WellFormed k)
  | 0, n, ψ, _, hf => absurd hf (by have := one_le_size ψ; omega)
  | f + 1, n, ψ, hn, hf => by
    have hk := elemKind_inl hn
    rcases ψ with (a | _ | _ | ⟨F, G⟩ | ⟨F, G⟩)
    · cases a <;>
        simp [inRange, isKind_enc, hk, formulaKind, bits1_enc hn, bits2_enc hn, bits3_enc hn,
          FilterAtom.m1, FilterAtom.m2, FilterAtom.m3, Formula.WellFormed,
          FilterAtom.WellFormed]
    · simp [inRange, isKind_enc, hk, formulaKind, Formula.WellFormed]
    · simp [inRange, isKind_enc, hk, formulaKind, Formula.WellFormed]
    · have hF : child false (.and F G) = some F := rfl
      have hG : child true (.and F G) = some G := rfl
      have hsF : F.size ≤ f := by simp only [Formula.size] at hf; omega
      have hsG : G.size ≤ f := by simp only [Formula.size] at hf; omega
      simp only [inRange, isKind_enc, hk, formulaKind, reduceCtorEq, or_false,
        forall_const, Formula.WellFormed, IsEmpty.forall_iff, true_and]
      rw [forall_operands hn hF hG (fun y z => inRange k f y ∧ inRange k f z),
        inRange_enc k f _ F (operand_sub hn hF) hsF, inRange_enc k f _ G (operand_sub hn hG) hsG]
    · have hF : child false (.or F G) = some F := rfl
      have hG : child true (.or F G) = some G := rfl
      have hsF : F.size ≤ f := by simp only [Formula.size] at hf; omega
      have hsG : G.size ≤ f := by simp only [Formula.size] at hf; omega
      simp only [inRange, isKind_enc, hk, formulaKind, reduceCtorEq, or_false,
        or_true, forall_const, Formula.WellFormed, IsEmpty.forall_iff, true_and]
      rw [forall_operands hn hF hG (fun y z => inRange k f y ∧ inRange k f z),
        inRange_enc k f _ F (operand_sub hn hF) hsF, inRange_enc k f _ G (operand_sub hn hG) hsG]

/-- The root node of `F` (`b = false`) or of `G` (`b = true`). -/
def rootNode (x : Instance) (b : Bool) : NodeOf x := ⟨(b, []), by cases b <;> rfl⟩

theorem rootNode_sub (x : Instance) (b : Bool) :
    subOf x (rootNode x b).1 = some (bif b then x.G else x.F) := rfl

theorem root_enc (b : Bool) (R : L.Relations 1)
    (hR : ∀ u : U x, RelMap R ![u] ↔ rootB x b u = true) (u : U x) :
    RelMap R ![u] ↔ u = .inl (rootNode x b) := by
  rw [hR]
  cases u with
  | inr p => simp [rootB]
  | inl n =>
    simp only [rootB, decide_eq_true_eq, rootNode]
    constructor
    · intro h
      exact congrArg Sum.inl (Subtype.ext h)
    · intro h
      obtain rfl := Sum.inl_injective h
      rfl

theorem size_lt_card (x : Instance) :
    x.F.size ≤ Nat.card (U x) ∧ x.G.size ≤ Nat.card (U x) := by
  have h1 : Nat.card (U x) = Fintype.card (NodeOf x) + (Problem.size x + 1) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
  have h2 : x.F.size ≤ Problem.size x ∧ x.G.size ≤ Problem.size x := by
    simp only [Problem.size]; omega
  omega

theorem accepts_enc (x : Instance) : Accepts (U x) ↔ IsYes x := by
  have hF := root_enc (x := x) false feRootF (fun _ => Iff.rfl)
  have hG := root_enc (x := x) true feRootG (fun _ => Iff.rfl)
  have key : AcceptsWith (kVal (U x)) (Nat.card (U x)) (Sum.inl (rootNode x false) : U x)
      (Sum.inl (rootNode x true)) ↔ IsYes x := by
    unfold AcceptsWith IsYes Entails
    rw [kVal_enc, inRange_enc _ _ _ x.F (rootNode_sub x false) (size_lt_card x).1,
      inRange_enc _ _ _ x.G (rootNode_sub x true) (size_lt_card x).2]
    simp only [eval_enc _ _ _ _ x.F (rootNode_sub x false) (size_lt_card x).1,
      eval_enc _ _ _ _ x.G (rootNode_sub x true) (size_lt_card x).2]
  constructor
  · rintro ⟨rf, rg, hrf, hrg, h⟩
    rw [hF] at hrf
    rw [hG] at hrg
    subst hrf hrg
    exact key.mp h
  · intro h
    exact ⟨_, _, (hF _).mpr rfl, (hG _).mpr rfl, key.mpr h⟩

end Encoded

section EncodedWF

variable {x : Instance}

theorem one_le_code : ∀ r : List Bool, 1 ≤ code r
  | [] => le_rfl
  | c :: r => by have := one_le_code r; simp only [code]; omega

theorem code_inj : ∀ {r r' : List Bool}, code r = code r' → r = r'
  | [], [], _ => rfl
  | [], c :: r, h => by
    have := one_le_code r; simp only [code] at h; omega
  | c :: r, [], h => by
    have := one_le_code r; simp only [code] at h; omega
  | c :: r, c' :: r', h => by
    simp only [code] at h
    have hc : c = c' := by cases c <;> cases c' <;> simp at h ⊢ <;> omega
    subst hc
    have : code r = code r' := by cases c <;> simp at h <;> omega
    rw [code_inj this]

theorem key_inj {q q' : Bool × List Bool} (h : key q = key q') : q = q' := by
  obtain ⟨b, r⟩ := q
  obtain ⟨b', r'⟩ := q'
  simp only [key] at h
  have hb : b = b' := by cases b <;> cases b' <;> simp at h ⊢ <;> omega
  subst hb
  have : code r = code r' := by cases b <;> simp at h <;> omega
  rw [code_inj this]

theorem key_lt (q : Bool × List Bool) (c : Bool) : key q < key (q.1, c :: q.2) := by
  have := one_le_code q.2
  have h1 : c.toNat ≤ 1 := Bool.toNat_le c
  have h2 : q.1.toNat ≤ 1 := Bool.toNat_le q.1
  simp only [key, code]
  omega

theorem lt_enc (u v : U x) : RelMap feLt ![u, v] ↔ ltB x u v = true := Iff.rfl

theorem child_kind {c : Bool} {ψ φ : Formula} (h : child c ψ = some φ) :
    formulaKind ψ = .and ∨ formulaKind ψ = .or := by
  cases c <;> cases ψ <;> simp_all [child, formulaKind]

theorem isSome_cons {b c : Bool} {r : List Bool} (h : (subOf x (b, c :: r)).isSome) :
    ∃ ψ φ, subOf x (b, r) = some ψ ∧ child c ψ = some φ := by
  rw [subOf_cons] at h
  obtain ⟨φ, hφ⟩ := Option.isSome_iff_exists.mp h
  rw [Option.bind_eq_some_iff] at hφ
  obtain ⟨ψ, h1, h2⟩ := hφ
  exact ⟨ψ, φ, h1, h2⟩

theorem childB_iff (c : Bool) (u v : U x) :
    childB x c u v = true ↔ ∃ n h, u = .inl n ∧ v = .inl (operand n c h) := by
  cases u with
  | inr p => simp [childB]
  | inl n =>
    rw [childB_inl_iff]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨n, h, rfl, rfl⟩
    · rintro ⟨n', h, hn, rfl⟩
      obtain rfl := Sum.inl_injective hn
      exact ⟨h, rfl⟩

theorem left_enc (u v : U x) : RelMap feLeft ![u, v] ↔ childB x false u v = true := Iff.rfl

theorem right_enc (u v : U x) : RelMap feRight ![u, v] ↔ childB x true u v = true := Iff.rfl

theorem operand_facts (n : NodeOf x) (c : Bool) (h : (subOf x (n.1.1, c :: n.1.2)).isSome) :
    (elemKind x (.inl n) = .and ∨ elemKind x (.inl n) = .or) ∧
      elemKind x (.inl (operand n c h)) ≠ .pos ∧ ltB x (.inl n) (.inl (operand n c h)) = true := by
  obtain ⟨ψ, φ, h1, h2⟩ := isSome_cons h
  refine ⟨?_, elemKind_inl_ne_pos _, ?_⟩
  · rw [elemKind_inl (n := n) h1]
    exact child_kind h2
  · simp only [ltB, operand]
    exact decide_eq_true (key_lt n.1 c)

theorem bitB_iff (sel : FilterAtom → ℕ) (u p : U x) (h : bitB x sel u p = true) :
    ∃ n q a, u = .inl n ∧ p = .inr q ∧ subOf x n.1 = some (.atom a) ∧
      (sel a).testBit q.val = true := by
  cases u with
  | inr _ => simp [bitB] at h
  | inl n =>
    cases p with
    | inl _ => simp [bitB] at h
    | inr q =>
      simp only [bitB, nodeNum] at h
      split at h
      · next a ha => exact ⟨n, q, a, rfl, rfl, ha, h⟩
      · simp at h

theorem wf_enc (x : Instance) : WF (U x) where
  irrefl u := by
    rw [lt_enc]
    cases u <;> simp [ltB]
  trans u v w := by
    simp only [lt_enc]
    cases u <;> cases v <;> cases w <;> simp [ltB] <;> omega
  total u v := by
    simp only [lt_enc]
    cases u with
    | inl a =>
      cases v with
      | inl b =>
        simp only [ltB, decide_eq_true_eq, Sum.inl.injEq]
        rcases lt_trichotomy (key a.1) (key b.1) with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Subtype.ext (key_inj h)))
        · exact Or.inr (Or.inr h)
      | inr q => simp [ltB]
    | inr p =>
      cases v with
      | inl b => simp [ltB]
      | inr q =>
        simp only [ltB, decide_eq_true_eq, Sum.inr.injEq]
        exact lt_trichotomy p q
  kind_ex u := ⟨elemKind x u, (isKind_enc _ _).mpr rfl⟩
  kind_uniq u p := by
    rintro ⟨h1, h2⟩
    rw [isKind_enc] at h1 h2
    exact p.2 (h1.symm.trans h2)
  operand u v := by
    intro h
    obtain ⟨c, hc⟩ : ∃ c, childB x c u v = true := by
      rcases h with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨n, hs, rfl, rfl⟩ := (childB_iff c u v).mp hc
    obtain ⟨hk, hp, hl⟩ := operand_facts n c hs
    simp only [isKind_enc, lt_enc]
    exact ⟨hk, hp, hl⟩
  arity u := by
    intro hu
    simp only [isKind_enc] at hu
    cases u with
    | inr p => simp [elemKind] at hu
    | inl n =>
      obtain ⟨ψ, hψ⟩ := Option.isSome_iff_exists.mp n.2
      rw [elemKind_inl (n := n) hψ] at hu
      have hex : ∀ c, ∃ φ, child c ψ = some φ := by
        intro c
        rcases ψ with (a | _ | _ | ⟨F, G⟩ | ⟨F, G⟩) <;> try (cases a)
        all_goals simp [formulaKind] at hu
        all_goals cases c <;> simp [child]
      have hop : ∀ c, (subOf x (n.1.1, c :: n.1.2)).isSome := by
        intro c
        obtain ⟨φ, hφ⟩ := hex c
        rw [operand_sub hψ hφ]
        rfl
      refine ⟨⟨.inl (operand n false (hop false)), ?_, ?_⟩, ⟨.inl (operand n true (hop true)), ?_, ?_⟩⟩
      · rw [left_enc, childB_iff]
        exact ⟨n, hop false, rfl, rfl⟩
      · intro z hz
        rw [left_enc, childB_iff] at hz
        obtain ⟨n', h', hn', rfl⟩ := hz
        obtain rfl := Sum.inl_injective hn'
        rfl
      · rw [right_enc, childB_iff]
        exact ⟨n, hop true, rfl, rfl⟩
      · intro z hz
        rw [right_enc, childB_iff] at hz
        obtain ⟨n', h', hn', rfl⟩ := hz
        obtain rfl := Sum.inl_injective hn'
        rfl
  parent u u' v := by
    rintro ⟨h1, h2⟩
    have hc : ∀ u : U x, (RelMap feLeft ![u, v] ∨ RelMap feRight ![u, v]) →
        ∃ c n h, u = .inl n ∧ v = .inl (operand n c h) ∧
          (RelMap feLeft ![u, v] → c = false) ∧ (RelMap feRight ![u, v] → c = true) := by
      intro u hu
      rcases hu with hu | hu
      · obtain ⟨n, h, rfl, rfl⟩ := (childB_iff false u v).mp hu
        refine ⟨false, n, h, rfl, rfl, fun _ => rfl, fun hr => ?_⟩
        obtain ⟨n', h', hn', he⟩ := (childB_iff true _ _).mp ((right_enc _ _).mp hr)
        obtain rfl := Sum.inl_injective hn'
        have := congrArg (fun q => q.2.head?) (congrArg Subtype.val (Sum.inl_injective he))
        simp [operand] at this
      · obtain ⟨n, h, rfl, rfl⟩ := (childB_iff true u v).mp hu
        refine ⟨true, n, h, rfl, rfl, fun hl => ?_, fun _ => rfl⟩
        obtain ⟨n', h', hn', he⟩ := (childB_iff false _ _).mp ((left_enc _ _).mp hl)
        obtain rfl := Sum.inl_injective hn'
        have := congrArg (fun q => q.2.head?) (congrArg Subtype.val (Sum.inl_injective he))
        simp [operand] at this
    obtain ⟨c, n, h, rfl, rfl, hl, hr⟩ := hc u h1
    obtain ⟨c', n', h', rfl, he, hl', hr'⟩ := hc u' h2
    have he' := congrArg Subtype.val (Sum.inl_injective he)
    simp only [operand, Prod.mk.injEq, List.cons.injEq] at he'
    obtain ⟨hb, rfl, hr0⟩ := he'
    have hnn : n = n' := Subtype.ext (Prod.ext hb hr0)
    subst hnn
    refine ⟨rfl, fun ⟨hL, hR⟩ => ?_⟩
    have := (hl hL).symm.trans (hr' hR)
    simp at this
  orphan v := by
    intro hv
    rw [isPos_enc] at hv
    cases v with
    | inr p => simp at hv
    | inl m =>
      have hF := root_enc (x := x) false feRootF (fun _ => Iff.rfl) (.inl m)
      have hG := root_enc (x := x) true feRootG (fun _ => Iff.rfl) (.inl m)
      rw [hF, hG]
      obtain ⟨⟨b, r⟩, hm⟩ := m
      constructor
      · intro hroot u
        have hr : r = [] := by
          rcases hroot with h | h <;>
            · have := congrArg Subtype.val (Sum.inl_injective h)
              simp only [rootNode, Prod.mk.injEq] at this
              exact this.2
        subst hr
        constructor
        · intro hl
          obtain ⟨n, h, _, he⟩ := (childB_iff false _ _).mp hl
          have := congrArg (fun q => q.2) (congrArg Subtype.val (Sum.inl_injective he))
          simp [operand] at this
        · intro hl
          obtain ⟨n, h, _, he⟩ := (childB_iff true _ _).mp hl
          have := congrArg (fun q => q.2) (congrArg Subtype.val (Sum.inl_injective he))
          simp [operand] at this
      · intro hno
        cases r with
        | nil =>
          cases b
          · exact Or.inl rfl
          · exact Or.inr rfl
        | cons c r =>
          exfalso
          obtain ⟨ψ, φ, h1, _⟩ := isSome_cons hm
          have hpar : (subOf x (b, r)).isSome := by rw [h1]; rfl
          have hchild : childB x c (.inl ⟨(b, r), hpar⟩) (.inl ⟨(b, c :: r), hm⟩) = true := by
            rw [childB_iff]
            exact ⟨⟨(b, r), hpar⟩, hm, rfl, rfl⟩
          cases c
          · exact (hno (.inl ⟨(b, r), hpar⟩)).1 hchild
          · exact (hno (.inl ⟨(b, r), hpar⟩)).2 hchild
  rootF := ⟨.inl (rootNode x false), (root_enc false feRootF (fun _ => Iff.rfl) _).mpr rfl,
    fun z hz => (root_enc false feRootF (fun _ => Iff.rfl) z).mp hz⟩
  rootG := ⟨.inl (rootNode x true), (root_enc true feRootG (fun _ => Iff.rfl) _).mpr rfl,
    fun z hz => (root_enc true feRootG (fun _ => Iff.rfl) z).mp hz⟩
  rootKind v := by
    have hF := root_enc (x := x) false feRootF (fun _ => Iff.rfl) v
    have hG := root_enc (x := x) true feRootG (fun _ => Iff.rfl) v
    rw [hF, hG, isPos_enc]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h
      refine ⟨by simp, fun h => ?_⟩
      have := congrArg Subtype.val (Sum.inl_injective h)
      simp [rootNode] at this
    · subst h
      simp
  kBit p := by
    intro h
    rw [isPos_enc]
    cases p with
    | inl _ => simp [relMap_enc, encRel, kBitB] at h
    | inr _ => rfl
  bits u p := by
    have hk : ∀ (sel : FilterAtom → ℕ) (P : FilterAtom → Prop),
        (∀ a q, (sel a).testBit q = true → P a) → bitB x sel u p = true →
        (∃ a, elemKind x u = formulaKind (.atom a) ∧ P a) ∧ IsKind .pos p := by
      intro sel P hP h
      obtain ⟨n, q, a, rfl, rfl, hn, hb⟩ := bitB_iff sel u p h
      exact ⟨⟨a, elemKind_inl hn, hP a _ hb⟩, (isPos_enc _).mpr rfl⟩
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · obtain ⟨⟨a, ha, -⟩, hp⟩ := hk FilterAtom.m1 (fun _ => True) (fun _ _ _ => trivial) h
      refine ⟨?_, hp⟩
      simp only [isKind_enc, ha]
      cases a <;> simp [formulaKind]
    · have h' : bitB x FilterAtom.m2 u p = true ∨ bitB x FilterAtom.m3 u p = true := h
      have hP : ∀ (sel : FilterAtom → ℕ), (∀ n i, sel (.eqNat n i) = 0) →
          ∀ a q, (sel a).testBit q = true → ∀ n i, a ≠ .eqNat n i := by
        intro sel hs a q hq n i ha
        subst ha
        simp [hs] at hq
      rcases h' with h' | h'
      · obtain ⟨⟨a, ha, hne⟩, hp⟩ := hk FilterAtom.m2 _ (hP _ fun _ _ => rfl) h'
        refine ⟨?_, hp⟩
        simp only [isKind_enc, ha]
        cases a <;> simp_all [formulaKind]
      · obtain ⟨⟨a, ha, hne⟩, hp⟩ := hk FilterAtom.m3 _ (hP _ fun _ _ => rfl) h'
        refine ⟨?_, hp⟩
        simp only [isKind_enc, ha]
        cases a <;> simp_all [formulaKind]
    · have hP : ∀ a q, (FilterAtom.cst a).testBit q = true → ∃ n i, a = .eqNat n i := by
        intro a q hq
        cases a <;> simp_all [FilterAtom.cst]
      obtain ⟨⟨a, ha, n, i, rfl⟩, hp⟩ := hk FilterAtom.cst _ hP h
      exact ⟨by simp [isKind_enc, ha, formulaKind], hp⟩

end EncodedWF

theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := fun x =>
  ⟨fun h => ⟨(realize_wfSentence (U x)).mpr (wf_enc x), (accepts_enc x).mpr h⟩,
    fun h => (accepts_enc x).mp h.2⟩

/-! ### The decoding -/

section Decoder

variable (S : FinPresentation L)

/-- A unary relation of a presentation, as a computation. -/
def r1 (R : L.Relations 1) (u : Fin S.card) : Bool := S.relBool R ![u]

/-- A binary relation of a presentation, as a computation. -/
def r2 (R : L.Relations 2) (u v : Fin S.card) : Bool := S.relBool R ![u, v]

/-- The rank of a position: the number of positions before it. -/
def rankS (p : Fin S.card) : ℕ :=
  (Finset.univ.filter fun q => r1 S fePos q && r2 S feLt q p).card

/-- The number written in binary by a set of positions. -/
def numS (R : Fin S.card → Bool) : ℕ :=
  ∑ p, if (r1 S fePos p && R p) = true then 2 ^ rankS S p else 0

/-- The arity written by `feKBit`. -/
def kS : ℕ := numS S (r1 S feKBit)

/-- The number written at a node by a binary relation. -/
def bitsS (R : L.Relations 2) (u : Fin S.card) : ℕ := numS S (r2 S R u)

/-- The first kind of an element, in the order of `Kind.all`. -/
def kindS (u : Fin S.card) : Option Kind := Kind.all.find? fun κ => r1 S (kindSym κ) u

/-- The first operand of `u` along `R` (`feLeft` or `feRight`); `u` itself if there is
none. -/
def operandS (R : L.Relations 2) (u : Fin S.card) : Fin S.card :=
  ((List.finRange S.card).find? (r2 S R u)).getD u

/-- The first element marked by `R` (`feRootF` or `feRootG`). -/
def rootS (R : L.Relations 1) : Option (Fin S.card) := (List.finRange S.card).find? (r1 S R)

/-- The formula read off the tree rooted at `u`, as a computation on a budget: every node
read spends one unit of the budget. Each node is read by its kind, a connective through its
two operands. -/
def readB : Fin S.card → Coding.Budget Formula :=
  Coding.Budget.fix fun rec u =>
    match kindS S u with
    | some .top => pure .top
    | some .add => pure (.atom (.add (bitsS S feBit1 u) (bitsS S feBit2 u) (bitsS S feBit3 u)))
    | some .mul => pure (.atom (.mul (bitsS S feBit1 u) (bitsS S feBit2 u) (bitsS S feBit3 u)))
    | some .eq => pure (.atom (.eqNat (bitsS S feCBit u) (bitsS S feBit1 u)))
    | some .and => do
      let a ← rec (operandS S feLeft u)
      let b ← rec (operandS S feRight u)
      pure (.and a b)
    | some .or => do
      let a ← rec (operandS S feLeft u)
      let b ← rec (operandS S feRight u)
      pure (.or a b)
    | _ => pure .bot

/-- The recursion step of `readB`, as a function of the recursive call. -/
def readF (rec : Fin S.card → Coding.Budget Formula) (u : Fin S.card) :
    Coding.Budget Formula :=
  match kindS S u with
  | some .top => pure .top
  | some .add => pure (.atom (.add (bitsS S feBit1 u) (bitsS S feBit2 u) (bitsS S feBit3 u)))
  | some .mul => pure (.atom (.mul (bitsS S feBit1 u) (bitsS S feBit2 u) (bitsS S feBit3 u)))
  | some .eq => pure (.atom (.eqNat (bitsS S feCBit u) (bitsS S feBit1 u)))
  | some .and => do
    let a ← rec (operandS S feLeft u)
    let b ← rec (operandS S feRight u)
    pure (.and a b)
  | some .or => do
    let a ← rec (operandS S feLeft u)
    let b ← rec (operandS S feRight u)
    pure (.or a b)
  | _ => pure .bot

theorem readB_eq : readB S = Coding.Budget.fix (readF S) := rfl

/-- The formula read off the tree rooted at `u`, unfolded to depth at most `f` (deeper
nodes are read as `⊥`). -/
def readS : ℕ → Fin S.card → Formula
  | 0, _ => .bot
  | f + 1, u =>
    match kindS S u with
    | some .top => .top
    | some .add => .atom (.add (bitsS S feBit1 u) (bitsS S feBit2 u) (bitsS S feBit3 u))
    | some .mul => .atom (.mul (bitsS S feBit1 u) (bitsS S feBit2 u) (bitsS S feBit3 u))
    | some .eq => .atom (.eqNat (bitsS S feCBit u) (bitsS S feBit1 u))
    | some .and => .and (readS f (operandS S feLeft u)) (readS f (operandS S feRight u))
    | some .or => .or (readS f (operandS S feLeft u)) (readS f (operandS S feRight u))
    | _ => .bot

/-- The conditions under which the decoder reads a presentation: each element has at most
one kind, each connective has exactly one first and one second operand, and each root is
unique. -/
def Good : Prop :=
  (∀ u, ∀ κ κ', r1 S (kindSym κ) u = true → r1 S (kindSym κ') u = true → κ = κ') ∧
  (∀ u, r1 S feIsAnd u = true ∨ r1 S feIsOr u = true →
    (∃ v, r2 S feLeft u v = true) ∧
    (∀ v w, r2 S feLeft u v = true → r2 S feLeft u w = true → v = w) ∧
    (∃ v, r2 S feRight u v = true) ∧
    (∀ v w, r2 S feRight u v = true → r2 S feRight u w = true → v = w)) ∧
  (∀ v w, r1 S feRootF v = true → r1 S feRootF w = true → v = w) ∧
  (∀ v w, r1 S feRootG v = true → r1 S feRootG w = true → v = w)

instance : Decidable (Good S) := by unfold Good; infer_instance

/-- The decoder: on a presentation satisfying `Good` with a root of `F` and a root of `G`,
the arity written by `feKBit` and the two formulas read off the trees below the roots, each
read with a budget of the number of elements; `none` otherwise, and `none` when a budget
does not suffice. -/
def dec : Option Instance :=
  if Good S then
    match rootS S feRootF, rootS S feRootG with
    | some rf, some rg =>
      match (readB S rf).run S.card, (readB S rg).run S.card with
      | some F, some G => some ⟨kS S, F, G⟩
      | _, _ => none
    | _, _ => none
  else none

variable {S}

theorem rank_pres (p : Fin S.card) : rank p = rankS S p := by
  classical
  unfold rank rankS
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext q
  simp [IsKind, kindSym, r1, r2, FinPresentation.relMap_iff]

theorem numOf_pres {R : Fin S.card → Prop} {R' : Fin S.card → Bool}
    (h : ∀ p, R p ↔ R' p = true) : numOf R = numS S R' := by
  classical
  unfold numOf numS
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hc : (IsKind .pos p ∧ R p) ↔ (r1 S fePos p && R' p) = true := by
    rw [Bool.and_eq_true, ← h]
    rfl
  by_cases hp : IsKind .pos p ∧ R p
  · rw [ite_eq_left hp, ite_eq_left (hc.mp hp), rank_pres]
  · rw [ite_eq_right hp, ite_eq_right (fun h' => hp (hc.mpr h'))]

theorem kVal_pres : kVal (Fin S.card) = kS S := numOf_pres fun _ => Iff.rfl

theorem bits_pres (R : L.Relations 2) (u : Fin S.card) : bits R u = bitsS S R u :=
  numOf_pres fun _ => Iff.rfl

theorem isKind_pres (hS : Good S) (κ : Kind) (u : Fin S.card) :
    IsKind κ u ↔ kindS S u = some κ := by
  constructor
  · intro h
    have hs : (Kind.all.find? fun κ => r1 S (kindSym κ) u).isSome :=
      List.find?_isSome.mpr ⟨κ, Kind.mem_all κ, h⟩
    obtain ⟨κ', hκ'⟩ := Option.isSome_iff_exists.mp hs
    have h' : r1 S (kindSym κ') u = true :=
      List.find?_some (p := fun κ => r1 S (kindSym κ) u) hκ'
    unfold kindS
    rw [hκ', hS.1 u κ' κ h' h]
  · intro h
    exact List.find?_some (p := fun κ => r1 S (kindSym κ) u) h

theorem operand_pres (R : L.Relations 2) {u : Fin S.card}
    (hex : ∃ v, r2 S R u v = true) (huniq : ∀ v w, r2 S R u v = true → r2 S R u w = true → v = w)
    (v : Fin S.card) : RelMap R ![u, v] ↔ v = operandS S R u := by
  have hs : ((List.finRange S.card).find? (r2 S R u)).isSome := by
    obtain ⟨v, hv⟩ := hex
    exact List.find?_isSome.mpr ⟨v, List.mem_finRange v, hv⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
  have hw' : r2 S R u w = true := List.find?_some hw
  have hop : operandS S R u = w := by unfold operandS; rw [hw]; rfl
  rw [hop]
  exact ⟨fun h => huniq v w h hw', fun h => h ▸ hw'⟩

theorem operands_pres (hS : Good S) {u : Fin S.card}
    (hu : r1 S feIsAnd u = true ∨ r1 S feIsOr u = true) :
    (∀ v, RelMap feLeft ![u, v] ↔ v = operandS S feLeft u) ∧
      (∀ v, RelMap feRight ![u, v] ↔ v = operandS S feRight u) := by
  obtain ⟨h1, h2, h3, h4⟩ := hS.2.1 u hu
  exact ⟨operand_pres feLeft h1 h2, operand_pres feRight h3 h4⟩

theorem eval_read (hS : Good S) (k : ℕ) (c : Fin k → Const) :
    ∀ (f : ℕ) (u : Fin S.card), (readS S f u).Holds c ↔ eval k c f u
  | 0, _ => by simp [readS, eval, Formula.Holds]
  | f + 1, u => by
    have ih := eval_read hS k c f
    simp only [eval, isKind_pres hS, bits_pres]
    rcases hk : kindS S u with _ | κ
    · simp [readS, hk, Formula.Holds]
    · cases κ
      case and | or =>
        have hu : r1 S feIsAnd u = true ∨ r1 S feIsOr u = true := by
          first
          | exact Or.inl ((isKind_pres hS .and u).mpr hk)
          | exact Or.inr ((isKind_pres hS .or u).mpr hk)
        obtain ⟨hl, hr⟩ := operands_pres hS hu
        simp [readS, hk, Formula.Holds, hl, hr, ih]
      all_goals simp [readS, hk, Formula.Holds]

theorem inRange_read (hS : Good S) (k : ℕ) :
    ∀ (f : ℕ) (u : Fin S.card), (readS S f u).WellFormed k ↔ inRange k f u
  | 0, _ => by simp [readS, inRange, Formula.WellFormed]
  | f + 1, u => by
    have ih := inRange_read hS k f
    simp only [inRange, isKind_pres hS, bits_pres]
    rcases hk : kindS S u with _ | κ
    · simp [readS, hk, Formula.WellFormed]
    · cases κ
      case and | or =>
        have hu : r1 S feIsAnd u = true ∨ r1 S feIsOr u = true := by
          first
          | exact Or.inl ((isKind_pres hS .and u).mpr hk)
          | exact Or.inr ((isKind_pres hS .or u).mpr hk)
        obtain ⟨hl, hr⟩ := operands_pres hS hu
        simp [readS, hk, Formula.WellFormed, hl, hr, ih]
      all_goals simp [readS, hk, Formula.WellFormed, FilterAtom.WellFormed]

/-- A successful run of the recursion of `readB` to depth `k` returns the formula read to
any depth `f ≥ k`. -/
theorem readF_sound : ∀ (k : ℕ) (u : Fin S.card) (m : ℕ) (φ : Formula) (m' : ℕ),
    (Coding.Budget.fixAux (readF S) k u).raw m = some (φ, m') →
    ∀ f, k ≤ f → readS S f u = φ
  | 0, _, _, _, _, h => by simp at h
  | k + 1, u, m, φ, m', h => by
    intro f hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have ih := readF_sound k
    cases m with
    | zero => simp at h
    | succ m =>
      rw [Coding.Budget.raw_fixAux_succ] at h
      rcases hk : kindS S u with _ | κ
      · simp [readF, hk] at h
        simp [readS, hk, h.1]
      · cases κ
        case and | or =>
          simp only [readF, hk, Coding.Budget.raw_bind] at h
          split at h
          · simp at h
          · next a m1 h1 =>
            split at h
            · simp at h
            · next b m2 h2 =>
              simp only [Coding.Budget.raw_pure, Option.some.injEq, Prod.mk.injEq] at h
              simp [readS, hk, ← h.1, ih _ _ _ _ h1 f (by omega), ih _ _ _ _ h2 f (by omega)]
        all_goals
          simp [readF, hk] at h
          simp [readS, hk, h.1]

theorem root_pres {R : L.Relations 1} (huniq : ∀ v w, r1 S R v = true → r1 S R w = true → v = w)
    {r : Fin S.card} (hr : rootS S R = some r) (v : Fin S.card) : RelMap R ![v] ↔ v = r := by
  have hr' : r1 S R r = true := List.find?_some hr
  exact ⟨fun h => huniq v r h hr', fun h => h ▸ hr'⟩

/-- A successful run of `readB` with the budget `S.card` returns the formula read to depth
`S.card`. -/
theorem readB_run {u : Fin S.card} {φ : Formula} (h : (readB S u).run S.card = some φ) :
    readS S S.card u = φ := by
  obtain ⟨m, hm⟩ := Coding.Budget.run_eq_some.mp h
  rw [readB_eq, Coding.Budget.raw_fix] at hm
  exact readF_sound S.card u S.card φ m hm S.card le_rfl

theorem dec_sound (i : Instance) (hi : i ∈ dec S) : IsYes i ↔ problem (Fin S.card) := by
  unfold dec at hi
  split_ifs at hi with hS
  · split at hi
    · next rf rg hrf hrg =>
     split at hi
     · next F G hF' hG' =>
      simp only [Option.mem_def, Option.some.injEq] at hi
      subst hi
      rw [← readB_run hF', ← readB_run hG']
      change _ ↔ Accepts (Fin S.card)
      have hF := root_pres hS.2.2.1 hrf
      have hG := root_pres hS.2.2.2 hrg
      have key : AcceptsWith (kVal (Fin S.card)) (Nat.card (Fin S.card)) rf rg ↔
          IsYes ⟨kS S, readS S S.card rf, readS S S.card rg⟩ := by
        unfold AcceptsWith IsYes Entails
        rw [kVal_pres, Nat.card_eq_fintype_card, Fintype.card_fin, inRange_read hS,
          inRange_read hS]
        simp only [eval_read hS]
      constructor
      · intro h
        exact ⟨rf, rg, (hF rf).mpr rfl, (hG rg).mpr rfl, key.mpr h⟩
      · rintro ⟨rf', rg', hrf', hrg', h⟩
        rw [hF] at hrf'
        rw [hG] at hrg'
        subst hrf' hrg'
        exact key.mp h
     · simp at hi
    · simp at hi
  · simp at hi

/-- A well-formed structure satisfies the conditions of the decoder. -/
theorem good_of_wf (h : WF (Fin S.card)) : Good S := by
  refine ⟨fun u κ κ' h1 h2 => ?_, fun u hu => ?_, fun v w hv hw => ?_, fun v w hv hw => ?_⟩
  · by_contra hne
    exact h.kind_uniq u ⟨(κ, κ'), hne⟩ ⟨h1, h2⟩
  · obtain ⟨⟨v, hv, hv'⟩, ⟨w, hw, hw'⟩⟩ := h.arity u hu
    exact ⟨⟨v, hv⟩, fun a b ha hb => (hv' a ha).trans (hv' b hb).symm,
      ⟨w, hw⟩, fun a b ha hb => (hw' a ha).trans (hw' b hb).symm⟩
  · obtain ⟨y, -, hy⟩ := h.rootF
    exact (hy v hv).trans (hy w hw).symm
  · obtain ⟨y, -, hy⟩ := h.rootG
    exact (hy v hv).trans (hy w hw).symm

section Budget

variable (h : WF (Fin S.card))
include h

/-- `y` is an operand of `x`. -/
def Child (x y : Fin S.card) : Prop := RelMap feLeft ![x, y] ∨ RelMap feRight ![x, y]

theorem child_lt {x y : Fin S.card} (hc : Child x y) : RelMap feLt ![x, y] :=
  (h.operand x y hc).2.2

theorem reach_lt {x y : Fin S.card} (hr : Relation.ReflTransGen Child x y) :
    x = y ∨ RelMap feLt ![x, y] := by
  induction hr with
  | refl => exact Or.inl rfl
  | tail _ hc ih =>
    have := child_lt h hc
    rcases ih with rfl | ih
    · exact Or.inr this
    · exact Or.inr (h.trans _ _ _ ⟨ih, this⟩)

theorem parent_uniq {x x' y : Fin S.card} (hx : Child x y) (hx' : Child x' y) : x = x' :=
  (h.parent x x' y ⟨hx, hx'⟩).1

theorem reach_total {a b v : Fin S.card} (ha : Relation.ReflTransGen Child a v) :
    Relation.ReflTransGen Child b v →
      Relation.ReflTransGen Child a b ∨ Relation.ReflTransGen Child b a := by
  induction ha with
  | refl => exact fun hb => Or.inr hb
  | @tail w v haw hwv ih =>
    intro hb
    rcases hb.cases_tail with rfl | ⟨c, hbc, hcv⟩
    · exact Or.inl (haw.tail hwv)
    · rw [parent_uniq h hcv hwv] at hbc
      exact ih hbc

/-- No element after `u` reaches an operand of `u` other than itself. -/
theorem reach_operand {u x y : Fin S.card} (hy : Child u y) (hux : RelMap feLt ![u, x])
    (hr : Relation.ReflTransGen Child x y) : x = y := by
  rcases hr.cases_tail with rfl | ⟨c, hxc, hcy⟩
  · rfl
  · rw [parent_uniq h hcy hy] at hxc
    rcases reach_lt h hxc with rfl | hxu
    · exact absurd hux (h.irrefl _)
    · exact absurd (h.trans _ _ _ ⟨hux, hxu⟩) (h.irrefl _)

open Classical in
/-- The elements reached from `u` along operands, `u` included. -/
noncomputable def desc (u : Fin S.card) : Finset (Fin S.card) :=
  Finset.univ.filter fun v => Relation.ReflTransGen Child u v

omit h in
theorem mem_desc {u v : Fin S.card} : v ∈ desc u ↔ Relation.ReflTransGen Child u v := by
  simp [desc]

omit h in
theorem one_le_card_desc (u : Fin S.card) : 1 ≤ (desc u).card :=
  Finset.card_pos.mpr ⟨u, mem_desc.mpr Relation.ReflTransGen.refl⟩

theorem card_desc_split {u l r : Fin S.card} (hl : RelMap feLeft ![u, l])
    (hr : RelMap feRight ![u, r]) : (desc l).card + (desc r).card + 1 ≤ (desc u).card := by
  have hcl : Child u l := Or.inl hl
  have hcr : Child u r := Or.inr hr
  have hul := child_lt h hcl
  have hur := child_lt h hcr
  have hnot : ∀ {x : Fin S.card}, RelMap feLt ![u, x] → u ∉ desc x := by
    intro x hux hx
    rcases reach_lt h (mem_desc.mp hx) with rfl | hxu
    · exact h.irrefl _ hux
    · exact h.irrefl _ (h.trans _ _ _ ⟨hux, hxu⟩)
  have hdisj : Disjoint (desc l) (desc r) := by
    rw [Finset.disjoint_left]
    intro v hvl hvr
    have hlr : l = r := by
      rcases reach_total h (mem_desc.mp hvl) (mem_desc.mp hvr) with h' | h'
      · exact reach_operand h hcr hul h'
      · exact (reach_operand h hcl hur h').symm
    subst hlr
    exact (h.parent u u l ⟨hcl, hcl⟩).2 ⟨hl, hr⟩
  have hsub : insert u (desc l ∪ desc r) ⊆ desc u := by
    intro v hv
    rw [Finset.mem_insert, Finset.mem_union] at hv
    rw [mem_desc]
    rcases hv with rfl | hv | hv
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head hcl (mem_desc.mp hv)
    · exact Relation.ReflTransGen.head hcr (mem_desc.mp hv)
  have hu : u ∉ desc l ∪ desc r := by
    rw [Finset.mem_union]
    rintro (h' | h')
    · exact hnot hul h'
    · exact hnot hur h'
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hu, Finset.card_union_of_disjoint hdisj] at this
  omega

omit h in
open Classical in
/-- The number of elements after `u` in the order. -/
noncomputable def after (u : Fin S.card) : ℕ :=
  (Finset.univ.filter fun v => RelMap feLt ![u, v]).card

theorem after_lt {u l : Fin S.card} (hul : RelMap feLt ![u, l]) : after l < after u := by
  classical
  unfold after
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨l, by simpa using hul, by simpa using h.irrefl l⟩
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact h.trans _ _ _ ⟨hul, hv⟩

/-- On a well-formed structure, the recursion of `readB` at `u`, with a budget at least the
number of elements reached from `u` and a depth at least the budget, succeeds and spends at
most that number. -/
theorem readF_total (hS : Good S) : ∀ (n : ℕ) (u : Fin S.card), after u = n →
    ∀ k m, (desc u).card ≤ m → m ≤ k →
    ∃ φ m', (Coding.Budget.fixAux (readF S) k u).raw m = some (φ, m') ∧ m' ≤ m ∧
      m ≤ m' + (desc u).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u hn k m hm hmk
  have h1 := one_le_card_desc u
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Coding.Budget.raw_fixAux_succ]
  have conn : ∀ (hu : r1 S feIsAnd u = true ∨ r1 S feIsOr u = true),
      ∃ a m1 b m2, (Coding.Budget.fixAux (readF S) k (operandS S feLeft u)).raw m = some (a, m1) ∧
        (Coding.Budget.fixAux (readF S) k (operandS S feRight u)).raw m1 = some (b, m2) ∧
        m2 ≤ m + 1 ∧ m + 1 ≤ m2 + (desc u).card := by
    intro hu
    obtain ⟨hl, hr⟩ := operands_pres hS hu
    have hlu := (hl (operandS S feLeft u)).mpr rfl
    have hru := (hr (operandS S feRight u)).mpr rfl
    have hsplit := card_desc_split h hlu hru
    have hal := after_lt h (child_lt h (Or.inl hlu))
    have har := after_lt h (child_lt h (Or.inr hru))
    obtain ⟨a, m1, e1, h1a, h1b⟩ :=
      ih _ (hn ▸ hal) (operandS S feLeft u) rfl k m (by omega) (by omega)
    obtain ⟨b, m2, e2, h2a, h2b⟩ :=
      ih _ (hn ▸ har) (operandS S feRight u) rfl k m1 (by omega) (by omega)
    exact ⟨a, m1, b, m2, e1, e2, by omega, by omega⟩
  rcases hk : kindS S u with _ | κ
  · simp only [readF, hk]
    exact ⟨_, m, rfl, by omega, by omega⟩
  · cases κ
    case and | or =>
      have hu : r1 S feIsAnd u = true ∨ r1 S feIsOr u = true := by
        first
        | exact Or.inl ((isKind_pres hS .and u).mpr hk)
        | exact Or.inr ((isKind_pres hS .or u).mpr hk)
      obtain ⟨a, m1, b, m2, e1, e2, hb1, hb2⟩ := conn hu
      simp only [readF, hk, Coding.Budget.raw_bind, Coding.Budget.raw_pure, e1, e2]
      exact ⟨_, m2, rfl, hb1, hb2⟩
    all_goals
      simp only [readF, hk]
      exact ⟨_, m, rfl, by omega, by omega⟩

/-- On a well-formed structure, `readB` succeeds with the budget `S.card`. -/
theorem readB_run_isSome (hS : Good S) (u : Fin S.card) :
    ∃ φ, (readB S u).run S.card = some φ := by
  have hc : (desc u).card ≤ S.card :=
    (Finset.card_le_univ _).trans (by simp)
  obtain ⟨φ, m', e, -⟩ := readF_total h hS _ u rfl S.card S.card hc le_rfl
  exact ⟨φ, Coding.Budget.run_eq_some.mpr ⟨m', by rw [readB_eq, Coding.Budget.raw_fix]; exact e⟩⟩

end Budget

theorem dec_total (_hpos : 0 < S.card) (hW : wellFormed (Fin S.card)) : (dec S).isSome := by
  have h := (realize_wfSentence (Fin S.card)).mp hW
  have hS := good_of_wf h
  obtain ⟨rf, hrf, -⟩ := h.rootF
  obtain ⟨rg, hrg, -⟩ := h.rootG
  have h1 : (rootS S feRootF).isSome := List.find?_isSome.mpr ⟨rf, List.mem_finRange rf, hrf⟩
  have h2 : (rootS S feRootG).isSome := List.find?_isSome.mpr ⟨rg, List.mem_finRange rg, hrg⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h1
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h2
  obtain ⟨φ, hφ⟩ := readB_run_isSome h hS a
  obtain ⟨ψ, hψ⟩ := readB_run_isSome h hS b
  unfold dec
  rw [ite_eq_left hS, ha, hb]
  simp only [hφ, hψ, Option.isSome_some]

end Decoder

/-- The decoding of well-formed structures into instances. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec := dec
  sound := fun _ => dec_sound
  total := fun _ => dec_total

end Spec

/-- Proposition 15 of Hanisch and Krötzsch (ICDT 2026), for the filter predicates `x = y + z`,
`x = y · z` and `x = n` (`n ∈ ℕ`): deciding `F ⊨ G` for `k > 0` and `F, G ∈ F_k` is co-RE-hard,
on well-formed structures. -/
def MainStatement : Prop := DescriptiveComplexity.coRE.Hard (Spec.wellFormed ⊓ Spec.problem)
