import Mathlib

/-!
# Evaluation of Boolean restrictor-free GQL queries with an `M`-data type

Decision problems of Theorem 4.3 (restrictor-free case) of
"Complexity of Evaluating GQL Queries" (Figueira, Lin, Peterfreund).

* The fixed part (`Param`) is a data type `M ∈ {M_{ℕ,+,<}, M_{ℝ,+,≤}, M_{ℝ,+,×,≤}}`
  together with a Boolean, restrictor-free GQL query `Q` with an `M`-data type.
* The measured part (`Instance`) is a property graph whose property values are
  `M`-definable elements, given by finite codes.
* `IsYes (M, Q) G` holds iff `G` is a well-formed property graph for `M` and the
  Boolean query `Q` evaluates to true on `G` (its result contains the empty tuple).
-/

namespace Problem

/-! ## Data types `M` -/

/-- The three infinite structures of Section 4:
* `lia` : `M_{ℕ,+,<} = ⟨ℕ, 0, 1, +, ≤⟩`,
* `lra` : `M_{ℝ,+,≤} = ⟨ℝ, 0, 1, +, ≤⟩`,
* `rof` : `M_{ℝ,+,×,≤} = ⟨ℝ, 0, 1, +, ·, ≤⟩`. -/
inductive DataType : Type
  | lia
  | lra
  | rof
  deriving DecidableEq

namespace DataType

/-- The domain `D` of the structure `M`. -/
def Dom : DataType → Type
  | lia => ℕ
  | lra => ℝ
  | rof => ℝ

/-- The constant `0` of `M`. -/
def zero : (M : DataType) → M.Dom
  | lia => (0 : ℕ)
  | lra => (0 : ℝ)
  | rof => (0 : ℝ)

/-- The constant `1` of `M`. -/
def one : (M : DataType) → M.Dom
  | lia => (1 : ℕ)
  | lra => (1 : ℝ)
  | rof => (1 : ℝ)

/-- The function `+` of `M`. -/
def add : (M : DataType) → M.Dom → M.Dom → M.Dom
  | lia, a, b => (show ℕ from a) + (show ℕ from b)
  | lra, a, b => (show ℝ from a) + (show ℝ from b)
  | rof, a, b => (show ℝ from a) + (show ℝ from b)

/-- The relation `≤` of `M`. -/
def le : (M : DataType) → M.Dom → M.Dom → Prop
  | lia, a, b => (show ℕ from a) ≤ (show ℕ from b)
  | lra, a, b => (show ℝ from a) ≤ (show ℝ from b)
  | rof, a, b => (show ℝ from a) ≤ (show ℝ from b)

/-- The `M`-definable elements of the domain of `M`, used as constants `c` in `M`-terms:
all naturals for `M_{ℕ,+,<}`, the rationals for `M_{ℝ,+,≤}`, the real algebraic
numbers for `M_{ℝ,+,×,≤}`. -/
def Const : DataType → Type
  | lia => ℕ
  | lra => ℚ
  | rof => {x : ℝ // IsAlgebraic ℚ x}

/-- The element of the domain denoted by a definable constant. -/
def constVal : (M : DataType) → M.Const → M.Dom
  | lia, c => (show ℕ from c)
  | lra, c => ((show ℚ from c) : ℝ)
  | rof, c => (show {x : ℝ // IsAlgebraic ℚ x} from c).val

end DataType

open DataType

/-- Function names of the vocabulary of `M`, indexed by their arity:
`0`, `1` and `+` in all three structures, and `·` in `M_{ℝ,+,×,≤}` only. -/
inductive FunSym : DataType → ℕ → Type
  | zero (M : DataType) : FunSym M 0
  | one (M : DataType) : FunSym M 0
  | add (M : DataType) : FunSym M 2
  | mul : FunSym DataType.rof 2

/-- Interpretation of a function name in `M`. -/
def FunSym.interp : {M : DataType} → {m : ℕ} → FunSym M m → (Fin m → M.Dom) → M.Dom
  | M, _, .zero _, _ => M.zero
  | M, _, .one _, _ => M.one
  | M, _, .add _, a => M.add (a 0) (a 1)
  | _, _, .mul, a => (show ℝ from a 0) * (show ℝ from a 1)

/-- Relation names of the vocabulary of `M`, indexed by their arity: `≤`. -/
inductive RelSym : DataType → ℕ → Type
  | le (M : DataType) : RelSym M 2

/-- Interpretation of a relation name in `M`. -/
def RelSym.interp : {M : DataType} → {m : ℕ} → RelSym M m → (Fin m → M.Dom) → Prop
  | M, _, .le _, a => M.le (a 0) (a 1)

/-! ## Property graphs (the instances) -/

/-- Node and edge identifiers. The sets `N` (nodes) and `E` (edges) are disjoint copies
of `ℕ`. -/
inductive Obj : Type
  | node (n : ℕ)
  | edge (e : ℕ)
  deriving DecidableEq

/-- Finite code of a property value. Values are natural numbers for `M_{ℕ,+,<}` and
rational numbers for the two structures over the reals:
* `nat n` : the natural number `n` (for `M_{ℕ,+,<}`);
* `rat num den` : the rational `num / den` (for `M_{ℝ,+,≤}` and `M_{ℝ,+,×,≤}`). -/
inductive ValueCode : Type
  | nat (n : ℕ)
  | rat (num : ℤ) (den : ℕ)
  deriving DecidableEq

/-- `Decodes M c d`: the code `c` is a valid code for the data type `M` and denotes the
element `d` of the domain of `M`. -/
def Decodes : (M : DataType) → ValueCode → M.Dom → Prop
  | .lia, .nat n, d => (show ℕ from d) = n
  | .lra, .rat num den, d => den ≠ 0 ∧ (show ℝ from d) = (num : ℝ) / (den : ℝ)
  | .rof, .rat num den, d => den ≠ 0 ∧ (show ℝ from d) = (num : ℝ) / (den : ℝ)
  | _, _, _ => False

/-- A property graph `(N, E, src, tgt, prop, lbl)` given by finite lists:
* `nodes` : the node identifiers `N^G`;
* `edges` : triples `(e, s, t)`: edge `e ∈ E^G` with `src(e) = s`, `tgt(e) = t`;
* `labels` : the pairs `(o, ℓ) ∈ lbl^G`;
* `props` : triples `(o, k, v)`: `prop^G(o, k)` is the value coded by `v`.
Labels and keys are natural numbers. -/
structure PropertyGraph : Type where
  nodes : List ℕ
  edges : List (ℕ × ℕ × ℕ)
  labels : List (Obj × ℕ)
  props : List (Obj × ℕ × ValueCode)
  deriving DecidableEq

namespace PropertyGraph

/-- `o` is a node or an edge of `G`. -/
def HasObj (G : PropertyGraph) : Obj → Prop
  | .node n => n ∈ G.nodes
  | .edge e => ∃ s t, (e, s, t) ∈ G.edges

/-- `G` is a well-formed property graph whose property values are `M`-definable
elements: edge identifiers are distinct (so `src`, `tgt` are functions), edges join
nodes of `G`, labels and properties are attached to nodes or edges of `G`, `prop` is a
partial function (each pair `(o, k)` occurs at most once), and each property value is a
valid code for `M`. -/
def Valid (M : DataType) (G : PropertyGraph) : Prop :=
  (G.edges.map (·.1)).Nodup ∧
  (∀ e s t, (e, s, t) ∈ G.edges → s ∈ G.nodes ∧ t ∈ G.nodes) ∧
  (∀ o l, (o, l) ∈ G.labels → G.HasObj o) ∧
  (∀ o k v, (o, k, v) ∈ G.props → G.HasObj o ∧ ∃ d, Decodes M v d) ∧
  (G.props.map fun p => (p.1, p.2.1)).Nodup

/-- `prop^G(o, k)` is defined and equals `d`. -/
def PropVal (M : DataType) (G : PropertyGraph) (o : Obj) (k : ℕ) (d : M.Dom) : Prop :=
  ∃ v, (o, k, v) ∈ G.props ∧ Decodes M v d

end PropertyGraph

/-- Length of the binary representation of a natural number. -/
def natBits (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Length of the binary representation of an integer (sign bit and magnitude). -/
def intBits (z : ℤ) : ℕ := 1 + natBits z.natAbs

/-- Size of an object identifier (tag bit and identifier). -/
def Obj.size : Obj → ℕ
  | .node n => 1 + natBits n
  | .edge e => 1 + natBits e

/-- Size of a value code. -/
def ValueCode.size : ValueCode → ℕ
  | .nat n => 2 + natBits n
  | .rat num den => 2 + intBits num + natBits den

/-! ## Restrictor-free GQL with an `M`-data type: syntax -/

/-- `M`-terms `χ := x.a | c | y | fᵐ(χ₁, …, χₘ)`, where `x` is a GQL variable, `a` a key,
`c` an `M`-definable constant, `y` a variable ranging over the domain of `M`, and `f` a
function name of `M`. Variables of both kinds are natural numbers. -/
inductive MTerm (M : DataType) : Type
  | prop (x a : ℕ)
  | const (c : M.Const)
  | var (y : ℕ)
  | app {m : ℕ} (f : FunSym M m) (args : Fin m → MTerm M)

/-- `M`-conditions: `θ := x.k = x'.k' | ℓ(x) | θ ∨ θ | θ ∧ θ | ¬θ | Rᵐ(χ₁, …, χₘ)`,
together with quantification `∃y θ` over the domain of `M`. -/
inductive Cond (M : DataType) : Type
  | propEq (x k x' k' : ℕ)
  | label (l x : ℕ)
  | or (θ₁ θ₂ : Cond M)
  | and (θ₁ θ₂ : Cond M)
  | not (θ : Cond M)
  | rel {m : ℕ} (R : RelSym M m) (args : Fin m → MTerm M)
  | ex (y : ℕ) (θ : Cond M)

/-- Path patterns
`π := (x) | −x→ | ←x− | π₁ π₂ | π₁ + π₂ | π^{n..m} | π⟨θ⟩`,
where the variable of node and edge patterns is optional, and `m = none` stands for
`m = ∞`. -/
inductive Pattern (M : DataType) : Type
  | node (x : Option ℕ)
  | fwd (x : Option ℕ)
  | bwd (x : Option ℕ)
  | concat (π₁ π₂ : Pattern M)
  | disj (π₁ π₂ : Pattern M)
  | rep (π : Pattern M) (n : ℕ) (m : Option ℕ)
  | filter (π : Pattern M) (θ : Cond M)

/-- Attributes of query results: elements `x` and `x.k` of a return list `Ω`. -/
inductive Attr : Type
  | var (x : ℕ)
  | prop (x k : ℕ)
  deriving DecidableEq

/-- Selection conditions `θ := x = y | θ ∨ θ | θ ∧ θ | ¬θ` of relational algebra. -/
inductive SelCond : Type
  | eq (x y : ℕ)
  | or (θ₁ θ₂ : SelCond)
  | and (θ₁ θ₂ : SelCond)
  | not (θ : SelCond)

/-- Restrictor-free GQL queries:
`Q := R_{π_Ω} | Q ∪ Q | Q × Q | Q \ Q | π_x̄ Q | σ_θ Q`, where every output pattern
`π_Ω` carries no restrictor. -/
inductive Query (M : DataType) : Type
  | pat (π : Pattern M) (Ω : List Attr)
  | union (Q₁ Q₂ : Query M)
  | prod (Q₁ Q₂ : Query M)
  | diff (Q₁ Q₂ : Query M)
  | proj (xs : List ℕ) (Q : Query M)
  | select (θ : SelCond) (Q : Query M)

/-! ### Free variables, schemas and well-formedness -/

/-- GQL variables occurring in an `M`-term. -/
def MTerm.fv {M : DataType} : MTerm M → Finset ℕ
  | .prop x _ => {x}
  | .const _ => ∅
  | .var _ => ∅
  | .app _ args => Finset.univ.biUnion fun i => (args i).fv

/-- Variables over the domain of `M` occurring in an `M`-term. -/
def MTerm.mvars {M : DataType} : MTerm M → Finset ℕ
  | .prop _ _ => ∅
  | .const _ => ∅
  | .var y => {y}
  | .app _ args => Finset.univ.biUnion fun i => (args i).mvars

/-- GQL variables occurring in a condition. -/
def Cond.fv {M : DataType} : Cond M → Finset ℕ
  | .propEq x _ x' _ => {x, x'}
  | .label _ x => {x}
  | .or θ₁ θ₂ => θ₁.fv ∪ θ₂.fv
  | .and θ₁ θ₂ => θ₁.fv ∪ θ₂.fv
  | .not θ => θ.fv
  | .rel _ args => Finset.univ.biUnion fun i => (args i).fv
  | .ex _ θ => θ.fv

/-- Free variables over the domain of `M` of a condition. -/
def Cond.mvars {M : DataType} : Cond M → Finset ℕ
  | .propEq _ _ _ _ => ∅
  | .label _ _ => ∅
  | .or θ₁ θ₂ => θ₁.mvars ∪ θ₂.mvars
  | .and θ₁ θ₂ => θ₁.mvars ∪ θ₂.mvars
  | .not θ => θ.mvars
  | .rel _ args => Finset.univ.biUnion fun i => (args i).mvars
  | .ex y θ => θ.mvars.erase y

/-- Free variables `fv(π)` of a path pattern. -/
def Pattern.fv {M : DataType} : Pattern M → Finset ℕ
  | .node x => match x with | some x => {x} | none => ∅
  | .fwd x => match x with | some x => {x} | none => ∅
  | .bwd x => match x with | some x => {x} | none => ∅
  | .concat π₁ π₂ => π₁.fv ∪ π₂.fv
  | .disj π₁ _ => π₁.fv
  | .rep _ _ _ => ∅
  | .filter π _ => π.fv

/-- Syntactic side conditions on path patterns: `fv(π₁) = fv(π₂)` in `π₁ + π₂`,
`n ≤ m` in `π^{n..m}`, and, in `π⟨θ⟩`, `fv(θ) ⊆ fv(π)` and `θ` has no free variable
over the domain of `M`. -/
def Pattern.WF {M : DataType} : Pattern M → Prop
  | .node _ => True
  | .fwd _ => True
  | .bwd _ => True
  | .concat π₁ π₂ => π₁.WF ∧ π₂.WF
  | .disj π₁ π₂ => π₁.WF ∧ π₂.WF ∧ π₁.fv = π₂.fv
  | .rep π n m => π.WF ∧ ∀ m', m = some m' → n ≤ m'
  | .filter π θ => π.WF ∧ θ.fv ⊆ π.fv ∧ θ.mvars = ∅

/-- Variables of a selection condition. -/
def SelCond.vars : SelCond → Finset ℕ
  | .eq x y => {x, y}
  | .or θ₁ θ₂ => θ₁.vars ∪ θ₂.vars
  | .and θ₁ θ₂ => θ₁.vars ∪ θ₂.vars
  | .not θ => θ.vars

/-- The schema `sch(Q)` of a query (as a set of attributes). -/
def Query.sch {M : DataType} : Query M → Finset Attr
  | .pat _ Ω => Ω.toFinset
  | .union Q₁ _ => Q₁.sch
  | .prod Q₁ Q₂ => Q₁.sch ∪ Q₂.sch
  | .diff Q₁ _ => Q₁.sch
  | .proj xs _ => (xs.map Attr.var).toFinset
  | .select _ Q => Q.sch

/-- Well-formedness of a query: well-formed patterns, and the usual schema conditions of
relational algebra (equal schemas for `∪` and `\`, disjoint schemas for `×`, projected
and selected attributes belong to the schema). -/
def Query.WF {M : DataType} : Query M → Prop
  | .pat π _ => π.WF
  | .union Q₁ Q₂ => Q₁.WF ∧ Q₂.WF ∧ Q₁.sch = Q₂.sch
  | .prod Q₁ Q₂ => Q₁.WF ∧ Q₂.WF ∧ Disjoint Q₁.sch Q₂.sch
  | .diff Q₁ Q₂ => Q₁.WF ∧ Q₂.WF ∧ Q₁.sch = Q₂.sch
  | .proj xs Q => Q.WF ∧ ∀ x ∈ xs, Attr.var x ∈ Q.sch
  | .select θ Q => Q.WF ∧ ∀ x ∈ θ.vars, Attr.var x ∈ Q.sch

/-! ## Semantics -/

/-- A path `n₀ e₀ n₁ e₁ ⋯ e_{k-1} n_k`, stored as `n₀` and the list of pairs
`(eᵢ, nᵢ₊₁)`. -/
structure Path : Type where
  start : ℕ
  steps : List (ℕ × ℕ)

/-- `tgt(p)`, the last node of a path. -/
def Path.tgt (p : Path) : ℕ :=
  match p.steps.getLast? with
  | some s => s.2
  | none => p.start

/-- Concatenation `p₁ p₂` of paths (used when `tgt(p₁) = src(p₂)`). -/
def Path.append (p₁ p₂ : Path) : Path :=
  ⟨p₁.start, p₁.steps ++ p₂.steps⟩

/-- Partial assignments `μ : Vars → N ∪ E`. -/
abbrev Assignment : Type := ℕ → Option Obj

/-- The empty assignment `∅`. -/
def Assignment.empty : Assignment := fun _ => none

/-- The assignment `{x ↦ o}` (or `∅` when the optional variable is absent). -/
def Assignment.single : Option ℕ → Obj → Assignment
  | some x, o => fun y => if y = x then some o else none
  | none, _ => Assignment.empty

/-- `μ₁ ∼ μ₂`: the assignments agree on their common domain. -/
def Assignment.Compat (μ₁ μ₂ : Assignment) : Prop :=
  ∀ x o₁ o₂, μ₁ x = some o₁ → μ₂ x = some o₂ → o₁ = o₂

/-- `μ₁ ⋈ μ₂`. -/
def Assignment.join (μ₁ μ₂ : Assignment) : Assignment := fun x =>
  match μ₁ x with
  | some o => some o
  | none => μ₂ x

section Semantics

variable {M : DataType} (G : PropertyGraph)

/-- `TermDen G μ ν χ d`: the `M`-term `χ` denotes `d` in `M`, under the assignment `μ` of
GQL variables and the valuation `ν` of variables over the domain of `M`; a term `x.a`
denotes `prop(μ(x), a)` and has no denotation when this is undefined. -/
def TermDen (μ : Assignment) (ν : ℕ → M.Dom) : MTerm M → M.Dom → Prop
  | .prop x a, d => ∃ o, μ x = some o ∧ G.PropVal M o a d
  | .const c, d => d = M.constVal c
  | .var y, d => d = ν y
  | .app f args, d =>
      ∃ ds : Fin _ → M.Dom, (∀ i, TermDen μ ν (args i) (ds i)) ∧ d = f.interp ds

/-- `⟦θ⟧^G_μ = ⊤` for an `M`-condition `θ`, under the valuation `ν` of the variables over
the domain of `M`. -/
def CondHolds (μ : Assignment) : (ℕ → M.Dom) → Cond M → Prop
  | _, .propEq x k x' k' =>
      ∃ o o' d, μ x = some o ∧ μ x' = some o' ∧ G.PropVal M o k d ∧ G.PropVal M o' k' d
  | _, .label l x => ∃ o, μ x = some o ∧ (o, l) ∈ G.labels
  | ν, .or θ₁ θ₂ => CondHolds μ ν θ₁ ∨ CondHolds μ ν θ₂
  | ν, .and θ₁ θ₂ => CondHolds μ ν θ₁ ∧ CondHolds μ ν θ₂
  | ν, .not θ => ¬ CondHolds μ ν θ
  | ν, .rel R args =>
      ∃ ds : Fin _ → M.Dom, (∀ i, TermDen G μ ν (args i) (ds i)) ∧ R.interp ds
  | ν, .ex y θ => ∃ d : M.Dom, CondHolds μ (Function.update ν y d) θ

/-- `⟦π⟧^G_k` for the path-pattern semantics `S = ⟦π⟧^G`: `⟦π⟧^G_0` is the set of
single-node paths `(n)`, `n ∈ N^G`, and `⟦π⟧^G_{k+1}` is the set of concatenations
`p₁ p` with `(p₁, μ₁) ∈ ⟦π⟧^G` and `p ∈ ⟦π⟧^G_k`. All assignments are `∅`. -/
def IterSem (S : Path → Assignment → Prop) : ℕ → Path → Prop
  | 0, p => ∃ n ∈ G.nodes, p = ⟨n, []⟩
  | k + 1, p => ∃ p₁ μ₁ p₂, S p₁ μ₁ ∧ IterSem S k p₂ ∧ p₁.tgt = p₂.start ∧
      p = p₁.append p₂

/-- `(p, μ) ∈ ⟦π⟧^G`: semantics of path patterns (Figure 2 of the paper). -/
def PatSem : Pattern M → Path → Assignment → Prop
  | .node x, p, μ => ∃ n ∈ G.nodes, p = ⟨n, []⟩ ∧ μ = Assignment.single x (.node n)
  | .fwd x, p, μ => ∃ e n₁ n₂, (e, n₁, n₂) ∈ G.edges ∧ p = ⟨n₁, [(e, n₂)]⟩ ∧
      μ = Assignment.single x (.edge e)
  | .bwd x, p, μ => ∃ e n₁ n₂, (e, n₂, n₁) ∈ G.edges ∧ p = ⟨n₁, [(e, n₂)]⟩ ∧
      μ = Assignment.single x (.edge e)
  | .concat π₁ π₂, p, μ => ∃ p₁ μ₁ p₂ μ₂, PatSem π₁ p₁ μ₁ ∧ PatSem π₂ p₂ μ₂ ∧
      p₁.tgt = p₂.start ∧ μ₁.Compat μ₂ ∧ p = p₁.append p₂ ∧ μ = μ₁.join μ₂
  | .disj π₁ π₂, p, μ => PatSem π₁ p μ ∨ PatSem π₂ p μ
  | .rep π n m, p, μ => μ = Assignment.empty ∧
      ∃ i, n ≤ i ∧ (∀ m', m = some m' → i ≤ m') ∧ IterSem G (PatSem π) i p
  | .filter π θ, p, μ => PatSem π p μ ∧ CondHolds G μ (fun _ => M.zero) θ

/-- Values of query results: elements of `N ∪ E ∪ P`, where property values are
elements of the domain of `M`. -/
inductive Val (M : DataType) : Type
  | obj (o : Obj)
  | data (d : M.Dom)

/-- `μ_Ω(ω) = v` for an attribute `ω`: `μ(x)` for `ω = x` and `prop(μ(x), k)` for
`ω = x.k` (both required to be defined). -/
def AttrVal (μ : Assignment) : Attr → Val M → Prop
  | .var x, v => ∃ o, μ x = some o ∧ v = .obj o
  | .prop x k, v => ∃ o d, μ x = some o ∧ G.PropVal M o k d ∧ v = .data d

/-- Tuples of a relation with named attributes: a tuple over schema `X` maps each attribute
of `X` to a value and every other attribute to `none`. -/
abbrev Tuple (M : DataType) : Type := Attr → Option (Val M)

/-- Truth of a selection condition on a tuple. -/
def SelHolds (t : Tuple M) : SelCond → Prop
  | .eq x y => ∃ v, t (.var x) = some v ∧ t (.var y) = some v
  | .or θ₁ θ₂ => SelHolds t θ₁ ∨ SelHolds t θ₂
  | .and θ₁ θ₂ => SelHolds t θ₁ ∧ SelHolds t θ₂
  | .not θ => ¬ SelHolds t θ

/-- `t ∈ ⟦Q⟧^G`: the output pattern `π_Ω` returns the tuples `μ_Ω` for `(p, μ) ∈ ⟦π⟧^G`
with `μ` compatible with `Ω`; composite queries follow standard relational algebra. -/
def QuerySem : Query M → Tuple M → Prop
  | .pat π Ω, t => ∃ p μ, PatSem G π p μ ∧
      ∀ a, (a ∈ Ω → ∃ v, t a = some v ∧ AttrVal G μ a v) ∧ (a ∉ Ω → t a = none)
  | .union Q₁ Q₂, t => QuerySem Q₁ t ∨ QuerySem Q₂ t
  | .prod Q₁ Q₂, t => ∃ t₁ t₂, QuerySem Q₁ t₁ ∧ QuerySem Q₂ t₂ ∧
      t = fun a => match t₁ a with
        | some v => some v
        | none => t₂ a
  | .diff Q₁ Q₂, t => QuerySem Q₁ t ∧ ¬ QuerySem Q₂ t
  | .proj xs Q, t => ∃ t', QuerySem Q t' ∧
      t = fun a => if a ∈ xs.map Attr.var then t' a else none
  | .select θ Q, t => QuerySem Q t ∧ SelHolds t θ

end Semantics

/-! ## The decision problems -/

/-- The fixed part: a data type `M` among the three structures, and a well-formed,
Boolean (empty schema), restrictor-free GQL query `Q` with an `M`-data type. -/
structure Param : Type where
  M : DataType
  Q : Query M
  wf : Q.WF
  boolean : Q.sch = ∅

/-- The measured part: a property graph. -/
abbrev Instance : Type := PropertyGraph

/-- Size of a property graph: total length of the binary representations of all the
numbers it lists. -/
def size (G : Instance) : ℕ :=
  1 + (G.nodes.map natBits).sum +
    (G.edges.map fun e => natBits e.1 + natBits e.2.1 + natBits e.2.2).sum +
    (G.labels.map fun l => l.1.size + natBits l.2).sum +
    (G.props.map fun p => p.1.size + natBits p.2.1 + p.2.2.size).sum

/-- Yes-instances: `G` is a well-formed property graph with `M`-definable property values,
and the Boolean query `Q` is true on `G`, i.e. the empty tuple belongs to `⟦Q⟧^G`. -/
def IsYes (P : Param) (G : Instance) : Prop :=
  G.Valid P.M ∧ QuerySem G P.Q (fun _ => none)

end Problem
