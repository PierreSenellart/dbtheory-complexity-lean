import Mathlib

/-!
# Evaluation of restrictor-free GQL queries (data complexity)

Formalization of the decision problems of Theorem 3.3 of
"Complexity of Evaluating GQL Queries" (Figueira, Lin, Peterfreund):
given a fixed restrictor-free GQL query `Q`, the input is a property graph `G`
together with a candidate tuple `t̄`, and the question is whether `t̄ ∈ ⟦Q⟧^G`.

The countably infinite, pairwise disjoint sets of the paper are modelled as follows:
nodes `N`, edges `E`, labels `L`, property values `P`, keys `K` and variables `Vars`
are all represented by natural numbers; disjointness of `N`, `E` and `P` is enforced
by the tags of the sum types `Obj` and `Value`, while labels, keys and variables only
ever occur in positions of their own sort.
-/

namespace Problem

/-- Variables (`Vars`). -/
abbrev Var := ℕ
/-- Labels (`L`). -/
abbrev Label := ℕ
/-- Keys (`K`). -/
abbrev Key := ℕ
/-- Property values (`P`). -/
abbrev PVal := ℕ

/-- A graph object: a node identifier (from `N`) or an edge identifier (from `E`). -/
inductive Obj where
  | node (n : ℕ)
  | edge (e : ℕ)
  deriving DecidableEq, Repr

/-- A value that may occur in a query answer: an element of `N ∪ E ∪ P`. -/
inductive Value where
  | node (n : ℕ)
  | edge (e : ℕ)
  | data (v : PVal)
  deriving DecidableEq, Repr

/-- The value corresponding to a graph object. -/
def Obj.toValue : Obj → Value
  | .node n => .node n
  | .edge e => .edge e

/-! ## Property graphs -/

/-- A property graph `(N, E, src, tgt, prop, lbl)`, given as finite lists:
* `nodes`  : the node identifiers `N^G`;
* `edges`  : triples `(e, src(e), tgt(e))`, describing `E^G` and the functions `src`, `tgt`;
* `props`  : triples `(o, k, v)` meaning `prop(o, k) = v`;
* `labels` : pairs `(o, ℓ)` meaning `(o, ℓ) ∈ lbl`. -/
structure Graph where
  nodes : List ℕ
  edges : List (ℕ × ℕ × ℕ)
  props : List (Obj × Key × PVal)
  labels : List (Obj × Label)
  deriving DecidableEq, Repr

namespace Graph

/-- `o ∈ N^G ∪ E^G`. -/
def IsObj (G : Graph) : Obj → Prop
  | .node n => n ∈ G.nodes
  | .edge e => ∃ s t, (e, s, t) ∈ G.edges

/-- The lists describe a property graph: `src`, `tgt` are functions `E^G → N^G`,
`prop` is a partial function `(E^G ∪ N^G) × K → P`, and `lbl ⊆ (E^G ∪ N^G) × L`. -/
def WellFormed (G : Graph) : Prop :=
  (∀ e s t, (e, s, t) ∈ G.edges → s ∈ G.nodes ∧ t ∈ G.nodes) ∧
  (∀ e s t s' t', (e, s, t) ∈ G.edges → (e, s', t') ∈ G.edges → s = s' ∧ t = t') ∧
  (∀ o k v, (o, k, v) ∈ G.props → G.IsObj o) ∧
  (∀ o k v v', (o, k, v) ∈ G.props → (o, k, v') ∈ G.props → v = v') ∧
  (∀ o l, (o, l) ∈ G.labels → G.IsObj o)

/-- The partial function `prop(o, k)`. -/
def propOf (G : Graph) (o : Obj) (k : Key) : Option PVal :=
  (G.props.find? (fun r => decide (r.1 = o ∧ r.2.1 = k))).map (fun r => r.2.2)

end Graph

/-! ## Paths and partial assignments -/

/-- A path `n₀ e₀ n₁ e₁ ⋯ e_{k-1} n_k`, stored as its first node `n₀`
and the list of pairs `(eᵢ, nᵢ₊₁)`. -/
structure Path where
  start : ℕ
  steps : List (ℕ × ℕ)
  deriving DecidableEq, Repr

namespace Path

/-- `src(p) = n₀`. -/
def src (p : Path) : ℕ := p.start

/-- `tgt(p) = n_k`. -/
def tgt (p : Path) : ℕ := (p.steps.getLast?.map Prod.snd).getD p.start

/-- `len(p) = k`. -/
def len (p : Path) : ℕ := p.steps.length

/-- Concatenation `p₁ p₂` (meaningful when `p₁ ∥ p₂`, i.e. `tgt(p₁) = src(p₂)`). -/
def append (p q : Path) : Path := ⟨p.start, p.steps ++ q.steps⟩

/-- Concatenation `p₁ ⋯ p_k` of a nonempty list of paths, defined when consecutive
paths are concatenable (`pᵢ ∥ pᵢ₊₁`). -/
def concatAll : List Path → Option Path
  | [] => none
  | [p] => some p
  | p :: ps =>
    match concatAll ps with
    | none => none
    | some q => if p.tgt = q.src then some (p.append q) else none

end Path

/-- Partial assignments `μ : Vars → N ∪ E`. -/
abbrev Mapping := Var → Option Obj

namespace Mapping

/-- The empty assignment `∅`. -/
def empty : Mapping := fun _ => none

/-- The assignment `{x ↦ o}` (or `∅` when the pattern variable is omitted). -/
def bind : Option Var → Obj → Mapping
  | none, _ => empty
  | some x, o => fun y => if y = x then some o else none

/-- `μ₁ ∼ μ₂`: the assignments agree on their common domain. -/
def Compat (μ₁ μ₂ : Mapping) : Prop :=
  ∀ x o₁ o₂, μ₁ x = some o₁ → μ₂ x = some o₂ → o₁ = o₂

/-- `μ₁ ⋈ μ₂`: `μ₁(x)` if `x ∈ dom(μ₁)`, and `μ₂(x)` otherwise. -/
def join (μ₁ μ₂ : Mapping) : Mapping := fun x =>
  match μ₁ x with
  | some o => some o
  | none => μ₂ x

end Mapping

/-! ## Syntax of (restrictor-free) GQL -/

/-- Conditions `θ := x.k = x'.k' | ℓ(x) | θ ∨ θ | θ ∧ θ | ¬θ`. -/
inductive Cond where
  | propEq (x : Var) (k : Key) (x' : Var) (k' : Key)
  | hasLabel (l : Label) (x : Var)
  | or (θ₁ θ₂ : Cond)
  | and (θ₁ θ₂ : Cond)
  | not (θ : Cond)
  deriving DecidableEq, Repr

/-- Free variables of a condition. -/
def Cond.fv : Cond → Finset Var
  | .propEq x _ x' _ => {x, x'}
  | .hasLabel _ x => {x}
  | .or θ₁ θ₂ => θ₁.fv ∪ θ₂.fv
  | .and θ₁ θ₂ => θ₁.fv ∪ θ₂.fv
  | .not θ => θ.fv

/-- Path patterns
`π := (x) | -x-> | <-x- | π₁ π₂ | π₁ + π₂ | π^{n..m} | π⟨θ⟩`,
where the variable of node and edge patterns is optional (`Option Var`) and the upper
bound `m` of a repetition is `none` for `∞`. -/
inductive PathPattern where
  | node (x : Option Var)
  | fwd (x : Option Var)
  | bwd (x : Option Var)
  | concat (π₁ π₂ : PathPattern)
  | disj (π₁ π₂ : PathPattern)
  | rep (π : PathPattern) (n : ℕ) (m : Option ℕ)
  | filter (π : PathPattern) (θ : Cond)
  deriving DecidableEq, Repr

namespace PathPattern

/-- Free variables `fv(π)`. -/
def fv : PathPattern → Finset Var
  | .node x => match x with | some x => {x} | none => ∅
  | .fwd x => match x with | some x => {x} | none => ∅
  | .bwd x => match x with | some x => {x} | none => ∅
  | .concat π₁ π₂ => π₁.fv ∪ π₂.fv
  | .disj π₁ _ => π₁.fv
  | .rep _ _ _ => ∅
  | .filter π _ => π.fv

/-- Syntactic side conditions of path patterns: `fv(π₁) = fv(π₂)` for disjunctions,
`n ≤ m` for repetitions, and `fv(θ) ⊆ fv(π)` for filters (the semantics of `π⟨θ⟩`
being defined only in that case). -/
def WellFormed : PathPattern → Prop
  | .node _ => True
  | .fwd _ => True
  | .bwd _ => True
  | .concat π₁ π₂ => π₁.WellFormed ∧ π₂.WellFormed
  | .disj π₁ π₂ => π₁.fv = π₂.fv ∧ π₁.WellFormed ∧ π₂.WellFormed
  | .rep π n m => (∀ m', m = some m' → n ≤ m') ∧ π.WellFormed
  | .filter π θ => θ.fv ⊆ π.fv ∧ π.WellFormed

end PathPattern

/-- Attributes of query schemas: the elements `x` and `x.k` of output lists `Ω`. -/
inductive Attr where
  | var (x : Var)
  | prop (x : Var) (k : Key)
  deriving DecidableEq, Repr

/-- Selection conditions `θ := x = y | θ ∨ θ | θ ∧ θ | ¬θ` over attributes. -/
inductive SelCond where
  | eq (a b : Attr)
  | or (θ₁ θ₂ : SelCond)
  | and (θ₁ θ₂ : SelCond)
  | not (θ : SelCond)
  deriving DecidableEq, Repr

/-- Attributes mentioned in a selection condition. -/
def SelCond.attrs : SelCond → List Attr
  | .eq a b => [a, b]
  | .or θ₁ θ₂ => θ₁.attrs ++ θ₂.attrs
  | .and θ₁ θ₂ => θ₁.attrs ++ θ₂.attrs
  | .not θ => θ.attrs

/-- Restrictor-free GQL queries
`Q := R_{π_Ω} | Q ∪ Q | Q × Q | Q \ Q | π_x̄ Q | σ_θ Q`
(output patterns carry no restrictor `shortest`, `simple`, `trail`). -/
inductive Query where
  | pat (π : PathPattern) (Ω : List Attr)
  | union (Q₁ Q₂ : Query)
  | prod (Q₁ Q₂ : Query)
  | diff (Q₁ Q₂ : Query)
  | proj (xs : List Attr) (Q : Query)
  | sel (θ : SelCond) (Q : Query)
  deriving DecidableEq, Repr

namespace Query

/-- The schema `sch(Q)`, as a duplicate-free list of attributes; its order fixes the
order of the components of candidate tuples. -/
def sch : Query → List Attr
  | .pat _ Ω => Ω.dedup
  | .union Q₁ _ => Q₁.sch
  | .prod Q₁ Q₂ => Q₁.sch ++ Q₂.sch
  | .diff Q₁ _ => Q₁.sch
  | .proj xs _ => xs.dedup
  | .sel _ Q => Q.sch

/-- Well-formedness of queries: path patterns are well formed, union and difference
are applied to queries with the same schema, Cartesian product to queries with
disjoint schemas, and projection and selection only mention attributes of the schema. -/
def WellFormed : Query → Prop
  | .pat π _ => π.WellFormed
  | .union Q₁ Q₂ => Q₁.WellFormed ∧ Q₂.WellFormed ∧ ∀ a, a ∈ Q₁.sch ↔ a ∈ Q₂.sch
  | .prod Q₁ Q₂ => Q₁.WellFormed ∧ Q₂.WellFormed ∧ ∀ a, a ∈ Q₁.sch → a ∉ Q₂.sch
  | .diff Q₁ Q₂ => Q₁.WellFormed ∧ Q₂.WellFormed ∧ ∀ a, a ∈ Q₁.sch ↔ a ∈ Q₂.sch
  | .proj xs Q => Q.WellFormed ∧ ∀ a ∈ xs, a ∈ Q.sch
  | .sel θ Q => Q.WellFormed ∧ ∀ a ∈ θ.attrs, a ∈ Q.sch

end Query

/-! ## Semantics -/

/-- `⟦θ⟧^G_μ`. The atom `x.k = x'.k'` holds when both property values are defined
and equal; `ℓ(x)` holds when `ℓ` is a label of `μ(x)`. -/
def Cond.eval (G : Graph) (μ : Mapping) : Cond → Prop
  | .propEq x k x' k' => ∃ o o' v, μ x = some o ∧ μ x' = some o' ∧
      G.propOf o k = some v ∧ G.propOf o' k' = some v
  | .hasLabel l x => ∃ o, μ x = some o ∧ (o, l) ∈ G.labels
  | .or θ₁ θ₂ => θ₁.eval G μ ∨ θ₂.eval G μ
  | .and θ₁ θ₂ => θ₁.eval G μ ∧ θ₂.eval G μ
  | .not θ => ¬ θ.eval G μ

/-- The paths of `⟦π⟧^G_k`, given the set `S = ⟦π⟧^G`:
for `k = 0` the single-node paths `(n)`, `n ∈ N^G`; for `k > 0` the concatenations
`p₁ ⋯ p_k` with each `(pᵢ, μᵢ) ∈ S`. -/
def powPaths (G : Graph) (S : Set (Path × Mapping)) : ℕ → Set Path
  | 0 => {p | ∃ n ∈ G.nodes, p = ⟨n, []⟩}
  | k + 1 => {p | ∃ ps : List Path, ps.length = k + 1 ∧
      (∀ q ∈ ps, ∃ μ, (q, μ) ∈ S) ∧ Path.concatAll ps = some p}

/-- The semantics `⟦π⟧^G` of path patterns (Figure 2), a set of pairs `(p, μ)`. -/
def PathPattern.sem (G : Graph) : PathPattern → Set (Path × Mapping)
  | .node x => {r | ∃ n ∈ G.nodes, r = (⟨n, []⟩, Mapping.bind x (.node n))}
  | .fwd x => {r | ∃ e s t, (e, s, t) ∈ G.edges ∧
      r = (⟨s, [(e, t)]⟩, Mapping.bind x (.edge e))}
  | .bwd x => {r | ∃ e s t, (e, s, t) ∈ G.edges ∧
      r = (⟨t, [(e, s)]⟩, Mapping.bind x (.edge e))}
  | .concat π₁ π₂ => {r | ∃ p₁ μ₁ p₂ μ₂, (p₁, μ₁) ∈ π₁.sem G ∧ (p₂, μ₂) ∈ π₂.sem G ∧
      p₁.tgt = p₂.src ∧ Mapping.Compat μ₁ μ₂ ∧ r = (p₁.append p₂, Mapping.join μ₁ μ₂)}
  | .disj π₁ π₂ => π₁.sem G ∪ π₂.sem G
  | .rep π n m => {r | ∃ i, n ≤ i ∧ (∀ m', m = some m' → i ≤ m') ∧
      r.1 ∈ powPaths G (π.sem G) i ∧ r.2 = Mapping.empty}
  | .filter π θ => {r | r ∈ π.sem G ∧ θ.eval G r.2}

/-- Named tuples: partial maps from attributes to values (the domain is the schema). -/
abbrev Tuple := Attr → Option Value

/-- `μ` is compatible with `Ω`: defined on every `x ∈ Ω`, and for every `x.k ∈ Ω`
defined on `x` with `prop(μ(x), k)` defined. -/
def Compatible (G : Graph) (μ : Mapping) (Ω : List Attr) : Prop :=
  ∀ a ∈ Ω, match a with
    | .var x => ∃ o, μ x = some o
    | .prop x k => ∃ o v, μ x = some o ∧ G.propOf o k = some v

/-- The projection `μ_Ω` of `μ` on `Ω`. -/
def projectOmega (G : Graph) (μ : Mapping) (Ω : List Attr) : Tuple := fun a =>
  if a ∈ Ω then
    match a with
    | .var x => (μ x).map Obj.toValue
    | .prop x k => (μ x).bind (fun o => (G.propOf o k).map Value.data)
  else none

/-- Truth of a selection condition on a tuple. -/
def SelCond.eval (t : Tuple) : SelCond → Prop
  | .eq a b => t a = t b
  | .or θ₁ θ₂ => θ₁.eval t ∨ θ₂.eval t
  | .and θ₁ θ₂ => θ₁.eval t ∧ θ₂.eval t
  | .not θ => ¬ θ.eval t

/-- The semantics `⟦Q⟧^G` of a query: `⟦π_Ω⟧^G = {μ_Ω | (p, μ) ∈ ⟦π⟧^G, μ compatible
with Ω}` for output patterns, and the standard named relational algebra otherwise. -/
def Query.eval (G : Graph) : Query → Set Tuple
  | .pat π Ω => {t | ∃ p μ, (p, μ) ∈ π.sem G ∧ Compatible G μ Ω ∧ t = projectOmega G μ Ω}
  | .union Q₁ Q₂ => Q₁.eval G ∪ Q₂.eval G
  | .prod Q₁ Q₂ => {t | ∃ t₁ ∈ Q₁.eval G, ∃ t₂ ∈ Q₂.eval G,
      t = fun a => match t₁ a with
        | some v => some v
        | none => t₂ a}
  | .diff Q₁ Q₂ => Q₁.eval G \ Q₂.eval G
  | .proj xs Q => {t | ∃ t' ∈ Q.eval G, t = fun a => if a ∈ xs then t' a else none}
  | .sel θ Q => {t | t ∈ Q.eval G ∧ θ.eval t}

/-- The named tuple whose components, listed in the order of `sch`, are `vals`. -/
def tupleOf (sch : List Attr) (vals : List Value) : Tuple := fun a =>
  (sch.zip vals).lookup a

/-! ## The decision problems -/

/-- The fixed part of the input: a well-formed restrictor-free GQL query. -/
structure Param where
  query : Query
  wellFormed : query.WellFormed

/-- The measured part of the input: a property graph and a candidate tuple, whose
components are listed in the order of `sch(Q)`. -/
structure Instance where
  graph : Graph
  tuple : List Value
  deriving DecidableEq, Repr

/-- Length of the binary representation of a natural number. -/
def bits (n : ℕ) : ℕ := Nat.log2 n + 1

/-- Encoding size of a graph object (one tag bit plus the identifier). -/
def Obj.size : Obj → ℕ
  | .node n => 1 + bits n
  | .edge e => 1 + bits e

/-- Encoding size of a value (two tag bits plus the identifier or property value). -/
def Value.size : Value → ℕ
  | .node n => 2 + bits n
  | .edge e => 2 + bits e
  | .data v => 2 + bits v

/-- Size of an instance: total binary length of all the numbers in the lists describing
the graph and the candidate tuple, plus one per list entry. -/
def size (I : Instance) : ℕ :=
  (I.graph.nodes.map (fun n => 1 + bits n)).sum +
  (I.graph.edges.map (fun r => 1 + bits r.1 + bits r.2.1 + bits r.2.2)).sum +
  (I.graph.props.map (fun r => 1 + r.1.size + bits r.2.1 + bits r.2.2)).sum +
  (I.graph.labels.map (fun r => 1 + r.1.size + bits r.2)).sum +
  (I.tuple.map (fun v => 1 + v.size)).sum

/-- Yes-instances of the evaluation problem for the fixed query `Q`: the input lists
describe a property graph `G`, the candidate tuple has one component per attribute of
`sch(Q)`, and the tuple belongs to `⟦Q⟧^G`. -/
def IsYes (P : Param) (I : Instance) : Prop :=
  I.graph.WellFormed ∧
  I.tuple.length = P.query.sch.length ∧
  tupleOf P.query.sch I.tuple ∈ P.query.eval I.graph

end Problem
