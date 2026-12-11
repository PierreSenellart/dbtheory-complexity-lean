import Mathlib

/-!
# The evaluation problem for PGQext (data complexity)

Rotschield & Peterfreund, "On the Expressiveness of Languages for Querying Property Graphs
in Relational Databases", Corollary 6.4.  For a fixed PGQext query `Q` over a schema `S`,
the problem asks, given a database `D` over `S` and a candidate tuple `ā`, whether
`ā ∈ ⟦Q⟧_D` (Section 2.4, "Query Evaluation Problem").

Domain elements (the set `C`), labels, keys, property values and relation names are natural
numbers; variables (`Vars`) are natural numbers.  Node and edge identifiers are tuples of
domain elements (lists of naturals): of length 1 for `pgView`, of length `k ≥ 1` for
`pgViewext`.
-/

namespace Problem

/-! ## Syntax (Figures 1 and 3) -/

/-- Conditions of patterns (Figure 1):
`θ := x.k = x'.k' | ℓ(x) | θ ∨ θ' | θ ∧ θ' | ¬θ`. -/
inductive Cond where
  /-- `x.k = x'.k'` -/
  | propEq (x k x' k' : ℕ)
  /-- `ℓ(x)` -/
  | label (l x : ℕ)
  | or (θ θ' : Cond)
  | and (θ θ' : Cond)
  | not (θ : Cond)

/-- Patterns (Figure 1). The variable of a node or edge pattern is optional (`none` stands for
an anonymous node/edge). `rep ψ n m` is `ψ^{n..m}`, with `m = none` standing for `∞`. -/
inductive Pattern where
  /-- `(x)` -/
  | node (x : Option ℕ)
  /-- forward edge `-x->` -/
  | fwd (x : Option ℕ)
  /-- backward edge `<-x-` -/
  | bwd (x : Option ℕ)
  /-- concatenation `ψ₁ ψ₂` -/
  | concat (ψ₁ ψ₂ : Pattern)
  /-- repetition `ψ^{n..m}` (`m = none` is `∞`) -/
  | rep (ψ : Pattern) (n : ℕ) (m : Option ℕ)
  /-- filtering `ψ⟨θ⟩` -/
  | filter (ψ : Pattern) (θ : Cond)
  /-- disjunction `ψ₁ + ψ₂` -/
  | alt (ψ₁ ψ₂ : Pattern)

/-- Elements `ω` of an output specification `Ω` (Figure 1): a variable `x` or `x.k`. -/
inductive OutItem where
  | var (x : ℕ)
  | prop (x k : ℕ)
  deriving DecidableEq

/-- Selection conditions of the relational layer (Figure 3):
`θ := $i₁ = $i₂ | ¬θ | θ ∨ θ | θ ∧ θ`. -/
inductive SelCond where
  | eq (i i' : ℕ)
  | not (θ : SelCond)
  | or (θ θ' : SelCond)
  | and (θ θ' : SelCond)

/-- Which graph-view constructor a pattern-matching query uses: `pgView` (`ψ_Ω(Q̄)`, PGQrw,
unary identifiers; this also covers `ψ_Ω(R̄)` of PGQro) or `pgViewext` (`ψ^ext_Ω(Q̄)`). -/
inductive ViewKind where
  | unary
  | ext

/-- PGQext queries (Figure 3, all three parts):
`Q := ψ_Ω(R̄) | R | π_{$i₁,…,$i_k}(Q) | σ_θ(Q) | Q × Q' | Q ∪ Q' | Q − Q' | c | ψ_Ω(Q̄) | ψ^ext_Ω(Q̄)`.
Relation names are indices into the schema. -/
inductive Query where
  | rel (r : ℕ)
  | proj (is : List ℕ) (q : Query)
  | sel (θ : SelCond) (q : Query)
  | prod (q q' : Query)
  | union (q q' : Query)
  | diff (q q' : Query)
  | const (c : ℕ)
  /-- `ψ_Ω(Q₁,…,Q₆)` (kind `unary`) or `ψ^ext_Ω(Q₁,…,Q₆)` (kind `ext`). -/
  | pm (kind : ViewKind) (ψ : Pattern) (Ω : List OutItem) (q₁ q₂ q₃ q₄ q₅ q₆ : Query)

/-! ## Well-formedness of the fixed part -/

/-- Free variables of a pattern (Figure 1). -/
def Pattern.fv : Pattern → Finset ℕ
  | .node x => match x with | some v => {v} | none => ∅
  | .fwd x => match x with | some v => {v} | none => ∅
  | .bwd x => match x with | some v => {v} | none => ∅
  | .concat a b => a.fv ∪ b.fv
  | .rep _ _ _ => ∅
  | .filter ψ _ => ψ.fv
  | .alt a _ => a.fv

/-- Syntactic side conditions of Figure 1: `ψ₁ + ψ₂` requires `fv ψ₁ = fv ψ₂`, and
`ψ^{n..m}` requires `n ≤ m`. -/
def Pattern.WF : Pattern → Prop
  | .node _ => True
  | .fwd _ => True
  | .bwd _ => True
  | .concat a b => a.WF ∧ b.WF
  | .rep ψ n m => ψ.WF ∧ ∀ m', m = some m' → n ≤ m'
  | .filter ψ _ => ψ.WF
  | .alt a b => a.WF ∧ b.WF ∧ a.fv = b.fv

/-- Number of columns contributed by an output item when identifiers are `k`-tuples. -/
def OutItem.width (k : ℕ) : OutItem → ℕ
  | .var _ => k
  | .prop _ _ => 1

/-- `q.HasArity S n`: the query `q` is well formed over the schema `S` (the list of the
arities of the relation names `0, 1, …`) and has arity `n`. Union and difference require
equal arities; the six subqueries of a pattern-matching query have the arities of the schema
of Definition 3.1 (`k = 1`) resp. Definition 5.1 (`k ≥ 1`); `ψ` satisfies the side conditions
of Figure 1 and the items of `Ω` are pairwise distinct. -/
def Query.HasArity (S : List ℕ) : Query → ℕ → Prop
  | .rel r, n => S[r]? = some n
  | .proj is q, n => (∃ n', q.HasArity S n') ∧ n = is.length
  | .sel _ q, n => q.HasArity S n
  | .prod q q', n => ∃ a b, q.HasArity S a ∧ q'.HasArity S b ∧ n = a + b
  | .union q q', n => q.HasArity S n ∧ q'.HasArity S n
  | .diff q q', n => q.HasArity S n ∧ q'.HasArity S n
  | .const _, n => n = 1
  | .pm kind ψ Ω q₁ q₂ q₃ q₄ q₅ q₆, n =>
      ∃ k, 1 ≤ k ∧ (kind = .unary → k = 1) ∧
        q₁.HasArity S k ∧ q₂.HasArity S k ∧ q₃.HasArity S (2 * k) ∧ q₄.HasArity S (2 * k) ∧
        q₅.HasArity S (k + 1) ∧ q₆.HasArity S (k + 2) ∧
        ψ.WF ∧ Ω.Nodup ∧ n = (Ω.map (OutItem.width k)).sum

/-- A query together with the schema it is over (unrestricted data). -/
structure RawParam where
  /-- `schema[r]` is the arity of relation name `r`. -/
  schema : List ℕ
  query : Query

/-- The schema has positive arities and the query is a well-formed query over it. -/
def RawParam.WellFormed (p : RawParam) : Prop :=
  (∀ a ∈ p.schema, 1 ≤ a) ∧ ∃ n, p.query.HasArity p.schema n

/-- The fixed part: a well-formed PGQext query over a schema. -/
def Param : Type := {p : RawParam // p.WellFormed}

/-! ## Property graph views (Definitions 3.1, 3.2, 5.1–5.3) -/

/-- Six relations `(R₁,…,R₆)` (sets of tuples), the candidate input of `pgView`. -/
structure View where
  N : Set (List ℕ)
  E : Set (List ℕ)
  src : Set (List ℕ)
  tgt : Set (List ℕ)
  lab : Set (List ℕ)
  prop : Set (List ℕ)

/-- `R` encodes a function `X → Y`: `R ⊆ X × Y` and every `x ∈ X` has exactly one `y ∈ Y`
with `(x, y) ∈ R`. -/
def EncodesFun (X Y R : Set (List ℕ)) : Prop :=
  (∀ t ∈ R, ∃ x ∈ X, ∃ y ∈ Y, t = x ++ y) ∧ ∀ x ∈ X, ∃! y, y ∈ Y ∧ x ++ y ∈ R

/-- The `k`-ary property graph view conditions (Definition 5.1; Definition 3.1 for `k = 1`). -/
def View.Valid (k : ℕ) (G : View) : Prop :=
  -- arities `k, k, 2k, 2k, k+1, k+2`
  (∀ t ∈ G.N, t.length = k) ∧ (∀ t ∈ G.E, t.length = k) ∧
  (∀ t ∈ G.src, t.length = 2 * k) ∧ (∀ t ∈ G.tgt, t.length = 2 * k) ∧
  (∀ t ∈ G.lab, t.length = k + 1) ∧ (∀ t ∈ G.prop, t.length = k + 2) ∧
  -- (1) node and edge identifiers are disjoint
  Disjoint G.N G.E ∧
  -- (2) source and target encode functions `R₂ → R₁`
  EncodesFun G.E G.N G.src ∧ EncodesFun G.E G.N G.tgt ∧
  -- (3) `R₅ ⊆ (R₁ ∪ R₂) × C`
  (∀ t ∈ G.lab, ∃ x ∈ G.N ∪ G.E, ∃ c, t = x ++ [c]) ∧
  -- (4) `R₆` encodes a partial function `(R₁ ∪ R₂) × C ⇀ C`
  (∀ t ∈ G.prop, ∃ x ∈ G.N ∪ G.E, ∃ c v, t = x ++ [c, v]) ∧
  (∀ x c v v', x ++ [c, v] ∈ G.prop → x ++ [c, v'] ∈ G.prop → v = v')

/-- The domain of `pgView = pgView^{=1}` resp. of `pgViewext = ⋃_{k ≥ 1} pgView^{=k}`. -/
def ViewKind.Defined : ViewKind → View → Prop
  | .unary, G => G.Valid 1
  | .ext, G => ∃ k, 1 ≤ k ∧ G.Valid k

/-- `src(e) = n` in the property graph `pgView(R₁,…,R₆)`. -/
def View.Src (G : View) (e n : List ℕ) : Prop := e ∈ G.E ∧ n ∈ G.N ∧ e ++ n ∈ G.src

/-- `tgt(e) = n` in the property graph `pgView(R₁,…,R₆)`. -/
def View.Tgt (G : View) (e n : List ℕ) : Prop := e ∈ G.E ∧ n ∈ G.N ∧ e ++ n ∈ G.tgt

/-- `ℓ ∈ lab(x)`. -/
def View.Lab (G : View) (x : List ℕ) (l : ℕ) : Prop := x ++ [l] ∈ G.lab

/-- `prop(x, k) = v`. -/
def View.Prop (G : View) (x : List ℕ) (k v : ℕ) : Prop := x ++ [k, v] ∈ G.prop

/-! ## Pattern matching semantics (Figure 2) -/

/-- Variable mappings: partial maps from variables to node/edge identifiers. -/
abbrev Assignment := ℕ → Option (List ℕ)

/-- The empty mapping `μ_∅`. -/
def Assignment.empty : Assignment := fun _ => none

/-- `{x ↦ a}` for a named element, `μ_∅` for an anonymous one. -/
def Assignment.bindOpt : Option ℕ → List ℕ → Assignment
  | none, _ => Assignment.empty
  | some x, a => fun y => if y = x then some a else none

/-- `μ₁ ∼ μ₂`: the mappings agree on their common variables. -/
def Assignment.Compatible (μ₁ μ₂ : Assignment) : Prop :=
  ∀ x a b, μ₁ x = some a → μ₂ x = some b → a = b

/-- `μ₁ ⋈ μ₂`. -/
def Assignment.join (μ₁ μ₂ : Assignment) : Assignment := fun x =>
  match μ₁ x with
  | some a => some a
  | none => μ₂ x

/-- `μ ⊨ θ` (Section 2.3.1). -/
def Cond.Sat (G : View) (μ : Assignment) : Cond → Prop
  | .propEq x k x' k' => ∃ a a' v, μ x = some a ∧ μ x' = some a' ∧ G.Prop a k v ∧ G.Prop a' k' v
  | .label l x => ∃ a, μ x = some a ∧ G.Lab a l
  | .or θ θ' => θ.Sat G μ ∨ θ'.Sat G μ
  | .and θ θ' => θ.Sat G μ ∧ θ'.Sat G μ
  | .not θ => ¬ θ.Sat G μ

/-- `Chain S i s t`: there are `i + 1` triples `(s₁,t₁,μ₁),…,(s_{i+1},t_{i+1},μ_{i+1}) ∈ S` with
`s₁ = s`, `t_j = s_{j+1}` and `t_{i+1} = t`. -/
def Chain (S : Set (List ℕ × List ℕ × Assignment)) : ℕ → List ℕ → List ℕ → Prop
  | 0, s, t => ∃ μ, (s, t, μ) ∈ S
  | i + 1, s, t => ∃ u μ, (s, u, μ) ∈ S ∧ Chain S i u t

/-- `⟦ψ⟧^i_G` as in Figure 2. -/
def power (N : Set (List ℕ)) (S : Set (List ℕ × List ℕ × Assignment)) :
    ℕ → Set (List ℕ × List ℕ × Assignment)
  | 0 => {r | ∃ n ∈ N, r = (n, n, Assignment.empty)}
  | i + 1 => {r | ∃ s t, Chain S i s t ∧ r = (s, t, Assignment.empty)}

/-- `⟦ψ⟧_G`: the set of triples `(s, t, μ)` (Figure 2). -/
def Pattern.sem (G : View) : Pattern → Set (List ℕ × List ℕ × Assignment)
  | .node x => {r | ∃ n ∈ G.N, r = (n, n, Assignment.bindOpt x n)}
  | .fwd x => {r | ∃ e n₁ n₂, e ∈ G.E ∧ G.Src e n₁ ∧ G.Tgt e n₂ ∧
      r = (n₁, n₂, Assignment.bindOpt x e)}
  | .bwd x => {r | ∃ e n₁ n₂, e ∈ G.E ∧ G.Src e n₁ ∧ G.Tgt e n₂ ∧
      r = (n₂, n₁, Assignment.bindOpt x e)}
  | .alt a b => a.sem G ∪ b.sem G
  | .concat a b => {r | ∃ s₁ n t₂ μ₁ μ₂, (s₁, n, μ₁) ∈ a.sem G ∧ (n, t₂, μ₂) ∈ b.sem G ∧
      Assignment.Compatible μ₁ μ₂ ∧ r = (s₁, t₂, Assignment.join μ₁ μ₂)}
  | .filter ψ θ => {r | r ∈ ψ.sem G ∧ θ.Sat G r.2.2}
  | .rep ψ n m => {r | ∃ i, n ≤ i ∧ (∀ m', m = some m' → i ≤ m') ∧ r ∈ power G.N (ψ.sem G) i}

/-- `μ_Ω(ω) = l`: the columns contributed by `ω` (a variable contributes its identifier, which
is a tuple; `x.k` contributes the single value `prop(μ(x), k)`, which must be defined). -/
def OutItem.Val (G : View) (μ : Assignment) : OutItem → List ℕ → Prop
  | .var x, l => μ x = some l
  | .prop x k, l => ∃ a v, μ x = some a ∧ G.Prop a k v ∧ l = [v]

/-- `⟦ψ_Ω⟧_G` (Figure 2), each output tuple being the concatenation of the `μ_Ω(ωᵢ)`. -/
def outSem (G : View) (ψ : Pattern) (Ω : List OutItem) : Set (List ℕ) :=
  {u | ∃ s t μ, (s, t, μ) ∈ ψ.sem G ∧
    ∃ vs : List (List ℕ), List.Forall₂ (OutItem.Val G μ) Ω vs ∧ u = vs.flatten}

/-! ## Query semantics (Figure 4) -/

/-- A database: `D[r]` is the relation `r^D`. -/
abbrev Database := List (Finset (List ℕ))

/-- The active domain `adom(D)`. -/
def Database.adom (D : Database) : Set ℕ :=
  {c | ∃ R ∈ D, ∃ t ∈ R, c ∈ t}

/-- `t ⊨ θ` for selection conditions: `t ⊨ $i = $i'` iff `1 ≤ i, i' ≤ |t|` and `tᵢ = t_{i'}`. -/
def SelCond.Sat (t : List ℕ) : SelCond → Prop
  | .eq i i' => 1 ≤ i ∧ 1 ≤ i' ∧ ∃ v, t[i - 1]? = some v ∧ t[i' - 1]? = some v
  | .not θ => ¬ θ.Sat t
  | .or θ θ' => θ.Sat t ∨ θ'.Sat t
  | .and θ θ' => θ.Sat t ∧ θ'.Sat t

/-- `q.Denotes D R`: `⟦q⟧_D` is defined and equals `R` (Figure 4). The semantics is partial:
`pgView`/`pgViewext` is only defined on inputs satisfying the view conditions, and `⟦c⟧_D` is
only defined when `c ∈ adom(D)`. -/
def Query.Denotes (D : Database) : Query → Set (List ℕ) → Prop
  | .rel r, R => R = {t | t ∈ D.getD r ∅}
  | .proj is q, R => ∃ R', q.Denotes D R' ∧
      R = {u | ∃ t ∈ R', List.Forall₂ (fun i v => 1 ≤ i ∧ t[i - 1]? = some v) is u}
  | .sel θ q, R => ∃ R', q.Denotes D R' ∧ R = {t | t ∈ R' ∧ θ.Sat t}
  | .prod q q', R => ∃ R₁ R₂, q.Denotes D R₁ ∧ q'.Denotes D R₂ ∧
      R = {t | ∃ a ∈ R₁, ∃ b ∈ R₂, t = a ++ b}
  | .union q q', R => ∃ R₁ R₂, q.Denotes D R₁ ∧ q'.Denotes D R₂ ∧ R = R₁ ∪ R₂
  | .diff q q', R => ∃ R₁ R₂, q.Denotes D R₁ ∧ q'.Denotes D R₂ ∧ R = R₁ \ R₂
  | .const c, R => c ∈ D.adom ∧ R = {[c]}
  | .pm kind ψ Ω q₁ q₂ q₃ q₄ q₅ q₆, R => ∃ R₁ R₂ R₃ R₄ R₅ R₆,
      q₁.Denotes D R₁ ∧ q₂.Denotes D R₂ ∧ q₃.Denotes D R₃ ∧ q₄.Denotes D R₄ ∧
      q₅.Denotes D R₅ ∧ q₆.Denotes D R₆ ∧
      kind.Defined ⟨R₁, R₂, R₃, R₄, R₅, R₆⟩ ∧ R = outSem ⟨R₁, R₂, R₃, R₄, R₅, R₆⟩ ψ Ω

/-! ## The decision problem -/

/-- The measured part: a database (one finite relation per relation name of the schema, in
order) and a candidate tuple `ā`. -/
structure Instance where
  db : List (Finset (List ℕ))
  tuple : List ℕ

/-- Length of the binary representation of `n` (`1` for `n = 0`). -/
def bitLength (n : ℕ) : ℕ := Nat.log2 n + 1

/-- Size of a tuple: one unit for the tuple plus the binary length of each entry. -/
def tupleSize (t : List ℕ) : ℕ := 1 + (t.map bitLength).sum

/-- Size of an instance: for each relation, one unit plus the sizes of its tuples; plus the
size of the candidate tuple. -/
def size (x : Instance) : ℕ :=
  (x.db.map fun R => 1 + ∑ t ∈ R, tupleSize t).sum + tupleSize x.tuple

/-- The database is a database over the schema: it has one relation per relation name and
every tuple of relation `r` has length `arity(r)`. -/
def Conforms (S : List ℕ) (D : Database) : Prop :=
  List.Forall₂ (fun (R : Finset (List ℕ)) a => ∀ t ∈ R, t.length = a) D S

/-- Yes-instances for the fixed query `Q` over schema `S`: `D` is a database over `S`, and
`ā ∈ ⟦Q⟧_D` (with `⟦Q⟧_D` defined). -/
def IsYes (p : Param) (x : Instance) : Prop :=
  Conforms p.1.schema x.db ∧ ∃ R, p.1.query.Denotes x.db R ∧ x.tuple ∈ R

end Problem
