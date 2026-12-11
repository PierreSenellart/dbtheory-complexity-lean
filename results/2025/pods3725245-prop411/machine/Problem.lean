import Mathlib

/-!
# The problems `RES_set(L)` for reduced languages `L` admitting a gadget

Formalization of the family of decision problems of Proposition 4.11 of
"Resilience for Regular Path Queries: Towards a Complexity Classification"
(Amarilli, Gatterbauer, Makhija, Monet, Muñoz):
for a fixed language `L` over a finite alphabet, which is reduced (infix-free) and
admits a gadget (Definition 4.9), the problem `RES_set(L)` asks, given a graph
database `D` and `k ∈ ℕ`, whether `RES_set(Q_L, D) ≤ k`.
-/

namespace Problem

/-! ## Words and languages -/

/-- `α` is a strict infix of `β`: `β = δ α γ` with `δ γ ≠ ε` (Section 2). -/
def IsStrictInfix {σ : Type} (α β : List σ) : Prop :=
  ∃ δ γ : List σ, β = δ ++ α ++ γ ∧ δ ++ γ ≠ []

/-- A language is reduced (infix-free) if `L = reduce(L)`, where
`reduce(L) = {α ∈ L | no strict infix of α is in L}` (Section 2). -/
def IsReduced {σ : Type} (L : Set (List σ)) : Prop :=
  ∀ β ∈ L, ∀ α, IsStrictInfix α β → α ∉ L

/-! ## Graph databases, walks, RPQs

A fact `v -a-> v'` is the triple `(v, a, v')`: `v` is its tail, `a` its label, `v'` its head.
A database is a set of facts. -/

/-- A walk in the database `D`: a (possibly empty) sequence of facts of `D` in which
the head of each fact is the tail of the next one. -/
def IsWalk {β γ : Type} (D : Set (β × γ × β)) (w : List (β × γ × β)) : Prop :=
  (∀ e ∈ w, e ∈ D) ∧ ∀ (i : ℕ) (h : i + 1 < w.length), (w[i]'(by omega)).2.2 = (w[i + 1]).1

/-- The word labelling a walk. -/
def walkLabel {β γ : Type} (w : List (β × γ × β)) : List γ :=
  w.map (fun e => e.2.1)

/-- The Boolean RPQ `Q_L`: `D ⊨ Q_L` iff `D` contains an `L`-walk. -/
def Satisfies {β γ : Type} (L : Set (List γ)) (D : Set (β × γ × β)) : Prop :=
  ∃ w, IsWalk D w ∧ walkLabel w ∈ L

/-! ## Hypergraphs and condensation (Section 4.3) -/

/-- A hypergraph `(V, E)` with node set `V` and set of hyperedges `E`. -/
structure Hypergraph (α : Type) where
  V : Set α
  E : Set (Set α)

/-- `E(v) = {e ∈ E | v ∈ e}`. -/
def Hypergraph.incident {α : Type} (H : Hypergraph α) (v : α) : Set (Set α) :=
  {e | e ∈ H.E ∧ v ∈ e}

/-- One application of a condensation rule.
* Edge-domination: if `e, e' ∈ E`, `e ≠ e'`, `e ⊆ e'`, remove `e'`.
* Node-domination: if `v, v' ∈ V`, `v ≠ v'`, `E(v) ⊆ E(v')`, remove `v`, giving
  `(V \ {v}, {e \ {v} | e ∈ E})`. -/
inductive CondenseStep {α : Type} : Hypergraph α → Hypergraph α → Prop
  | edgeDom (H : Hypergraph α) (e e' : Set α) :
      e ∈ H.E → e' ∈ H.E → e ≠ e' → e ⊆ e' →
      CondenseStep H ⟨H.V, H.E \ {e'}⟩
  | nodeDom (H : Hypergraph α) (v v' : α) :
      v ∈ H.V → v' ∈ H.V → v ≠ v' → H.incident v ⊆ H.incident v' →
      CondenseStep H ⟨H.V \ {v}, (fun e => e \ {v}) '' H.E⟩

/-- `H'` is a condensed hypergraph of `H`: obtained by some (possibly empty) sequence of
condensation rules. -/
def IsCondensationOf {α : Type} (H' H : Hypergraph α) : Prop :=
  Relation.ReflTransGen CondenseStep H H'

/-- `H` is an odd path from `u` to `v`: there is a sequence `u = w₁, …, w_{2k} = v` of
pairwise distinct nodes with `E = {{wᵢ, wᵢ₊₁} | 1 ≤ i < 2k}` (so all hyperedges have
size 2). -/
def IsOddPath {α : Type} (H : Hypergraph α) (u v : α) : Prop :=
  u ∈ H.V ∧ v ∈ H.V ∧
  ∃ w : List α, w.Nodup ∧ Even w.length ∧ w.head? = some u ∧ w.getLast? = some v ∧
    (∀ x ∈ w, x ∈ H.V) ∧
    H.E = {e | ∃ (i : ℕ) (h : i + 1 < w.length), e = {w[i]'(by omega), w[i + 1]}}

/-- The hypergraph of matches `H_{L,D}` (Definition 4.7): its nodes are the facts of `D`,
its hyperedges are the matches of `L` on `D`, i.e., the sets of facts of `L`-walks. -/
def matchHypergraph {β γ : Type} (L : Set (List γ)) (D : Set (β × γ × β)) :
    Hypergraph (β × γ × β) where
  V := D
  E := {m | ∃ w, IsWalk D w ∧ walkLabel w ∈ L ∧ m = {e | e ∈ w}}

/-! ## Pre-gadgets and gadgets (Definitions 4.3 and 4.9) -/

/-- A pre-gadget `Γ = (D, t_in, t_out, a)` over the alphabet `Fin n` (Definition 4.3): a finite
database `D` with domain elements in `ℕ`, the in-element `t_in`, the out-element `t_out`,
and a label `a`. The conditions of Definition 4.3 are `PreGadget.Valid`. -/
structure PreGadget (n : ℕ) where
  D : Finset (ℕ × Fin n × ℕ)
  tIn : ℕ
  tOut : ℕ
  a : Fin n

/-- The conditions of Definition 4.3: `t_in ≠ t_out`, and neither `t_in` nor `t_out` is the
head of a fact of `D`. -/
def PreGadget.Valid {n : ℕ} (Γ : PreGadget n) : Prop :=
  Γ.tIn ≠ Γ.tOut ∧ ∀ f ∈ Γ.D, f.2.2 ≠ Γ.tIn ∧ f.2.2 ≠ Γ.tOut

/-- Domain of the completion: the original elements `inl x`, and two fresh distinct
elements `s_in = inr false` and `s_out = inr true`. -/
abbrev CDom := ℕ ⊕ Bool

/-- The fact `F_in = s_in -a-> t_in` of the completion. -/
def PreGadget.fIn {n : ℕ} (Γ : PreGadget n) : CDom × Fin n × CDom :=
  (Sum.inr false, Γ.a, Sum.inl Γ.tIn)

/-- The fact `F_out = s_out -a-> t_out` of the completion. -/
def PreGadget.fOut {n : ℕ} (Γ : PreGadget n) : CDom × Fin n × CDom :=
  (Sum.inr true, Γ.a, Sum.inl Γ.tOut)

/-- The completion `D'` of `Γ`: `D` together with `F_in` and `F_out`. -/
def PreGadget.completion {n : ℕ} (Γ : PreGadget n) : Set (CDom × Fin n × CDom) :=
  {f | ∃ g ∈ Γ.D, f = (Sum.inl g.1, g.2.1, Sum.inl g.2.2)} ∪ {Γ.fIn, Γ.fOut}

/-- A gadget for `L` (Definition 4.9): a pre-gadget such that some condensation of the
hypergraph of matches `H_{L,D'}` of `L` on the completion `D'` is an odd path from `F_in`
to `F_out`. -/
def IsGadget {n : ℕ} (L : Set (List (Fin n))) (Γ : PreGadget n) : Prop :=
  Γ.Valid ∧ ∃ H', IsCondensationOf H' (matchHypergraph L Γ.completion) ∧
    IsOddPath H' Γ.fIn Γ.fOut

/-! ## The problem family -/

/-- The fixed part: a finite alphabet `Σ = Fin n` and a language `L ⊆ Σ*` that is reduced
and admits a gadget. -/
structure Param where
  n : ℕ
  L : Set (List (Fin n))
  reduced : IsReduced L
  hasGadget : ∃ Γ : PreGadget n, IsGadget L Γ

/-- The input of `RES_set(L)`: a database `D` (a finite set of facts `(v, a, v')`, with
domain elements and letters encoded as natural numbers) and the bound `k`. -/
structure Instance where
  facts : Finset (ℕ × ℕ × ℕ)
  k : ℕ

/-- Length of the binary representation of a natural number (`0` is written `0`). -/
def bitLength (m : ℕ) : ℕ := max (Nat.size m) 1

/-- Size of an instance: the binary lengths of all numbers in the list of facts, plus the
binary length of `k`. -/
def size (I : Instance) : ℕ :=
  (∑ f ∈ I.facts, (bitLength f.1 + bitLength f.2.1 + bitLength f.2.2)) + bitLength I.k

/-- Yes-instances of `RES_set(L)`: every label of the database is a letter of `Σ = Fin n`,
and `RES_set(Q_L, D) ≤ k`, i.e., some contingency set `D' ⊆ D` with `|D'| ≤ k` exists
(`D \ D' ⊭ Q_L`). -/
def IsYes (P : Param) (I : Instance) : Prop :=
  (∀ f ∈ I.facts, f.2.1 < P.n) ∧
  ∃ C ⊆ I.facts, C.card ≤ I.k ∧
    ¬ Satisfies ((List.map Fin.val) '' P.L) (↑(I.facts \ C) : Set (ℕ × ℕ × ℕ))

end Problem
