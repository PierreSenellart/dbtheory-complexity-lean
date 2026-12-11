import Spec
import DescriptiveComplexity.Problems.CliqueFamily
import DescriptiveComplexity.OrderWalk

/-!
# The hardness interpretation

The reduction of the proof of Theorem 4.4, written as an ordered first-order
interpretation. The paper writes the non-hierarchical query as
`Q() :- R(A, X), S(A, B, Y), T(B, Z), P₁(D₁), …, Pₙ(Dₙ)` and builds, from a graph, the
instance in which every variable other than `A` and `B` is mapped to a fixed vertex `a`
(here: the minimum of the linear order), the `S`- and `Pᵢ`-facts of the tuples `w ∈ Γ`
whose `(A, B)`-values form an "edge" are in `D`, and the `R`- and `T`-facts of all tuples
`w ∈ Γ` are in `Dr`.

The source problem here is Clique (in the library's catalog) rather than BCBS (which is
not). The bipartite graph fed into the paper's construction is the vertex/arc incidence
graph of the input graph: `A` ranges over the vertices, `B` over the arcs `(u, v)`
(`u ≠ v`, `u ~ v`), and the pair `(x, (u, v))` is an "edge" when `x ∈ {u, v}`.
-/

noncomputable section

namespace ProofHard

open FirstOrder Language Structure Spec
open DescriptiveComplexity (minF realize_minF MGAdj MGMarked FOInterpretation)

/-- The two variables `A`, `B` and the three atoms `R`, `T`, `S` witnessing that `Q` is not
hierarchical: `A ∈ R`, `B ∉ R`, `B ∈ T`, `A ∉ T`, `A, B ∈ S`. -/
structure Wit (q : Problem.Param) where
  a : Var q
  b : Var q
  r : q.1.Atom
  t : q.1.Atom
  s : q.1.Atom
  har : a.1 ∈ q.1.atomVars r
  hbr : b.1 ∉ q.1.atomVars r
  hbt : b.1 ∈ q.1.atomVars t
  hat : a.1 ∉ q.1.atomVars t
  has : a.1 ∈ q.1.atomVars s
  hbs : b.1 ∈ q.1.atomVars s

theorem nonempty_wit (q : Problem.Param) : Nonempty (Wit q) := by
  have h := q.2
  unfold Problem.Query.IsHierarchical at h
  push Not at h
  obtain ⟨x, hx, y, hy, h1, h2, h3⟩ := h
  obtain ⟨r, hr, hr'⟩ := Finset.not_subset.mp h1
  obtain ⟨t, ht, ht'⟩ := Finset.not_subset.mp h2
  obtain ⟨s, hs, hs'⟩ := Finset.not_disjoint_iff.mp h3
  simp only [Problem.Query.atomsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hr hr' ht ht' hs hs'
  exact ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, r, t, s, hr, hr', ht, ht', hs, hs'⟩⟩

variable {q : Problem.Param} (W : Wit q)

theorem Wit.a_ne_b : W.a ≠ W.b := fun h => W.hbr (h ▸ W.har)
theorem Wit.r_ne_t : W.r ≠ W.t := fun h => W.hat (h ▸ W.har)
theorem Wit.s_ne_r : W.s ≠ W.r := fun h => W.hbr (h ▸ W.hbs)
theorem Wit.s_ne_t : W.s ≠ W.t := fun h => W.hat (h ▸ W.has)

variable (q) in
/-- Tags of the interpretation. -/
inductive Tg : Type
  /-- fact elements for the atom `i` (two roles, for incidence facts) -/
  | fct (i : q.1.Atom) (c : Bool)
  /-- the value elements of `A`: vertices -/
  | vtx
  /-- the value elements of `B`: arcs -/
  | edg
  /-- the constant value `a` -/
  | cst
  /-- budget elements -/
  | bud
  /-- target elements -/
  | tgt (c : Bool)
  deriving DecidableEq

instance : Finite (Tg q) := by
  let g : Tg q → Option (q.1.Atom × Bool) ⊕ Fin 3 ⊕ Bool := fun
    | .fct i c => .inl (some (i, c))
    | .vtx => .inl none
    | .edg => .inr (.inl 0)
    | .cst => .inr (.inl 1)
    | .bud => .inr (.inl 2)
    | .tgt c => .inr (.inr c)
  refine Finite.of_injective g ?_
  intro x y h
  cases x <;> cases y <;> simp_all [g]

instance : Nonempty (Tg q) := ⟨.vtx⟩

/-- The ordered source language. -/
abbrev OL : Language := Language.markedGraph.sum Language.order

/-- adjacency over the ordered language -/
abbrev oAdj : OL.Relations 2 := Sum.inl mgAdj
/-- marks over the ordered language -/
abbrev oMarked : OL.Relations 1 := Sum.inl mgMarked

section Builders
variable {α : Type}

def eqF (x y : α) : OL.Formula α := Term.equal (Term.var x) (Term.var y)
def adjF (x y : α) : OL.Formula α := oAdj.formula₂ (Term.var x) (Term.var y)
def markF (x : α) : OL.Formula α := oMarked.formula₁ (Term.var x)
/-- The arc formula: `x ~ y` and `x ≠ y`. -/
def arcF (x y : α) : OL.Formula α := adjF x y ⊓ ∼(eqF x y)

end Builders

/-- The coordinate `j` of the `k`-th argument. -/
abbrev cd {n : ℕ} (k : Fin n) (j : Fin 2) : Fin n × Fin 2 := (k, j)

/-- The role coordinate. -/
def rl (c : Bool) : Fin 2 := if c then 1 else 0

/-- The atom `i` contains `A`. -/
def HA (i : q.1.Atom) : Prop := W.a.1 ∈ q.1.atomVars i
/-- The atom `i` contains `B`. -/
def HB (i : q.1.Atom) : Prop := W.b.1 ∈ q.1.atomVars i

instance (i : q.1.Atom) : Decidable (HA W i) := by unfold HA; infer_instance
instance (i : q.1.Atom) : Decidable (HB W i) := by unfold HB; infer_instance

/-- The tuples carrying a fact of the atom `i` in role `c`, as a formula on the argument
`k`. -/
def domF {n : ℕ} (i : q.1.Atom) (c : Bool) (k : Fin n) : OL.Formula (Fin n × Fin 2) :=
  if HA W i ∧ HB W i then arcF (cd k 0) (cd k 1)
  else if c then ⊥
  else if HA W i then eqF (cd k 0) (cd k 1)
  else if HB W i then arcF (cd k 0) (cd k 1)
  else minF (cd k 0) ⊓ minF (cd k 1)

/-- The atom `i` is one of the two atoms whose facts are in the repair database. -/
def IsRep (i : q.1.Atom) : Prop := i = W.r ∨ i = W.t

instance (i : q.1.Atom) : Decidable (IsRep W i) := by unfold IsRep; infer_instance

/-- The argument formula `arg_y((fct i c, x), (t', v))`. -/
def argF (y : Var q) (c : Bool) (t' : Tg q) : OL.Formula (Fin 2 × Fin 2) :=
  if y = W.a then
    (if t' = .vtx then eqF (cd 1 0) (cd 0 (rl c)) ⊓ eqF (cd 1 1) (cd 0 (rl c)) else ⊥)
  else if y = W.b then
    (if t' = .edg then eqF (cd 1 0) (cd 0 0) ⊓ eqF (cd 1 1) (cd 0 1) else ⊥)
  else
    (if t' = .cst then minF (cd 1 0) ⊓ minF (cd 1 1) else ⊥)

/-- The interpretation. -/
def interp : FOInterpretation OL (L q) (Tg q) 2 where
  relFormula {n} R :=
    match n, R with
    | _, .inD => fun t => match t 0 with
      | .fct i c => if IsRep W i then ⊥ else domF W i c 0
      | _ => ⊥
    | _, .inDr => fun t => match t 0 with
      | .fct i c => if IsRep W i then domF W i c 0 else ⊥
      | _ => ⊥
    | _, .label j => fun t => match t 0 with
      | .fct i _ => if j = i then ⊤ else ⊥
      | _ => ⊥
    | _, .arg y => fun t => match t 0 with
      | .fct _ c => argF W y c (t 1)
      | _ => ⊥
    | _, .budget => fun t => match t 0 with
      | .bud => markF (cd 0 0) ⊓ markF (cd 0 1)
      | _ => ⊥
    | _, .target => fun t => match t 0 with
      | .tgt _ => (markF (cd 0 0) ⊓ markF (cd 0 1)) ⊓ ∼(eqF (cd 0 0) (cd 0 1))
      | _ => ⊥


/-! ### Semantics of the interpreted structure -/

section Semantics

variable {V : Type} [Language.markedGraph.Structure V] [LinearOrder V]

/-- `x` is the minimum. -/
def IsMin (x : V) : Prop := ∀ z, x ≤ z

/-- `f` is an arc `(u, v)`: `u ~ v`, `u ≠ v`. -/
def Arc (f : Fin 2 → V) : Prop := MGAdj (f 0) (f 1) ∧ f 0 ≠ f 1

/-- The semantic counterpart of `domF`. -/
def Dom (i : q.1.Atom) (c : Bool) (f : Fin 2 → V) : Prop :=
  if HA W i ∧ HB W i then Arc f
  else if c then False
  else if HA W i then f 0 = f 1
  else if HB W i then Arc f
  else IsMin (f 0) ∧ IsMin (f 1)

/-- The semantic counterpart of `argF`. -/
def ArgS (y : Var q) (c : Bool) (f : Fin 2 → V) (t' : Tg q) (f' : Fin 2 → V) : Prop :=
  if y = W.a then t' = .vtx ∧ f' 0 = f (rl c) ∧ f' 1 = f (rl c)
  else if y = W.b then t' = .edg ∧ f' 0 = f 0 ∧ f' 1 = f 1
  else t' = .cst ∧ IsMin (f' 0) ∧ IsMin (f' 1)

theorem realize_ite {L : Language} {M : Type} [L.Structure M] {α : Type} (P : Prop) [Decidable P]
    (φ ψ : L.Formula α) (v : α → M) :
    (if P then φ else ψ).Realize v ↔ if P then φ.Realize v else ψ.Realize v := by
  split_ifs <;> rfl

@[simp] theorem realize_eqF {α : Type} (x y : α) (v : α → V) :
    (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF, Formula.realize_equal]

@[simp] theorem realize_adjF {α : Type} (x y : α) (v : α → V) :
    (adjF x y).Realize v ↔ MGAdj (v x) (v y) := by
  simp only [adjF, Formula.realize_rel₂, Term.realize_var]
  exact Iff.rfl

@[simp] theorem realize_markF {α : Type} (x : α) (v : α → V) :
    (markF x).Realize v ↔ MGMarked (v x) := by
  simp only [markF, Formula.realize_rel₁, Term.realize_var]
  exact Iff.rfl

@[simp] theorem realize_arcF {α : Type} (x y : α) (v : α → V) :
    (arcF x y).Realize v ↔ MGAdj (v x) (v y) ∧ v x ≠ v y := by
  simp [arcF]

theorem realize_domF {n : ℕ} (i : q.1.Atom) (c : Bool) (k : Fin n) (v : Fin n × Fin 2 → V) :
    (domF W i c k).Realize v ↔ Dom W i c (fun j => v (k, j)) := by
  unfold domF Dom
  simp only [realize_ite]
  split_ifs <;> simp [Arc, IsMin]

theorem realize_argF (y : Var q) (c : Bool) (t' : Tg q) (v : Fin 2 × Fin 2 → V) :
    (argF W y c t').Realize v ↔ ArgS W y c (fun j => v (0, j)) t' (fun j => v (1, j)) := by
  unfold argF ArgS
  simp only [realize_ite]
  split_ifs <;> simp_all [IsMin, eq_comm]

theorem inD_iff (t : Tg q) (f : Fin 2 → V) :
    InD (q := q) (A := (interp W).Map V) (t, f) ↔ ∃ i c, t = .fct i c ∧ ¬IsRep W i ∧ Dom W i c f := by
  refine (FOInterpretation.relMap_map (interp W) V
    (show (L q).Relations 1 from Rel.inD) ![(t, f)]).trans ?_
  cases t with
  | fct i c =>
    change ((if IsRep W i then ⊥ else domF W i c 0 : OL.Formula (Fin 1 × Fin 2)).Realize
      (fun p => (![((Tg.fct i c, f) : (interp W).Map V)] p.1).2 p.2)) ↔ _
    simp only [realize_ite, realize_domF, Matrix.cons_val_fin_one]
    split_ifs with h
    · simp only [Formula.realize_bot, false_iff]
      rintro ⟨i', c', he, h', -⟩
      cases he
      exact h' h
    · constructor
      · intro hd
        exact ⟨i, c, rfl, h, hd⟩
      · rintro ⟨i', c', he, -, hd⟩
        cases he
        exact hd
  | _ => simp [interp]

theorem inDr_iff (t : Tg q) (f : Fin 2 → V) :
    InDr (q := q) (A := (interp W).Map V) (t, f) ↔ ∃ i c, t = .fct i c ∧ IsRep W i ∧ Dom W i c f := by
  refine (FOInterpretation.relMap_map (interp W) V
    (show (L q).Relations 1 from Rel.inDr) ![(t, f)]).trans ?_
  cases t with
  | fct i c =>
    change ((if IsRep W i then domF W i c 0 else ⊥ : OL.Formula (Fin 1 × Fin 2)).Realize
      (fun p => (![((Tg.fct i c, f) : (interp W).Map V)] p.1).2 p.2)) ↔ _
    simp only [realize_ite, realize_domF, Matrix.cons_val_fin_one]
    split_ifs with h
    · constructor
      · intro hd
        exact ⟨i, c, rfl, h, hd⟩
      · rintro ⟨i', c', he, -, hd⟩
        cases he
        exact hd
    · simp only [Formula.realize_bot, false_iff]
      rintro ⟨i', c', he, h', -⟩
      cases he
      exact h h'
  | _ => simp [interp]

theorem lab_iff (j : q.1.Atom) (t : Tg q) (f : Fin 2 → V) :
    Lab (A := (interp W).Map V) j (t, f) ↔ ∃ c, t = .fct j c := by
  refine (FOInterpretation.relMap_map (interp W) V
    (show (L q).Relations 1 from Rel.label j) ![(t, f)]).trans ?_
  cases t with
  | fct i c =>
    change ((if j = i then ⊤ else ⊥ : OL.Formula (Fin 1 × Fin 2)).Realize
      (fun p => (![((Tg.fct i c, f) : (interp W).Map V)] p.1).2 p.2)) ↔ _
    simp only [realize_ite]
    split_ifs with h <;> simp [h, eq_comm]
  | _ => simp [interp]

theorem arg_iff (y : Var q) (t : Tg q) (f : Fin 2 → V) (t' : Tg q) (f' : Fin 2 → V) :
    Arg (A := (interp W).Map V) y (t, f) (t', f') ↔ ∃ i c, t = .fct i c ∧ ArgS W y c f t' f' := by
  refine (FOInterpretation.relMap_map (interp W) V
    (show (L q).Relations 2 from Rel.arg y) ![(t, f), (t', f')]).trans ?_
  cases t with
  | fct i c =>
    change ((argF W y c t' : OL.Formula (Fin 2 × Fin 2)).Realize
      (fun p => (![((Tg.fct i c, f) : (interp W).Map V), ((t', f') : (interp W).Map V)] p.1).2 p.2)) ↔ _
    simp only [realize_argF, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · intro h
      exact ⟨i, c, rfl, h⟩
    · rintro ⟨i', c', he, h⟩
      cases he
      exact h
  | _ => simp [interp]

theorem budget_iff (t : Tg q) (f : Fin 2 → V) :
    Budget (q := q) (A := (interp W).Map V) (t, f) ↔ t = .bud ∧ MGMarked (f 0) ∧ MGMarked (f 1) := by
  refine (FOInterpretation.relMap_map (interp W) V
    (show (L q).Relations 1 from Rel.budget) ![(t, f)]).trans ?_
  cases t with
  | bud =>
    change ((markF (cd 0 0) ⊓ markF (cd 0 1) : OL.Formula (Fin 1 × Fin 2)).Realize
      (fun p => (![((Tg.bud, f) : (interp W).Map V)] p.1).2 p.2)) ↔ _
    simp
  | _ => simp [interp]

theorem target_iff (t : Tg q) (f : Fin 2 → V) :
    Target (q := q) (A := (interp W).Map V) (t, f) ↔
      ∃ c, t = .tgt c ∧ MGMarked (f 0) ∧ MGMarked (f 1) ∧ f 0 ≠ f 1 := by
  refine (FOInterpretation.relMap_map (interp W) V
    (show (L q).Relations 1 from Rel.target) ![(t, f)]).trans ?_
  cases t with
  | tgt c =>
    change ((markF (cd 0 0) ⊓ markF (cd 0 1) ⊓ ∼(eqF (cd 0 0) (cd 0 1)) :
      OL.Formula (Fin 1 × Fin 2)).Realize
      (fun p => (![((Tg.tgt c, f) : (interp W).Map V)] p.1).2 p.2)) ↔ _
    simp [and_assoc]
  | _ => simp [interp]

end Semantics

end ProofHard

end
