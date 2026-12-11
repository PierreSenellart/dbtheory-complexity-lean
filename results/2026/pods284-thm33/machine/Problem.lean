import Mathlib

/-!
# Shapley value of a fact for an aggregate conjunctive query `α ∘ τ ∘ Q`
with a constant value function `τ ≡ c`, an aggregate function `α` that is constant
per singleton with `α({{c}}) ≠ 0`, and a self-join-free CQ `Q` that is not
all-hierarchical (Standke–Kimelfeld, "Tractability Frontiers of the Shapley Value
for Aggregate Conjunctive Queries", Theorem 3.3).

The fixed part (`Param`) is the schema together with the aggregate query; the
measured part (`Instance`) is a database, split into endogenous and exogenous facts,
together with a fact `f`.
-/

namespace Problem

/-! ## Conjunctive queries -/

/-- Constants of the domain `Const` (the paper's infinite domain of constants). -/
abbrev Const : Type := ℕ

/-- Variables of a query. -/
abbrev Var : Type := ℕ

/-- A term of an atom: a variable (`Sum.inl`) or a constant (`Sum.inr`). -/
abbrev Term : Type := Var ⊕ Const

/-- An atomic formula `R(z⃗)`: relation name `rel` and a sequence `args` of terms. -/
structure Atom where
  rel : ℕ
  args : List Term

/-- A conjunctive query `Q(x⃗) ← R₁(z⃗₁), …, R_q(z⃗_q)`: the head `x⃗` is a sequence of
variables and the body is the list of atoms. -/
structure CQ where
  head : List Var
  body : List Atom

/-- `vars(Q)`: the variables occurring in the head or in some atom of the body. -/
def CQ.vars (Q : CQ) : Set Var :=
  {x | x ∈ Q.head ∨ ∃ a ∈ Q.body, (Sum.inl x : Term) ∈ a.args}

/-- `atoms(Q, x)`: the atoms of `Q` (identified by their position in the body) in which
the variable `x` occurs. -/
def CQ.atomsOf (Q : CQ) (x : Var) : Set (Fin Q.body.length) :=
  {i | (Sum.inl x : Term) ∈ (Q.body.get i).args}

/-- `Q` is hierarchical w.r.t. the set of variables `V`: for all `x, y ∈ V`,
`atoms(Q,x) ⊆ atoms(Q,y)`, or `atoms(Q,y) ⊆ atoms(Q,x)`, or the two are disjoint. -/
def CQ.HierarchicalWrt (Q : CQ) (V : Set Var) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V,
    Q.atomsOf x ⊆ Q.atomsOf y ∨ Q.atomsOf y ⊆ Q.atomsOf x ∨
      Disjoint (Q.atomsOf x) (Q.atomsOf y)

/-- `Q` is all-hierarchical: hierarchical w.r.t. the set `vars(Q)` of all its variables. -/
def CQ.AllHierarchical (Q : CQ) : Prop :=
  Q.HierarchicalWrt Q.vars

/-- `Q` has no self-joins: no relation symbol is repeated in the body. -/
def CQ.NoSelfJoins (Q : CQ) : Prop :=
  (Q.body.map Atom.rel).Nodup

/-- Every head variable occurs in some atom of the body (so that `Q(D)` is a finite
relation for every database `D`). -/
def CQ.Safe (Q : CQ) : Prop :=
  ∀ x ∈ Q.head, ∃ a ∈ Q.body, (Sum.inl x : Term) ∈ a.args

/-! ## Databases and query evaluation -/

/-- A fact `R(a₁, …, a_k)`: a relation name and a tuple of constants. -/
abbrev Fact : Type := ℕ × List Const

/-- A database schema: a list of relation schemas `R/k`, given as pairs
(name, arity). -/
abbrev Schema : Type := List (ℕ × ℕ)

/-- A fact is over the schema `S` if its relation name is in `S` with the matching arity. -/
def Fact.OverSchema (S : Schema) (g : Fact) : Prop :=
  (g.1, g.2.length) ∈ S

/-- Image `h(t)` of a term under an assignment `h` of constants to variables. -/
def evalTerm (h : Var → Const) : Term → Const
  | Sum.inl x => h x
  | Sum.inr a => a

/-- `h` is a homomorphism from `Q` to the database `D` (a finite set of facts):
for every atom `R(z⃗)` of `Q`, the fact `R(h(z⃗))` is in `D`. -/
def IsHom (Q : CQ) (D : Finset Fact) (h : Var → Const) : Prop :=
  ∀ a ∈ Q.body, ((a.rel, a.args.map (evalTerm h)) : Fact) ∈ D

instance (Q : CQ) (D : Finset Fact) : DecidablePred (IsHom Q D) :=
  fun h => by unfold IsHom; infer_instance

/-- `Q(D) = {h(x⃗) | h ∈ Hom(Q, D)}`. -/
def answers (Q : CQ) (D : Finset Fact) : Set (List Const) :=
  {t | ∃ h, IsHom Q D h ∧ t = Q.head.map h}

/-- The variables of `Q` as a list: the head variables, then the variables of the
atoms of the body. -/
def CQ.varList (Q : CQ) : List Var :=
  Q.head ++ Q.body.flatMap (fun a => a.args.filterMap Sum.getLeft?)

/-- The active domain of `D`: the constants occurring in the facts of `D`. -/
def adom (D : Finset Fact) : Finset Const :=
  D.biUnion (fun g => g.2.toFinset)

/-- The assignments that map each variable of `xs` to a constant of the active domain
of `D` and every other variable to `0`. -/
def assignments (D : Finset Fact) : List Var → Multiset (Var → Const)
  | [] => {fun _ => 0}
  | x :: xs => (assignments D xs).bind
      (fun h => (adom D).val.map (fun a => Function.update h x a))

/-- `Q(D)` as a finite set: the images `h(x⃗)` of the homomorphisms `h` from `Q` to `D`
among the assignments of the variables of `Q` to the active domain of `D`
(this is `Q(D)` for a safe `Q`, see `coe_answersFin`). -/
def answersFin (Q : CQ) (D : Finset Fact) : Finset (List Const) :=
  (((assignments D Q.varList).filter (IsHom Q D)).map (fun h => Q.head.map h)).toFinset

theorem mem_assignments (D : Finset Fact) (xs : List Var) (h : Var → Const) :
    h ∈ assignments D xs ↔ (∀ x ∈ xs, h x ∈ adom D) ∧ ∀ x, x ∉ xs → h x = 0 := by
  induction xs generalizing h with
  | nil =>
    simp only [assignments, Multiset.mem_singleton, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, not_false_eq_true, forall_const, true_and]
    exact ⟨fun e x => by subst e; rfl, fun e => funext e⟩
  | cons x xs ih =>
    simp only [assignments, Multiset.mem_bind, Multiset.mem_map, Finset.mem_val]
    constructor
    · rintro ⟨g, hg, a, ha, rfl⟩
      rw [ih] at hg
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · by_cases e : y = x
        · subst e; simpa using ha
        · rw [Function.update_of_ne e]
          exact hg.1 y ((List.mem_cons.1 hy).resolve_left e)
      · have e : y ≠ x := fun e => hy (e ▸ List.mem_cons_self ..)
        rw [Function.update_of_ne e]
        exact hg.2 y (fun h' => hy (List.mem_cons_of_mem _ h'))
    · rintro ⟨h1, h2⟩
      classical
      refine ⟨fun y => if y ∈ xs then h y else 0, ?_, h x, h1 x (List.mem_cons_self ..), ?_⟩
      · rw [ih]
        refine ⟨fun y hy => ?_, fun y hy => ?_⟩
        · simp only [hy, ite_true]; exact h1 y (List.mem_cons_of_mem _ hy)
        · simp [hy]
      · funext y
        by_cases e : y = x
        · subst e; simp
        · rw [Function.update_of_ne e]
          by_cases hy : y ∈ xs
          · simp [hy]
          · simp only [hy, ite_false]
            exact (h2 y (by simp [e, hy])).symm

theorem coe_answersFin (Q : CQ) (hQ : Q.Safe) (D : Finset Fact) :
    (answersFin Q D : Set (List Const)) = answers Q D := by
  ext t
  simp only [answersFin, Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_map,
    Multiset.mem_filter, answers, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, ⟨-, hh⟩, rfl⟩
    exact ⟨h, hh, rfl⟩
  · rintro ⟨h, hh, rfl⟩
    classical
    have hbody : ∀ a ∈ Q.body, ∀ y, (Sum.inl y : Term) ∈ a.args → h y ∈ adom D := by
      intro a ha y hy
      have hf := hh a ha
      simp only [adom, Finset.mem_biUnion, List.mem_toFinset]
      exact ⟨_, hf, List.mem_map.2 ⟨Sum.inl y, hy, rfl⟩⟩
    have hvar : ∀ a ∈ Q.body, ∀ y, (Sum.inl y : Term) ∈ a.args → y ∈ Q.varList := by
      intro a ha y hy
      refine List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, ?_⟩)
      exact List.mem_filterMap.2 ⟨Sum.inl y, hy, rfl⟩
    let h' : Var → Const := fun y => if y ∈ Q.varList then h y else 0
    have hterm : ∀ a ∈ Q.body, a.args.map (evalTerm h') = a.args.map (evalTerm h) := by
      intro a ha
      refine List.map_congr_left (fun z hz => ?_)
      cases z with
      | inl y => simp [evalTerm, h', hvar a ha y hz]
      | inr c => rfl
    refine ⟨h', ⟨?_, ?_⟩, ?_⟩
    · rw [mem_assignments]
      refine ⟨fun y hy => ?_, fun y hy => by simp [h', hy]⟩
      simp only [h', hy, ite_true]
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨a, ha, hya⟩ := hQ y hy
        exact hbody a ha y hya
      · obtain ⟨a, ha, hya⟩ := List.mem_flatMap.1 hy
        obtain ⟨z, hz, hzy⟩ := List.mem_filterMap.1 hya
        cases z with
        | inl y' => cases hzy; exact hbody a ha _ hz
        | inr _ => cases hzy
    · intro a ha
      rw [hterm a ha]
      exact hh a ha
    · refine List.map_congr_left (fun y hy => ?_)
      have hy' : y ∈ Q.varList := List.mem_append_left _ hy
      simp [h', hy']

/-! ## Aggregate queries -/

/-- The bag `{{τ(t⃗) | t⃗ ∈ T}}` of values of a finite set of tuples `T`. -/
def valueBag (τ : List Const → ℚ) (T : Finset (List Const)) : Multiset ℚ :=
  T.val.map τ

/-- The result `A(D) = α({{τ(t⃗) | t⃗ ∈ Q(D)}})` of the aggregate query `A = α ∘ τ ∘ Q`. -/
def aggEval (α : Multiset ℚ → ℚ) (τ : List Const → ℚ) (Q : CQ) (D : Finset Fact) : ℚ :=
  α (valueBag τ (answersFin Q D))

/-- An aggregate function `α` is constant per singleton: for every value `a` and all
nonempty bags `B`, `B'` over the singleton `{a}`, `α(B) = α(B')`. -/
def ConstantPerSingleton (α : Multiset ℚ → ℚ) : Prop :=
  ∀ (a : ℚ) (m n : ℕ), 0 < m → 0 < n →
    α (Multiset.replicate m a) = α (Multiset.replicate n a)

/-! ## The Shapley value -/

/-- Shapley value of a player `p` in the cooperative game `(P, ν)` (Equation (1)):
`Σ_{C ⊆ P \ {p}} |C|! (|P| - |C| - 1)! / |P|! · (ν(C ∪ {p}) - ν(C))`. -/
def shapley {Pl : Type} [DecidableEq Pl] (P : Finset Pl)
    (ν : Finset Pl → ℚ) (p : Pl) : ℚ :=
  ∑ C ∈ (P.erase p).powerset,
    ((C.card.factorial * (P.card - C.card - 1).factorial : ℕ) / (P.card.factorial : ℚ)) *
      (ν (insert p C) - ν C)

/-- `Shapley(f, A)[D]` for `D = Dⁿ ∪ Dˣ`: the Shapley value of `f` in the game whose
players are the endogenous facts `Dⁿ` and whose utility is
`ν(C) = A(C ∪ Dˣ) - A(Dˣ)`. -/
def shapleyAgg (α : Multiset ℚ → ℚ) (τ : List Const → ℚ) (Q : CQ)
    (Dn Dx : Finset Fact) (f : Fact) : ℚ :=
  shapley Dn (fun C => aggEval α τ Q (C ∪ Dx) - aggEval α τ Q Dx) f

/-! ## The problem -/

/-- The fixed part: a schema `S` and an aggregate conjunctive query `A = α ∘ τ ∘ Q`
over `S`, where `τ ≡ c` is constant, `α` is zero on the empty bag and constant per
singleton with `α({{c}}) ≠ 0`, and `Q` has no self-joins and is not all-hierarchical. -/
structure Param where
  /-- The database schema. -/
  schema : Schema
  /-- Relation schemas of `schema` have distinct names. -/
  schema_nodup : (schema.map Prod.fst).Nodup
  /-- The conjunctive query. -/
  Q : CQ
  /-- Every atom of `Q` uses a relation of the schema with its arity. -/
  Q_over_schema : ∀ a ∈ Q.body, (a.rel, a.args.length) ∈ schema
  /-- Every head variable of `Q` occurs in its body. -/
  Q_safe : Q.Safe
  /-- `Q` has no self-joins. -/
  Q_noSelfJoins : Q.NoSelfJoins
  /-- `Q` is not all-hierarchical. -/
  Q_not_allHierarchical : ¬ Q.AllHierarchical
  /-- The constant `c` of the value function `τ ≡ c`. -/
  c : ℚ
  /-- The aggregate function. -/
  α : Multiset ℚ → ℚ
  /-- `α(∅) = 0`. -/
  α_empty : α 0 = 0
  /-- `α` is constant per singleton. -/
  α_constPerSingleton : ConstantPerSingleton α
  /-- `α({{c}}) ≠ 0`. -/
  α_c_ne_zero : α {c} ≠ 0

/-- The constant value function `τ ≡ c`. -/
def Param.τ (p : Param) : List Const → ℚ := fun _ => p.c

/-- The measured part: the endogenous facts `Dⁿ`, the exogenous facts `Dˣ`
(each given as a list, read as the set of its elements), and the fact `f`. -/
structure Instance where
  endo : List Fact
  exo : List Fact
  fact : Fact

/-- Length of the binary representation of a natural number. -/
def bitLength (n : ℕ) : ℕ := max (Nat.size n) 1

/-- Size of a fact `R(a₁, …, a_k)`: the binary lengths of its relation name and of its
constants, plus one per position. -/
def factSize (g : Fact) : ℕ :=
  bitLength g.1 + (g.2.map bitLength).sum + g.2.length + 1

/-- Size of an instance: total size of the listed facts and of `f`. -/
def size (I : Instance) : ℕ :=
  (I.endo.map factSize).sum + (I.exo.map factSize).sum + factSize I.fact

/-- An instance is well formed for `p`: all facts are over the schema, `Dⁿ` and `Dˣ`
are disjoint, and `f ∈ Dⁿ`. -/
def Valid (p : Param) (I : Instance) : Prop :=
  (∀ g ∈ I.endo ++ I.exo, Fact.OverSchema p.schema g) ∧
    Disjoint I.endo.toFinset I.exo.toFinset ∧ I.fact ∈ I.endo

instance (p : Param) : DecidablePred (Valid p) :=
  fun I => by unfold Valid Fact.OverSchema; infer_instance

/-- `Shapley(f, A)[D]` for the instance `I`. -/
def shapleyValue (p : Param) (I : Instance) : ℚ :=
  shapleyAgg p.α p.τ p.Q I.endo.toFinset I.exo.toFinset I.fact

/-- The number asked for: `|Dⁿ|! · Shapley(f, A)[D] / α({{c}})` (as a natural number),
and `0` on an instance that is not well formed. -/
def count (p : Param) (I : Instance) : ℕ :=
  if Valid p I then
    ⌊(I.endo.toFinset.card.factorial : ℚ) * shapleyValue p I / p.α {p.c}⌋₊
  else 0

end Problem
