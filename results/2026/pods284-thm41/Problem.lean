import Mathlib

/-!
# Shapley value of a fact for aggregate conjunctive queries with Min, Max, CDist

Formalization of the family of counting problems of Theorem 4.1 (2) of
"Tractability Frontiers of the Shapley Value for Aggregate Conjunctive Queries"
(Standke, Kimelfeld): given a database `D = Dⁿ ∪ Dˣ` and an endogenous fact `f`,
compute `Shapley(f, α ∘ τ ∘ Q)[D]`, for a fixed schema `S`, a fixed self-join-free
CQ `Q` that is not all-hierarchical, a fixed `α ∈ {Min, Max, CDist}` and a fixed
localized value function `τ`.

Constants (the domain `Const`), variables and relation names are natural numbers.
-/

open Turing

namespace Problem

/-! ## Facts and databases -/

/-- A fact `R(a₁, …, aₖ)`: a relation name and a tuple of constants. -/
structure Fact where
  rel : ℕ
  args : List ℕ
  deriving DecidableEq

/-- A database is identified with its (finite) set of facts. -/
abbrev Database := Finset Fact

/-- A database schema: a finite set of relation schemas `R/k`, given as pairs
`(R, k)`. -/
abbrev Schema := Finset (ℕ × ℕ)

/-- The relation names of a schema are distinct. -/
def Schema.WellFormed (S : Schema) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q

/-- A fact over the schema `S`: `R(a₁, …, aₖ)` with `R/k ∈ S`. -/
def Fact.IsOver (S : Schema) (f : Fact) : Prop :=
  (f.rel, f.args.length) ∈ S

/-- A database over the schema `S`: all of its facts are over `S`. -/
def Database.IsOver (S : Schema) (D : Database) : Prop :=
  ∀ f ∈ D, f.IsOver S

/-! ## Conjunctive queries -/

/-- A term in an atom of a CQ: a variable or a constant. -/
inductive Term where
  | var (x : ℕ)
  | const (c : ℕ)
  deriving DecidableEq

/-- An atomic formula `R(z⃗)` where `z⃗` is a sequence of variables and constants. -/
structure Atom where
  rel : ℕ
  args : List Term
  deriving DecidableEq

/-- A conjunctive query `Q(x⃗) ← R₁(z⃗₁), …, R_q(z⃗_q)`: the head `x⃗` is a sequence of
variables, the body is the list of atoms. -/
structure CQ where
  head : List ℕ
  body : List Atom

namespace CQ

variable (Q : CQ)

/-- The arity `ar(Q)` of the CQ. -/
def arity : ℕ := Q.head.length

/-- Variables occurring in the body of `Q`. -/
def bodyVars : Set ℕ := {x | ∃ a ∈ Q.body, Term.var x ∈ a.args}

/-- `vars(Q)`: the variables occurring in the head or in some atom of `Q`. -/
def vars : Set ℕ := {x | x ∈ Q.head} ∪ Q.bodyVars

/-- `Q` has no self-joins: no relation symbol is repeated in the body. -/
def SelfJoinFree : Prop := (Q.body.map Atom.rel).Nodup

/-- Every head variable occurs in the body (so that `Q(D)` is a finite relation for
every database `D`, as required of a relational query). -/
def Safe : Prop := ∀ x ∈ Q.head, x ∈ Q.bodyVars

/-- `Q` is a CQ over the schema `S`: each atom `R(z⃗)` has `R/|z⃗| ∈ S`. -/
def IsOver (S : Schema) : Prop := ∀ a ∈ Q.body, (a.rel, a.args.length) ∈ S

/-- `atoms(Q, x)`: the atoms of `Q` (given by their positions in the body) in which the
variable `x` occurs. -/
def atomsOf (x : ℕ) : Finset (Fin Q.body.length) :=
  Finset.univ.filter fun i => Term.var x ∈ (Q.body.get i).args

/-- `Q` is hierarchical w.r.t. the set `V` of variables. -/
def HierarchicalWrt (V : Set ℕ) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V,
    Q.atomsOf x ⊆ Q.atomsOf y ∨ Q.atomsOf y ⊆ Q.atomsOf x ∨
      Disjoint (Q.atomsOf x) (Q.atomsOf y)

/-- `Q` is all-hierarchical: hierarchical w.r.t. `vars(Q)`. -/
def AllHierarchical : Prop := Q.HierarchicalWrt Q.vars

/-- Image of a term under an assignment `h` of constants to variables
(constants are mapped to themselves). -/
def evalTerm (h : ℕ → ℕ) : Term → ℕ
  | .var x => h x
  | .const c => c

/-- The fact `R(h(z⃗))` obtained from the atom `R(z⃗)` under `h`. -/
def atomImage (h : ℕ → ℕ) (a : Atom) : Fact := ⟨a.rel, a.args.map (evalTerm h)⟩

/-- `h ∈ Hom(Q, D)`: for every atom `R(z⃗)` of `Q`, the fact `R(h(z⃗))` is in `D`.
(Only the values of `h` on `vars(Q)` matter.) -/
def IsHom (D : Database) (h : ℕ → ℕ) : Prop := ∀ a ∈ Q.body, atomImage h a ∈ D

/-- `h(x⃗)`, the answer tuple produced by the assignment `h`. -/
def headImage (h : ℕ → ℕ) : Fin Q.arity → ℕ := fun i => h (Q.head.get i)

/-- The active domain of a database: all constants occurring in its facts. -/
def adom (D : Database) : Finset ℕ := D.biUnion fun f => f.args.toFinset

instance (D : Database) (h : ℕ → ℕ) : Decidable (Q.IsHom D h) := by
  unfold IsHom; infer_instance

/-- The variable of a term, if it is a variable. -/
def Term.var? : Term → Option ℕ
  | .var x => some x
  | .const _ => none

/-- The list of the variable occurrences in the body of `Q`. -/
def bodyVarList : List ℕ := Q.body.flatMap fun a => a.args.filterMap Term.var?

/-- The assignment `ℕ → ℕ` described by a tuple `g` indexed by the positions of
`bodyVarList`: each body variable `x` is mapped to `g` at the first position of `x`,
and every other variable to `0`. -/
def toAssignment (g : Fin Q.bodyVarList.length → ℕ) (x : ℕ) : ℕ :=
  if hx : Q.bodyVarList.idxOf x < Q.bodyVarList.length then g ⟨_, hx⟩ else 0

/-- `Q(D) = {h(x⃗) | h ∈ Hom(Q, D)}`, as a finite set of `ar(Q)`-tuples. It is computed
by enumerating the assignments of active-domain constants to the body variables
(see `mem_eval` for the agreement with the definition by homomorphisms). -/
def eval (D : Database) : Finset (Fin Q.arity → ℕ) :=
  ((Fintype.piFinset fun _ : Fin Q.bodyVarList.length => adom D).filter
      fun g => Q.IsHom D (Q.toAssignment g)).image
    fun g => Q.headImage (Q.toAssignment g)

lemma mem_bodyVarList {x : ℕ} : x ∈ Q.bodyVarList ↔ x ∈ Q.bodyVars := by
  simp only [bodyVarList, List.mem_flatMap, List.mem_filterMap, bodyVars, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, t, ht, htx⟩
    cases t with
    | var y => simp [Term.var?] at htx; subst htx; exact ⟨a, ha, ht⟩
    | const c => simp [Term.var?] at htx
  · rintro ⟨a, ha, hx⟩
    exact ⟨a, ha, .var x, hx, rfl⟩

lemma toAssignment_eq {g : Fin Q.bodyVarList.length → ℕ} {h : ℕ → ℕ}
    (hg : ∀ i, g i = h (Q.bodyVarList.get i)) {x : ℕ} (hx : x ∈ Q.bodyVarList) :
    Q.toAssignment g x = h x := by
  have hlt : Q.bodyVarList.idxOf x < Q.bodyVarList.length := List.idxOf_lt_length_of_mem hx
  simp only [toAssignment, hlt, dite_true, hg, List.get_eq_getElem, List.getElem_idxOf hlt]

/-- For a safe CQ, `eval` is exactly `{h(x⃗) | h ∈ Hom(Q, D)}`. -/
lemma mem_eval (hQ : Q.Safe) (D : Database) (t : Fin Q.arity → ℕ) :
    t ∈ Q.eval D ↔ ∃ h : ℕ → ℕ, Q.IsHom D h ∧ Q.headImage h = t := by
  constructor
  · intro ht
    simp only [eval, Finset.mem_image, Finset.mem_filter] at ht
    obtain ⟨g, ⟨_, hg⟩, rfl⟩ := ht
    exact ⟨_, hg, rfl⟩
  · rintro ⟨h, hh, rfl⟩
    let g : Fin Q.bodyVarList.length → ℕ := fun i => h (Q.bodyVarList.get i)
    have hg : ∀ i, g i = h (Q.bodyVarList.get i) := fun _ => rfl
    have hterm : ∀ a ∈ Q.body, ∀ s ∈ a.args,
        evalTerm (Q.toAssignment g) s = evalTerm h s := by
      intro a ha s hs
      cases s with
      | const c => rfl
      | var y =>
        exact Q.toAssignment_eq hg ((Q.mem_bodyVarList).2 ⟨a, ha, hs⟩)
    have himg : ∀ a ∈ Q.body, atomImage (Q.toAssignment g) a = atomImage h a := by
      intro a ha
      simp only [atomImage, Fact.mk.injEq, true_and]
      exact List.map_congr_left (hterm a ha)
    simp only [eval, Finset.mem_image, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨g, ⟨?_, ?_⟩, ?_⟩
    · intro i
      have hmem := (Q.mem_bodyVarList).1 (List.get_mem _ i)
      obtain ⟨a, ha, hx⟩ := hmem
      simp only [adom, Finset.mem_biUnion, List.mem_toFinset]
      refine ⟨atomImage h a, hh a ha, ?_⟩
      simp only [atomImage, List.mem_map]
      exact ⟨_, hx, rfl⟩
    · intro a ha
      rw [himg a ha]; exact hh a ha
    · funext i
      simp only [headImage]
      exact Q.toAssignment_eq hg ((Q.mem_bodyVarList).2 (hQ _ (List.get_mem _ i)))

end CQ

/-! ## Value functions and aggregate functions -/

/-- `τ` is localized on the atom `R(z⃗)` (the atom at position `i` of the body of `Q`):
for all databases `D₁, D₂` over `S` and `h₁ ∈ Hom(Q, D₁)`, `h₂ ∈ Hom(Q, D₂)`,
if `h₁(z⃗) = h₂(z⃗)` then `τ(h₁(x⃗)) = τ(h₂(x⃗))`. -/
def LocalizedOn (S : Schema) (Q : CQ) (τ : (Fin Q.arity → ℕ) → ℚ)
    (i : Fin Q.body.length) : Prop :=
  ∀ (D₁ D₂ : Database) (h₁ h₂ : ℕ → ℕ),
    D₁.IsOver S → D₂.IsOver S → Q.IsHom D₁ h₁ → Q.IsHom D₂ h₂ →
    (Q.body.get i).args.map (CQ.evalTerm h₁) = (Q.body.get i).args.map (CQ.evalTerm h₂) →
    τ (Q.headImage h₁) = τ (Q.headImage h₂)

/-- `τ` is localized: it is localized on some atom of `Q`. -/
def Localized (S : Schema) (Q : CQ) (τ : (Fin Q.arity → ℕ) → ℚ) : Prop :=
  ∃ i, LocalizedOn S Q τ i

/-- The three aggregate functions of Theorem 4.1. -/
inductive AggFn where
  | min
  | max
  | cdist
  deriving DecidableEq

/-- The aggregate functions on finite bags of numbers, with value `0` on the empty
bag: minimum, maximum, and number of distinct elements. -/
def AggFn.apply : AggFn → Multiset ℚ → ℚ
  | .min, B => if h : B.toFinset.Nonempty then B.toFinset.min' h else 0
  | .max, B => if h : B.toFinset.Nonempty then B.toFinset.max' h else 0
  | .cdist, B => (B.toFinset.card : ℚ)

/-- The result `A(D) = α({{τ(t⃗) | t⃗ ∈ Q(D)}})` of the aggregate query
`A = α ∘ τ ∘ Q` on `D`. -/
def aggQuery (α : AggFn) (Q : CQ) (τ : (Fin Q.arity → ℕ) → ℚ)
    (D : Database) : ℚ :=
  α.apply ((Q.eval D).val.map τ)

/-- `Shapley(f, A)[D]` for `D = Dⁿ ∪ Dˣ`: the Shapley value of `f` in the cooperative
game whose players are `P = Dⁿ` and whose utility is `ν(C) = A(C ∪ Dˣ) − A(Dˣ)`:
`∑_{C ⊆ P \ {f}} |C|! (|P| − |C| − 1)! / |P|! · (ν(C ∪ {f}) − ν(C))`. -/
def shapley (A : Database → ℚ) (Dn Dx : Database) (f : Fact) : ℚ :=
  let ν : Database → ℚ := fun C => A (C ∪ Dx) - A Dx
  ∑ C ∈ (Dn.erase f).powerset,
    ((C.card.factorial * (Dn.card - C.card - 1).factorial : ℕ) : ℚ)
      / (Dn.card.factorial : ℚ) * (ν (insert f C) - ν C)

/-! ## Encoding of rationals by natural numbers -/

/-- The integer `z` as a natural number: `n ↦ 2n`, `-(n+1) ↦ 2n+1`. -/
def encodeInt : ℤ → ℕ
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

/-- A rational number `p/q` in lowest terms (`q > 0`) is encoded as the Cantor-style
pairing `Nat.pair (encodeInt p) q`. -/
def encodeRat (r : ℚ) : ℕ := Nat.pair (encodeInt r.num) r.den

/-! ## The problems -/

/-- A conjunctive query of the result: without self-joins, safe, not all-hierarchical. -/
structure HardCQ where
  query : CQ
  selfJoinFree : query.SelfJoinFree
  safe : query.Safe
  notAllHierarchical : ¬ query.AllHierarchical

/-- The cases of the result: a CQ without self-joins that is not all-hierarchical,
together with an aggregate function `α ∈ {Min, Max, CDist}`. -/
def Case : Type := HardCQ × AggFn

/-! ### Efficient computability of the value function

Added by the experimenters on 2026-12-06 (see Problem.NOTES.md). -/

/-- The word of a tuple of constants: its entries in order, each written in binary (least
significant digit first) and followed by the end-of-item marker `none`. -/
def tupleWord {k : ℕ} (t : Fin k → ℕ) : List (Option Bool) :=
  ((List.ofFn t).map fun e => (Nat.bits e).map some ++ [none]).flatten

/-- The items of a word over `Option Bool`: the binary words terminated by the
end-of-item marker `none`. -/
def outputItems (w : List (Option Bool)) : List (List Bool) :=
  ((w.splitOn none).dropLast).map List.reduceOption

/-- The natural number written by a binary word, least significant digit first. -/
def natOfBits (l : List Bool) : ℕ :=
  l.foldr (fun b n => 2 * n + (if b then 1 else 0)) 0

/-- `τ` is computable in polynomial time (Section 2): a multi-stack Turing machine, on the
word of a tuple `t`, halts within a number of steps polynomial in the length of that word,
having output three items written in binary, a sign (`0` for a non-negative number), a
numerator, and a denominator, which give `τ(t)`. -/
def IsEfficientlyComputable {k : ℕ} (τ : (Fin k → ℕ) → ℚ) : Prop :=
  ∃ (M : TM2ComputableAux (Option Bool) (Option Bool)) (p : Polynomial ℕ),
    ∀ t : Fin k → ℕ,
      ∃ out : List (M.tm.Γ M.tm.k₁),
        Nonempty (TM2OutputsInTime M.tm ((tupleWord t).map M.inputAlphabet.symm) (some out)
          (p.eval (tupleWord t).length)) ∧
        ∃ s n d : List Bool, outputItems (out.map M.outputAlphabet) = [s, n, d] ∧
          natOfBits d ≠ 0 ∧
          τ t = (if natOfBits s = 0 then 1 else -1) * (natOfBits n : ℚ) / (natOfBits d : ℚ)

/-- The fixed part of the input: the schema `S`, the CQ `Q` over `S` (without self-joins,
not all-hierarchical), the aggregate function `α`, and a localized value function `τ`
with rational values. -/
structure Param where
  schema : Schema
  schema_wf : schema.WellFormed
  cq : HardCQ
  cq_over : cq.query.IsOver schema
  agg : AggFn
  tau : (Fin cq.query.arity → ℕ) → ℚ
  tau_localized : Localized schema cq.query tau
  tau_efficient : IsEfficientlyComputable tau

/-- The case of a value of the fixed part: its query and its aggregate function. -/
def caseOf (p : Param) : Case := (p.cq, p.agg)

/-- The measured part of the input: the endogenous facts `Dⁿ`, the exogenous facts `Dˣ`,
and the fact `f`. -/
structure Instance where
  endo : Finset Fact
  exo : Finset Fact
  fact : Fact

/-- Length of the binary representation of a natural number. -/
def binLen (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Size of a fact: the relation name and the constants, in binary, plus one. -/
def factSize (f : Fact) : ℕ := 1 + binLen f.rel + (f.args.map binLen).sum

/-- Size of an instance: total size of all facts of `Dⁿ`, `Dˣ`, and `f`. -/
def size (I : Instance) : ℕ :=
  (I.endo.val.map factSize).sum + (I.exo.val.map factSize).sum + factSize I.fact

/-- The instance is valid for the fixed part: `Dⁿ` and `Dˣ` are disjoint databases over
the schema, and `f ∈ Dⁿ`. -/
def Instance.Valid (p : Param) (I : Instance) : Prop :=
  Database.IsOver p.schema I.endo ∧ Database.IsOver p.schema I.exo ∧
    Disjoint I.endo I.exo ∧ I.fact ∈ I.endo

/-- The Shapley value `Shapley(f, α ∘ τ ∘ Q)[Dⁿ ∪ Dˣ]`. -/
def shapleyValue (p : Param) (I : Instance) : ℚ :=
  shapley (aggQuery p.agg p.cq.query p.tau) I.endo I.exo I.fact

instance (p : Param) (I : Instance) : Decidable (I.Valid p) := by
  unfold Instance.Valid Database.IsOver Fact.IsOver; infer_instance

/-- The number asked for: the encoding of the Shapley value on a valid instance,
and `0` on an invalid one. -/
def count (p : Param) (I : Instance) : ℕ :=
  if I.Valid p then encodeRat (shapleyValue p I) else 0

end Problem
