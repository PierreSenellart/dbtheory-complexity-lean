import Mathlib

/-!
# Shapley value of a fact for an aggregate conjunctive query `α ∘ τ ∘ Q`
with `α ∈ {Avg, Qnt_q}` and `Q` a self-join-free CQ that is not q-hierarchical

Formalization of the counting problems of Theorem 5.1 (2) of
Standke and Kimelfeld, "Tractability Frontiers of the Shapley Value for Aggregate
Conjunctive Queries" (PODS 2025).

* Constants (`Const`) are integers, variables and relation names are natural numbers.
* The fixed part (`Param`) is: the CQ `Q` and the aggregate function `α` (together the
  `Case`), the database schema `S`, and a localized value function `τ` with rational values.
* The measured part (`Instance`) is a database, given as its endogenous and exogenous
  facts, and a fact `f`.
* `count` is a natural-number code of the rational number `Shapley(f, α ∘ τ ∘ Q)[D]`.
-/

open Turing

namespace Problem


/-! ## Conjunctive queries -/

/-- A term of an atom: a variable (named by a natural number) or a constant (an integer). -/
inductive Term where
  | var : ℕ → Term
  | const : ℤ → Term
  deriving DecidableEq

/-- An atom `R(z₁, …, zₖ)`: a relation name and a sequence of terms. -/
structure Atom where
  rel : ℕ
  args : List Term
  deriving DecidableEq

/-- The variable of a term, if any. -/
def Term.var? : Term → Option ℕ
  | .var v => some v
  | .const _ => none

/-- The variables occurring in an atom. -/
def Atom.vars (a : Atom) : Finset ℕ := (a.args.filterMap Term.var?).toFinset

/-- The image of a term under an assignment `h` of constants to variables. -/
def Term.eval (h : ℕ → ℤ) : Term → ℤ
  | .var v => h v
  | .const c => c

/-- A fact: a relation name together with a tuple of constants. -/
abbrev Fact := ℕ × List ℤ

/-- The fact `R(h(z⃗))` obtained by applying the assignment `h` to the atom `R(z⃗)`. -/
def Atom.ground (h : ℕ → ℤ) (a : Atom) : Fact := (a.rel, a.args.map (Term.eval h))

/-- A conjunctive query `Q(x⃗) ← R₁(z⃗₁), …, R_q(z⃗_q)`: the head `x⃗` is a sequence of
variables, the body is the set `atoms(Q)` of its atoms. -/
structure CQ where
  head : List ℕ
  body : Finset Atom
  deriving DecidableEq

namespace CQ

variable (Q : CQ)

/-- `vars(Q)`: the variables occurring in the head or in some atom. -/
def vars : Finset ℕ := Q.head.toFinset ∪ Q.body.biUnion Atom.vars

/-- A variable is free when it occurs in the head `x⃗`. -/
def IsFree (x : ℕ) : Prop := x ∈ Q.head

/-- `atoms(Q, x)`: the atoms of `Q` in which the variable `x` occurs. -/
def atomsOf (x : ℕ) : Finset Atom := Q.body.filter fun a => x ∈ a.vars

/-- `Q` has no self-joins: no relation symbol is repeated in the body. -/
def SelfJoinFree : Prop := ∀ a ∈ Q.body, ∀ b ∈ Q.body, a.rel = b.rel → a = b

/-- Every head variable occurs in the body (so that `Q(D)` is a finite relation). -/
def Safe : Prop := ∀ x ∈ Q.head, ∃ a ∈ Q.body, x ∈ a.vars

/-- `Q` is hierarchical w.r.t. the set `V` of variables. -/
def HierarchicalWrt (V : Finset ℕ) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V,
    Q.atomsOf x ⊆ Q.atomsOf y ∨ Q.atomsOf y ⊆ Q.atomsOf x ∨ Disjoint (Q.atomsOf x) (Q.atomsOf y)

/-- `Q` is all-hierarchical: hierarchical w.r.t. `vars(Q)`. -/
def AllHierarchical : Prop := Q.HierarchicalWrt Q.vars

/-- `Q` is q-hierarchical: all-hierarchical, and for all variables `x, y`, if
`atoms(Q, y) ⊊ atoms(Q, x)` and `y` is free, then `x` is free as well. -/
def QHierarchical : Prop :=
  Q.AllHierarchical ∧
    ∀ x ∈ Q.vars, ∀ y ∈ Q.vars, Q.atomsOf y ⊂ Q.atomsOf x → Q.IsFree y → Q.IsFree x

/-- `h` is a homomorphism from `Q` to the database `D`: every atom is mapped to a fact of `D`. -/
def IsHom (D : Finset Fact) (h : ℕ → ℤ) : Prop := ∀ a ∈ Q.body, a.ground h ∈ D

/-- The answer tuple `h(x⃗)`. -/
def headImage (h : ℕ → ℤ) : Fin Q.head.length → ℤ := fun i => h (Q.head.get i)

/-- The active domain of a database: the constants occurring in its facts. -/
def adom (D : Finset Fact) : Finset ℤ := D.biUnion fun f => f.2.toFinset

/-- The variables of `Q`, listed in increasing order. -/
def varList : List ℕ := Q.vars.sort (· ≤ ·)

/-- The assignment of constants to variables that maps the `i`-th variable of `varList`
to `g i` (and every other variable to `0`). -/
def assignment (g : Fin Q.varList.length → ℤ) (v : ℕ) : ℤ :=
  ((Q.varList.zip (List.ofFn g)).lookup v).getD 0

/-- `Q(D) = {h(x⃗) | h ∈ Hom(Q, D)}`. A homomorphism maps every variable occurring in the
body to a constant of the active domain of `D`, and (`Q` being safe) every variable of `Q`
occurs in the body; hence `Hom(Q, D)` is enumerated as the assignments
`vars(Q) → adom(D)` that are homomorphisms. -/
def answers (D : Finset Fact) : Finset (Fin Q.head.length → ℤ) :=
  ((Fintype.piFinset fun _ : Fin Q.varList.length => adom D).filter
      fun g => ∀ a ∈ Q.body, a.ground (Q.assignment g) ∈ D).image
    fun g => Q.headImage (Q.assignment g)

/-- The value function `τ` is localized on the atom `a` of `Q`: for all databases `D₁, D₂`
and homomorphisms `h₁ ∈ Hom(Q, D₁)`, `h₂ ∈ Hom(Q, D₂)`, if `h₁(z⃗) = h₂(z⃗)` then
`τ(h₁(x⃗)) = τ(h₂(x⃗))`. -/
def LocalizedOn (τ : (Fin Q.head.length → ℤ) → ℚ) (a : Atom) : Prop :=
  ∀ (D₁ D₂ : Finset Fact) (h₁ h₂ : ℕ → ℤ), Q.IsHom D₁ h₁ → Q.IsHom D₂ h₂ →
    a.args.map (Term.eval h₁) = a.args.map (Term.eval h₂) →
      τ (Q.headImage h₁) = τ (Q.headImage h₂)

/-- `τ` is localized: it is localized on some atom of `Q`. -/
def Localized (τ : (Fin Q.head.length → ℤ) → ℚ) : Prop := ∃ a ∈ Q.body, Q.LocalizedOn τ a

end CQ

/-! ## Aggregate functions -/

/-- The aggregate functions of the theorem: `Avg`, and `Qnt_q` for a rational `q`. -/
inductive Agg where
  | avg : Agg
  | qnt : ℚ → Agg
  deriving DecidableEq

/-- The aggregate functions allowed by the theorem: `Avg`, or `Qnt_q` with `q ∈ (0, 1)`. -/
def Agg.Valid : Agg → Prop
  | .avg => True
  | .qnt q => 0 < q ∧ q < 1

/-- The `i`-th element (1-based) of a finite bag of rationals sorted in increasing order. -/
def ithSmallest (B : Multiset ℚ) (i : ℕ) : ℚ := (B.sort (· ≤ ·)).getD (i - 1) 0

/-- Evaluation of an aggregate function on a finite bag of numbers, with value `0` on the
empty bag:
`Avg(B) = (∑_{b ∈ B} b) / |B|` and
`Qnt_q(B) = ½ (x_{⌈q|B|⌉} + x_{⌊q|B| + 1⌋})`, `xᵢ` being the `i`-th element of `B` in
increasing order. -/
def Agg.eval : Agg → Multiset ℚ → ℚ
  | .avg, B => if B = 0 then 0 else B.sum / (B.card : ℚ)
  | .qnt q, B =>
      if B = 0 then 0 else
        (ithSmallest B ⌈q * (B.card : ℚ)⌉.toNat + ithSmallest B ⌊q * (B.card : ℚ) + 1⌋.toNat) / 2

/-! ## Cases and fixed part -/

/-- A case: a pair `(Q, α)` of a self-join-free (safe) CQ `Q` that is not q-hierarchical and
of an aggregate function `α ∈ {Avg} ∪ {Qnt_q | q ∈ (0, 1) ∩ ℚ}`. -/
def Case : Type :=
  {c : CQ × Agg // c.1.SelfJoinFree ∧ c.1.Safe ∧ ¬ c.1.QHierarchical ∧ c.2.Valid}

/-! ### Efficient computability of the value function

Added by the experimenters on 2026-12-06 (see Problem.NOTES.md). -/

/-- The word of a tuple of constants: its entries in order, each written as a sign digit (`true` for
a negative number) followed by its absolute value in binary (least significant digit
first), and followed by the end-of-item marker `none`. -/
def tupleWord {k : ℕ} (t : Fin k → ℤ) : List (Option Bool) :=
  ((List.ofFn t).map fun e => (decide (e < 0) :: Nat.bits e.natAbs).map some ++ [none]).flatten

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
def IsEfficientlyComputable {k : ℕ} (τ : (Fin k → ℤ) → ℚ) : Prop :=
  ∃ (M : TM2ComputableAux (Option Bool) (Option Bool)) (p : Polynomial ℕ),
    ∀ t : Fin k → ℤ,
      ∃ out : List (M.tm.Γ M.tm.k₁),
        Nonempty (TM2OutputsInTime M.tm ((tupleWord t).map M.inputAlphabet.symm) (some out)
          (p.eval (tupleWord t).length)) ∧
        ∃ s n d : List Bool, outputItems (out.map M.outputAlphabet) = [s, n, d] ∧
          natOfBits d ≠ 0 ∧
          τ t = (if natOfBits s = 0 then 1 else -1) * (natOfBits n : ℚ) / (natOfBits d : ℚ)

/-- The fixed part: the case `(Q, α)`, the database schema `S` (a finite set of relation
schemas `R/k` with distinct names, containing the relations of `Q` with their arities), and a
localized value function `τ : Const^{ar(Q)} → ℚ`. -/
structure Param where
  case : Case
  schema : Finset (ℕ × ℕ)
  schema_names : ∀ r ∈ schema, ∀ r' ∈ schema, r.1 = r'.1 → r = r'
  query_over_schema : ∀ a ∈ case.val.1.body, (a.rel, a.args.length) ∈ schema
  tau : (Fin case.val.1.head.length → ℤ) → ℚ
  tau_localized : case.val.1.Localized tau
  tau_efficient : IsEfficientlyComputable tau

/-- The case of a value of the fixed part. -/
def caseOf (p : Param) : Case := p.case

/-! ## Measured part -/

/-- An input: the endogenous facts `Dⁿ`, the exogenous facts `Dˣ`, and the fact `f`. -/
structure Instance where
  endo : Finset Fact
  exo : Finset Fact
  fact : Fact

/-- Length of the binary representation of a natural number (`1` for `0`). -/
def bitLen (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Size of a fact `R(a₁, …, aₖ)`: the relation name and each constant in binary
(with a sign bit for each constant), plus one. -/
def factSize (f : Fact) : ℕ := 1 + bitLen f.1 + (f.2.map fun a => bitLen a.natAbs + 1).sum

/-- Size of an instance: total size of the listed facts. -/
def size (I : Instance) : ℕ :=
  (I.endo.sum factSize) + (I.exo.sum factSize) + factSize I.fact

/-! ## The Shapley value -/

/-- The fact conforms to the schema `S`: its relation is in `S`, with the right arity. -/
def Conforms (S : Finset (ℕ × ℕ)) (f : Fact) : Prop := (f.1, f.2.length) ∈ S

/-- The instance is a legal input: all facts are over the schema, `Dⁿ` and `Dˣ` are disjoint,
and `f ∈ Dⁿ`. -/
def Valid (p : Param) (I : Instance) : Prop :=
  (∀ g ∈ I.endo ∪ I.exo, Conforms p.schema g) ∧ Disjoint I.endo I.exo ∧ I.fact ∈ I.endo

instance (p : Param) (I : Instance) : Decidable (Valid p I) := by
  unfold Valid Conforms; infer_instance

/-- The aggregate query `A = α ∘ τ ∘ Q` on a database `D`:
`A(D) = α({{τ(t⃗) | t⃗ ∈ Q(D)}})`. -/
def aggQuery (p : Param) (D : Finset Fact) : ℚ :=
  p.case.val.2.eval ((p.case.val.1.answers D).val.map p.tau)

/-- `Shapley(f, A)[D]` for the game whose players are `Dⁿ` and whose utility is
`ν(C) = A(C ∪ Dˣ) − A(Dˣ)`:
`∑_{C ⊆ Dⁿ \ {f}} |C|! (|Dⁿ| − |C| − 1)! / |Dⁿ|! · (ν(C ∪ {f}) − ν(C))`. -/
def shapley (p : Param) (I : Instance) : ℚ :=
  let P := I.endo
  let ν : Finset Fact → ℚ := fun C => aggQuery p (C ∪ I.exo) - aggQuery p I.exo
  ∑ C ∈ (P.erase I.fact).powerset,
    ((C.card.factorial * (P.card - C.card - 1).factorial : ℕ) / (P.card.factorial : ℚ)) *
      (ν (insert I.fact C) - ν C)

/-- Code of an integer as a natural number: `z ↦ 2z` for `z ≥ 0`, `z ↦ 2|z| − 1` for `z < 0`. -/
def intCode (z : ℤ) : ℕ := if 0 ≤ z then 2 * z.toNat else 2 * z.natAbs - 1

/-- Code of a rational number `n/d` in lowest terms (`d > 0`) as the natural number
`Nat.pair (intCode n) d`. -/
def ratCode (r : ℚ) : ℕ := Nat.pair (intCode r.num) r.den

/-- The number asked for: the code of `Shapley(f, α ∘ τ ∘ Q)[D]`, and `0` on illegal inputs. -/
def count (p : Param) (I : Instance) : ℕ :=
  if Valid p I then ratCode (shapley p I) else 0

end Problem
