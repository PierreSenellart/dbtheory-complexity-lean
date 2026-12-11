import Mathlib

/-!
# Shapley value of a fact for the aggregate query `Dup ∘ τ ∘ Q`

Formalization of the family of counting problems of Theorem 6.1, item 2, of
"Tractability Frontiers of the Shapley Value for Aggregate Conjunctive Queries"
(Standke, Kimelfeld): for a fixed schema `S`, a fixed CQ `Q` without self-joins that is
not sq-hierarchical, and a fixed value function `τ` localized on an atom of `Q`, the input
is a database `D = Dⁿ ∪ Dˣ` (endogenous and exogenous facts) and a fact `f ∈ Dⁿ`, and the
output is `Shapley(f, Dup ∘ τ ∘ Q)[D]`, represented by the natural number
`Shapley(f, Dup ∘ τ ∘ Q)[D] · |Dⁿ|!`.
-/

open Turing

namespace Problem

/-! ## Constants, terms, atoms, conjunctive queries -/

/-- A term of a CQ atom: a variable (named by a natural number) or a constant
(constants are integers). -/
inductive Term
  | var (v : ℕ)
  | const (c : ℤ)
  deriving DecidableEq

/-- An atom `R(z₁, …, zₖ)`: a relation name (a natural number) and a sequence of terms. -/
structure Atom where
  rel : ℕ
  args : List Term
  deriving DecidableEq

/-- A conjunctive query `Q(x̄) ← R₁(z̄₁), …, R_q(z̄_q)`: the head `x̄` is a sequence of
variables and the body is the list of atoms. -/
structure CQ where
  head : List ℕ
  body : List Atom
  deriving DecidableEq

/-- A fact `R(a₁, …, aₖ)`: a relation name and a sequence of constants. -/
structure Fact where
  rel : ℕ
  args : List ℤ
  deriving DecidableEq

/-- The image of a term under an assignment `h` of constants to variables
(constants are left unchanged). -/
def Term.eval (h : ℕ → ℤ) : Term → ℤ
  | .var v => h v
  | .const c => c

/-- The variable of a term, if it is a variable. -/
def Term.varOf : Term → Option ℕ
  | .var v => some v
  | .const _ => none

/-- The fact `R(h(z̄))` obtained from the atom `R(z̄)` by replacing every variable `y` by `h(y)`. -/
def Atom.inst (h : ℕ → ℤ) (a : Atom) : Fact := ⟨a.rel, a.args.map (Term.eval h)⟩

namespace CQ

variable (Q : CQ)

/-- The arity `ar(Q)` of the query: the length of its head. -/
def arity : ℕ := Q.head.length

/-- The variables occurring in the body of `Q`. -/
def bodyVars : Finset ℕ := (Q.body.flatMap (fun a => a.args.filterMap Term.varOf)).toFinset

/-- `vars(Q)`: all variables occurring in the head or in the body. -/
def vars : Finset ℕ := Q.head.toFinset ∪ Q.bodyVars

/-- `atoms(Q, x)`: the atoms of `Q` in which the variable `x` occurs, given by their
positions in the body. -/
def atomsOf (x : ℕ) : Finset (Fin Q.body.length) :=
  Finset.univ.filter (fun i => Term.var x ∈ (Q.body.get i).args)

/-- `Q` has no self-joins: no relation name is repeated in the body. -/
def NoSelfJoins : Prop := (Q.body.map Atom.rel).Nodup

/-- Every head variable occurs in the body (so that `Q(D)` is a finite relation). -/
def Safe : Prop := ∀ v ∈ Q.head, v ∈ Q.bodyVars

/-- `Q` is all-hierarchical: for all variables `x, y`, `atoms(Q,x) ⊆ atoms(Q,y)`, or
`atoms(Q,y) ⊆ atoms(Q,x)`, or the two sets are disjoint. -/
def IsAllHierarchical : Prop :=
  ∀ x ∈ Q.vars, ∀ y ∈ Q.vars,
    Q.atomsOf x ⊆ Q.atomsOf y ∨ Q.atomsOf y ⊆ Q.atomsOf x ∨ Disjoint (Q.atomsOf x) (Q.atomsOf y)

/-- `Q` is sq-hierarchical (Section 6): `Q` is all-hierarchical and, for all variables
`x, y`, if `atoms(Q,x) ⊊ atoms(Q,y)` then `x` is existential (not in the head). -/
def IsSqHierarchical : Prop :=
  Q.IsAllHierarchical ∧
    ∀ x ∈ Q.vars, ∀ y ∈ Q.vars, Q.atomsOf x ⊂ Q.atomsOf y → x ∉ Q.head

/-- `h` is a homomorphism from `Q` to the database `D`: for every atom `R(z̄)` of `Q`,
the fact `R(h(z̄))` is in `D`. (Only the values of `h` on `vars(Q)` matter.) -/
def IsHom (D : Finset Fact) (h : ℕ → ℤ) : Prop := ∀ a ∈ Q.body, a.inst h ∈ D

instance (D : Finset Fact) (h : ℕ → ℤ) : Decidable (Q.IsHom D h) := by
  unfold IsHom; infer_instance

/-- The answer tuple `h(x̄)`. -/
def headTuple (h : ℕ → ℤ) : Fin Q.arity → ℤ := fun i => h (Q.head.get i)

/-- `Q(D) := {h(x̄) | h ∈ Hom(Q, D)}`, as in the paper. -/
def answers (D : Finset Fact) : Set (Fin Q.arity → ℤ) :=
  {t | ∃ h, Q.IsHom D h ∧ Q.headTuple h = t}

/-- The value function `τ : Const^{ar(Q)} → ℚ` is localized on the atom `a` of `Q`:
for all databases `D₁, D₂` and homomorphisms `h₁ ∈ Hom(Q,D₁)`, `h₂ ∈ Hom(Q,D₂)`,
if `h₁(z̄) = h₂(z̄)` (where `z̄` is the term sequence of `a`) then `τ(h₁(x̄)) = τ(h₂(x̄))`. -/
def IsLocalizedOn (τ : (Fin Q.arity → ℤ) → ℚ) (a : Atom) : Prop :=
  ∀ (D₁ D₂ : Finset Fact) (h₁ h₂ : ℕ → ℤ), Q.IsHom D₁ h₁ → Q.IsHom D₂ h₂ →
    a.args.map (Term.eval h₁) = a.args.map (Term.eval h₂) →
    τ (Q.headTuple h₁) = τ (Q.headTuple h₂)

/-- `τ` is localized: it is localized on some atom of `Q`. -/
def IsLocalized (τ : (Fin Q.arity → ℤ) → ℚ) : Prop := ∃ a ∈ Q.body, Q.IsLocalizedOn τ a

end CQ

/-! ## Cases and fixed part -/

/-- The cases of the result: the CQs without self-joins that are not sq-hierarchical
(with every head variable occurring in the body). -/
structure Case where
  query : CQ
  noSelfJoins : query.NoSelfJoins
  safe : query.Safe
  notSqHierarchical : ¬ query.IsSqHierarchical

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

/-- The fixed part: a schema `S` (the relation name `i` has arity `schema[i]`), a case
(the CQ `Q`), with `Q` a CQ over `S`, and a value function `τ` localized on an atom of `Q`. -/
structure Param where
  schema : List ℕ
  case : Case
  overSchema : ∀ a ∈ case.query.body, schema[a.rel]? = some a.args.length
  τ : (Fin case.query.arity → ℤ) → ℚ
  localized : case.query.IsLocalized τ
  efficient : IsEfficientlyComputable τ

/-- The case of a value of the fixed part: its query. -/
def caseOf (p : Param) : Case := p.case

/-! ## Instances -/

/-- The measured part of the input: the endogenous facts `Dⁿ`, the exogenous facts `Dˣ`,
and the fact `f` whose Shapley value is asked for. -/
structure Instance where
  endo : Finset Fact
  exo : Finset Fact
  fact : Fact

/-- Size of an integer: length of the binary representation of its absolute value, plus
a sign bit. -/
def intSize (z : ℤ) : ℕ := Nat.size z.natAbs + 1

/-- Size of a fact: size of the relation name plus the sizes of its constants. -/
def factSize (g : Fact) : ℕ := (Nat.size g.rel + 1) + (g.args.map intSize).sum

/-- Size of an instance: total size of all facts of `Dⁿ`, `Dˣ`, and of `f`. -/
def size (I : Instance) : ℕ :=
  (∑ g ∈ I.endo, factSize g) + (∑ g ∈ I.exo, factSize g) + factSize I.fact

/-! ## Semantics -/

/-- A fact is over the schema `S`: its relation name is in `S`, with the right arity. -/
def Fact.OverSchema (S : List ℕ) (g : Fact) : Prop := S[g.rel]? = some g.args.length

instance (S : List ℕ) (g : Fact) : Decidable (g.OverSchema S) := by
  unfold Fact.OverSchema; infer_instance

/-- The active domain of a database: the constants occurring in its facts. -/
def adom (D : Finset Fact) : Finset ℤ := D.biUnion (fun g => g.args.toFinset)

namespace CQ

variable (Q : CQ)

/-- Extension of an assignment of `vars(Q)` to all variable names (by `0`). -/
def extend (g : Q.vars → ℤ) (v : ℕ) : ℤ := if hv : v ∈ Q.vars then g ⟨v, hv⟩ else 0

/-- `Q(D)` as a finite set, computed by ranging over the assignments of `vars(Q)` to
constants of the active domain of `D`; `answersFin_eq` shows that it is `Q(D)`. -/
def answersFin (D : Finset Fact) : Finset (Fin Q.arity → ℤ) :=
  ((Fintype.piFinset (fun _ : Q.vars => adom D)).filter (fun g => Q.IsHom D (Q.extend g))).image
    (fun g => Q.headTuple (Q.extend g))

lemma mem_bodyVars {v : ℕ} : v ∈ Q.bodyVars ↔ ∃ a ∈ Q.body, Term.var v ∈ a.args := by
  unfold bodyVars
  simp only [List.mem_toFinset, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, t, ht, htv⟩
    cases t with
    | var w => cases htv; exact ⟨a, ha, ht⟩
    | const c => cases htv
  · rintro ⟨a, ha, ht⟩
    exact ⟨a, ha, Term.var v, ht, rfl⟩

lemma eval_extend (h : ℕ → ℤ) (a : Atom) (ha : a ∈ Q.body) :
    a.inst (Q.extend (fun v => h v.1)) = a.inst h := by
  unfold Atom.inst
  congr 1
  apply List.map_congr_left
  intro t ht
  cases t with
  | const c => rfl
  | var w =>
    have hw : w ∈ Q.vars := Finset.mem_union_right _ ((Q.mem_bodyVars).2 ⟨a, ha, ht⟩)
    simp [Term.eval, extend, hw]

/-- The computed set `answersFin Q D` is `Q(D)`. -/
lemma answersFin_eq (hQ : Q.Safe) (D : Finset Fact) :
    (Q.answersFin D : Set (Fin Q.arity → ℤ)) = Q.answers D := by
  ext t
  simp only [answersFin, Finset.coe_image, Finset.coe_filter, Set.mem_image, Set.mem_ofPred_eq,
    answers]
  constructor
  · rintro ⟨g, ⟨_, hg⟩, rfl⟩
    exact ⟨_, hg, rfl⟩
  · rintro ⟨h, hh, rfl⟩
    have hext : ∀ a ∈ Q.body, a.inst (Q.extend (fun v => h v.1)) = a.inst h :=
      fun a ha => Q.eval_extend h a ha
    refine ⟨fun v => h v.1, ⟨?_, ?_⟩, ?_⟩
    · rw [Fintype.mem_piFinset]
      rintro ⟨v, hv⟩
      have hb : v ∈ Q.bodyVars := by
        rcases Finset.mem_union.1 hv with hv | hv
        · exact hQ v (List.mem_toFinset.1 hv)
        · exact hv
      obtain ⟨a, ha, hva⟩ := (Q.mem_bodyVars).1 hb
      unfold adom
      rw [Finset.mem_biUnion]
      refine ⟨a.inst h, hh a ha, ?_⟩
      simp only [Atom.inst, List.mem_toFinset, List.mem_map]
      exact ⟨Term.var v, hva, rfl⟩
    · intro a ha
      rw [hext a ha]
      exact hh a ha
    · funext i
      have hv : Q.head.get i ∈ Q.vars :=
        Finset.mem_union_left _ (List.mem_toFinset.2 (List.get_mem _ _))
      simp [headTuple, extend, hv]

lemma answersFin_mono (hQ : Q.Safe) {D D' : Finset Fact} (hD : D ⊆ D') :
    Q.answersFin D ⊆ Q.answersFin D' := by
  rw [← Finset.coe_subset, answersFin_eq Q hQ, answersFin_eq Q hQ]
  rintro t ⟨h, hh, rfl⟩
  exact ⟨h, fun a ha => hD (hh a ha), rfl⟩

end CQ

/-- The aggregate function has-duplicates on a finite bag:
`Dup(B) = 1` if some element has multiplicity at least two, and `0` otherwise. -/
def dup (B : Multiset ℚ) : ℕ := if ∃ a ∈ B.toFinset, 2 ≤ B.count a then 1 else 0

/-- `A(D) = Dup({{τ(t) | t ∈ Q(D)}})` for the aggregate query `A = Dup ∘ τ ∘ Q`. -/
def aggValue (p : Param) (D : Finset Fact) : ℕ :=
  dup ((p.case.query.answersFin D).val.map p.τ)

/-- The utility of a coalition `C ⊆ Dⁿ`: `ν(C) = A(C ∪ Dˣ) − A(Dˣ)`. -/
def utility (p : Param) (Dx C : Finset Fact) : ℚ :=
  (aggValue p (C ∪ Dx) : ℚ) - aggValue p Dx

/-- `Shapley(f, A)[D]` (Equation (1)), with players `Dⁿ` and utility `ν`:
`∑_{C ⊆ Dⁿ \ {f}} |C|! (|Dⁿ| − |C| − 1)! / |Dⁿ|! · (ν(C ∪ {f}) − ν(C))`. -/
def shapley (p : Param) (Dn Dx : Finset Fact) (f : Fact) : ℚ :=
  ∑ C ∈ (Dn.erase f).powerset,
    ((C.card.factorial * (Dn.card - C.card - 1).factorial : ℕ) / (Dn.card.factorial : ℕ) : ℚ) *
      (utility p Dx (insert f C) - utility p Dx C)

/-- The input is well formed: all facts are over the schema, `Dⁿ` and `Dˣ` are disjoint,
and `f ∈ Dⁿ`. -/
def Valid (p : Param) (I : Instance) : Prop :=
  (∀ g ∈ I.endo, g.OverSchema p.schema) ∧ (∀ g ∈ I.exo, g.OverSchema p.schema) ∧
    Disjoint I.endo I.exo ∧ I.fact ∈ I.endo

instance (p : Param) (I : Instance) : Decidable (Valid p I) := by
  unfold Valid; infer_instance

/-- The number asked for: `Shapley(f, Dup ∘ τ ∘ Q)[D] · |Dⁿ|!` on a well-formed input
(see `count_eq`), and `0` otherwise. -/
def count (p : Param) (I : Instance) : ℕ :=
  if Valid p I then
    (⌊shapley p I.endo I.exo I.fact * (I.endo.card.factorial : ℚ)⌋).toNat
  else 0

/-! ## The count determines the Shapley value -/

lemma dup_mono {B B' : Multiset ℚ} (h : B ≤ B') : dup B ≤ dup B' := by
  unfold dup
  split_ifs with h1 h2
  · exact le_rfl
  · obtain ⟨a, ha, hc⟩ := h1
    rw [Multiset.mem_toFinset] at ha
    exact absurd ⟨a, Multiset.mem_toFinset.2 (Multiset.mem_of_le h ha),
      hc.trans (Multiset.count_le_of_le a h)⟩ h2
  · exact Nat.zero_le _
  · exact le_rfl

lemma aggValue_mono (p : Param) {D D' : Finset Fact} (h : D ⊆ D') :
    aggValue p D ≤ aggValue p D' := by
  unfold aggValue
  apply dup_mono
  apply Multiset.map_le_map
  exact Finset.val_le_iff.2 (p.case.query.answersFin_mono p.case.safe h)

/-- On a well-formed input, `count = Shapley(f, Dup ∘ τ ∘ Q)[D] · |Dⁿ|!`. -/
lemma count_eq (p : Param) (I : Instance) (hI : Valid p I) :
    (count p I : ℚ) = shapley p I.endo I.exo I.fact * (I.endo.card.factorial : ℚ) := by
  set n := I.endo.card
  set N : ℕ := ∑ C ∈ (I.endo.erase I.fact).powerset,
    (C.card.factorial * (n - C.card - 1).factorial) *
      (aggValue p (insert I.fact C ∪ I.exo) - aggValue p (C ∪ I.exo)) with hN
  have key : shapley p I.endo I.exo I.fact * (n.factorial : ℚ) = (N : ℚ) := by
    unfold shapley utility
    rw [Finset.sum_mul, hN, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro C _
    have hmono : aggValue p (C ∪ I.exo) ≤ aggValue p (insert I.fact C ∪ I.exo) :=
      aggValue_mono p (Finset.union_subset_union (Finset.subset_insert _ _) le_rfl)
    have hfac : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    push_cast [Nat.cast_sub hmono]
    field_simp
    ring
  have hc : count p I = (⌊(N : ℚ)⌋).toNat := by
    unfold count
    simp only [hI, ite_true]
    rw [key]
  rw [key, hc]
  simp

end Problem
