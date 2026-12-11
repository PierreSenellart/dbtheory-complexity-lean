import Proof.Read
import DescriptiveComplexity.FixedPointHorn

/-!
# The FO(LFP) definition of `WhyMinimal_PT[Q]` (upper bound, Section 4.1)

By `WhyMin.isYes_iff`, a well-formed instance is a yes-instance iff its input conditions hold,
`R(t̄)` is derivable from `D'`, and for no `α ∈ D'` it is derivable from `D' \ {α}`. All these
derivability questions are answered by one simultaneous inductive definition: for each
intensional predicate `Q` and each `o ∈ {none} ∪ edb(Σ)`, a relation variable `X[o, Q]` of arity
`ar(o) + ar(Q)`, with `X[o, Q](ā, ū)` meaning that `Q(ū)` is derivable from
`D' \ {o(ā)}` (from `D'` itself when `o = none`). Each Datalog rule gives one Horn rule per `o`:
its intensional body atoms become relation variables, its extensional body atoms become a guard
reading `D'` and excluding the removed fact.
-/

namespace WhyMin.Mem
open Problem Spec FirstOrder Language Structure DescriptiveComplexity

variable (q : Param)

/-- The intensional predicates, as a finite set. -/
def idbF : Finset Pred := q.program.image fun r => r.head.pred

theorem mem_idbF {p : Pred} : p ∈ idbF q ↔ p ∈ idb q.program := by
  simp [idbF, idb]

/-- Extensional predicates. -/
abbrev EP := {p // p ∈ edbF q.program}
/-- Intensional predicates. -/
abbrev IP := {p // p ∈ idbF q}

/-- The arity of the removed fact. -/
@[reducible] def remAr : Option (EP q) → ℕ
  | none => 0
  | some p => p.1.arity

/-- A bound on the arities of extensional predicates. -/
def Mx : ℕ := (edbF q.program).sup Pred.arity

/-- A bound on the variables of a rule. -/
def varSum (r : Rule) : ℕ := ((r.head :: r.body).map fun a => a.args.sum).sum

/-- A strict bound on the variables of the program. -/
def V : ℕ := q.program.sup varSum + 1

/-- The number of first-order variables of the Horn rules: `Mx` for the removed fact, then one
per variable of the program. -/
def K : ℕ := Mx q + V q

theorem K_pos : 0 < K q := by unfold K V; omega

/-- The first-order variable for the program variable `x`. -/
def vIdx (x : ℕ) : Fin (K q) := ⟨(Mx q + x) % K q, Nat.mod_lt _ (K_pos q)⟩

/-- The first-order variable for the `j`-th position of the removed fact. -/
def rIdx (j : ℕ) : Fin (K q) := ⟨j % K q, Nat.mod_lt _ (K_pos q)⟩

/-- The block of relation variables `X[o, Q]`. -/
@[reducible] def blk : SOBlock where
  ι := Option (EP q) × IP q
  arity i := remAr q i.1 + i.2.1.arity

/-- The ordered vocabulary. -/
abbrev RL : Language := (L q).sum Language.order

/-- The vocabulary of the output sentence. -/
abbrev LL : Language := (RL q).sum (blk q).lang

/-- An input symbol in the ordered vocabulary. -/
abbrev rl {n : ℕ} (R : (L q).Relations n) : (RL q).Relations n := Sum.inl R

/-- An input symbol in the output vocabulary. -/
abbrev ll {n : ℕ} (R : (L q).Relations n) : (LL q).Relations n := Sum.inl (Sum.inl R)

/-- A relation variable in the output vocabulary. -/
abbrev xv (i : (blk q).ι) : (LL q).Relations ((blk q).arity i) := Sum.inr ⟨i, rfl⟩

/-- The argument map of `X[o, Q](rem, args)`. -/
def argMap (o : Option (EP q)) (n : ℕ) (args : List ℕ) : Fin (remAr q o + n) → Fin (K q) :=
  fun j => if j.val < remAr q o then rIdx q j.val else vIdx q (args.getD (j.val - remAr q o) 0)

/-- The atom `X[o, Q](rem, args)`. -/
def mkAtom (o : Option (EP q)) (Q : IP q) (args : List ℕ) : SOAtom (blk q) (K q) :=
  ⟨(o, Q), argMap q o Q.1.arity args⟩

/-! ### Finite connectives -/

section Conn
variable {L' : FirstOrder.Language.{0, 0}} {α : Type}

/-- Finite conjunction. -/
def conj : List (L'.Formula α) → L'.Formula α
  | [] => ⊤
  | φ :: l => φ ⊓ conj l

/-- Finite disjunction. -/
def disj : List (L'.Formula α) → L'.Formula α
  | [] => ⊥
  | φ :: l => φ ⊔ disj l

variable {M : Type} [L'.Structure M] {v : α → M}

theorem realize_conj (l : List (L'.Formula α)) : (conj l).Realize v ↔ ∀ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [conj]
  | cons φ l ih => simp [conj, ih]

theorem realize_disj (l : List (L'.Formula α)) : (disj l).Realize v ↔ ∃ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [disj]
  | cons φ l ih => simp [disj, ih]

theorem realize_conj_map {β : Type} (f : β → L'.Formula α) (l : List β) :
    (conj (l.map f)).Realize v ↔ ∀ j ∈ l, (f j).Realize v := by
  rw [realize_conj]; simp

theorem realize_disj_map {β : Type} (f : β → L'.Formula α) (l : List β) :
    (disj (l.map f)).Realize v ↔ ∃ j ∈ l, (f j).Realize v := by
  rw [realize_disj]; simp

end Conn

/-! ### The rules -/

/-- `P(x̄)` holds in `D'`, `x̄` the variables of the program variables `args`. -/
noncomputable def subF (p : Pred) (hp : p ∈ edbF q.program) (args : List ℕ) :
    (RL q).Formula (Fin (K q)) :=
  Relations.formula (rl q (factRel q .sub p hp)) fun j => Term.var (vIdx q (args.getD j 0))

/-- The fact of the atom `a` is not the removed fact. -/
noncomputable def notRem (o : Option (EP q)) (a : Atom) : (RL q).Formula (Fin (K q)) :=
  match o with
  | none => ⊤
  | some P => if a.pred = P.1 then ∼(conj ((List.finRange P.1.arity).map fun j : Fin P.1.arity =>
        Term.equal (Term.var (vIdx q (a.args.getD j.val 0))) (Term.var (rIdx q j.val)))) else ⊤

open Classical in
/-- The guard contributed by a body atom: nothing for an intensional atom; for an extensional
one, that its fact is in `D'` and is not the removed fact. -/
noncomputable def atomGuard (o : Option (EP q)) (a : Atom) : (RL q).Formula (Fin (K q)) :=
  if a.pred ∈ idbF q then ⊤ else
    if h : a.pred ∈ edbF q.program then subF q a.pred h a.args ⊓ notRem q o a else ⊥

/-- The relation-variable atoms of a body. -/
def bodyAtoms (o : Option (EP q)) (body : List Atom) : List (SOAtom (blk q) (K q)) :=
  body.filterMap fun a => if h : a.pred ∈ idbF q then some (mkAtom q o ⟨a.pred, h⟩ a.args) else none

/-- The Horn rule of the Datalog rule `r` for the removed predicate `o`. -/
noncomputable def clause (r : Rule) (o : Option (EP q)) : HornClause (RL q) (blk q) (K q) where
  guard := conj (r.body.map (atomGuard q o))
  body := bodyAtoms q o r.body
  head := if h : r.head.pred ∈ idbF q then some (mkAtom q o ⟨r.head.pred, h⟩ r.head.args) else none

/-- All values of `o`. -/
noncomputable def opts : List (Option (EP q)) := (Finset.univ : Finset (Option (EP q))).toList

/-- The rules. -/
noncomputable def rules : List (HornClause (RL q) (blk q) (K q)) :=
  q.program.toList.flatMap fun r => (opts q).map (clause q r)

/-! ### The output sentence -/

/-- Well-formedness. -/
noncomputable def wfF : (LL q).Sentence :=
  ∼(Relations.formula (ll q (badRel q)) ![]) ⊓
    Formula.iExsUnique (Fin q.answer.arity)
      (Relations.formula (ll q (tupRel q)) fun j => Term.var (Sum.inr j))

/-- `D' ⊆ D`. -/
noncomputable def subInDbF : (LL q).Sentence :=
  conj ((edbF q.program).attach.toList.map fun P =>
    Formula.iAlls (Fin P.1.arity)
      ((Relations.formula (ll q (factRel q .sub P.1 P.2)) fun j => Term.var (Sum.inr j)).imp
        (Relations.formula (ll q (factRel q .db P.1 P.2)) fun j => Term.var (Sum.inr j))))

/-- The variable `y` holds a constant of `dom(D)`. -/
noncomputable def inDomF {β : Type} (y : β) : (LL q).Formula β :=
  disj ((edbF q.program).attach.toList.flatMap fun P => (List.finRange P.1.arity).map fun j =>
    Formula.iExs (Fin P.1.arity)
      ((Relations.formula (ll q (factRel q .db P.1 P.2)) fun i => Term.var (Sum.inr i)) ⊓
        Term.equal (Term.var (Sum.inr j)) (Term.var (Sum.inl y))))

/-- `t̄ ∈ dom(D)^{ar(R)}`. -/
noncomputable def tupDomF : (LL q).Sentence :=
  Formula.iAlls (Fin q.answer.arity)
    ((Relations.formula (ll q (tupRel q)) fun j => Term.var (Sum.inr j)).imp
      (conj ((List.finRange q.answer.arity).map fun i => inDomF q (Sum.inr i))))

/-- The answer predicate, as an intensional predicate. -/
@[reducible] def RQ : IP q := ⟨q.answer, (mem_idbF q).mpr q.answer_idb⟩

/-- `R(t̄)` is derivable from `D'` and from no `D' \ {α}`. -/
noncomputable def mainF : (LL q).Sentence :=
  Formula.iExs (Fin q.answer.arity)
    ((Relations.formula (ll q (tupRel q)) fun j => Term.var (Sum.inr j)) ⊓
      Relations.formula (xv q (none, RQ q))
        (Fin.append (fun j : Fin 0 => j.elim0) fun j => Term.var (Sum.inr j)) ⊓
      conj ((edbF q.program).attach.toList.map fun P =>
        Formula.iAlls (Fin P.1.arity)
          ((Relations.formula (ll q (factRel q .sub P.1 P.2)) fun j => Term.var (Sum.inr j)).imp
            ∼(Relations.formula (xv q (some P, RQ q))
              (Fin.append (fun j => Term.var (Sum.inr j))
                fun j => Term.var (Sum.inl (Sum.inr j)))))))

/-- The output sentence. -/
noncomputable def out : (LL q).Sentence := wfF q ⊓ subInDbF q ⊓ tupDomF q ⊓ mainF q

/-- The FO(LFP) definition. -/
noncomputable def lfpDef : LFPDef (L q) := ⟨blk q, K q, rules q, out q⟩

end WhyMin.Mem
