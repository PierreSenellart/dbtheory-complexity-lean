import Proof.Red.Basic
import Proof.HFSem

/-!
# The reduction to hyperflows: the interpretation
-/

set_option linter.unusedSectionVars false

namespace Proof.Red

open FirstOrder Language Structure DescriptiveComplexity Problem

variable {q : Param}

/-! ### Rules, atoms and predicates -/

/-- The rule of index `i`. -/
def ruleOf (i : Fin q.query.prog.length) : Rule := q.query.prog.get i

/-- The number of variables of the rule of index `i`. -/
def nvar (i : Fin q.query.prog.length) : ℕ := (varsOf (ruleOf i)).length

/-- The index of a variable among the variables of a rule. -/
def vix (σ : Rule) (x : ℕ) : ℕ := (varsOf σ).idxOf x

theorem edbL_get_isEdb (k : Fin (edbL q).length) : Spec.IsEdb q ((edbL q).get k) := by
  have h := List.get_mem (edbL q) k
  simp only [edbL, List.mem_dedup] at h
  exact Spec.mem_edbList.mp h

/-! ### More formula builders -/

section Builders

variable {α : Type}

/-- A `db P` atom. -/
def dbAtF (P : Pred) (h : Spec.IsEdb q P) (xs : Fin P.arity → α) : (Lq q).Formula α :=
  symF (Spec.Sym.db P h) xs

/-- A `bag P` atom. -/
def bagAtF (P : Pred) (h : Spec.IsEdb q P) (e : α) (xs : Fin P.arity → α) :
    (Lq q).Formula α :=
  symF (Spec.Sym.bag P h) (Fin.cons e xs)

/-- An `ans` atom. -/
def ansAtF (xs : Fin q.query.ans.arity → α) : (Lq q).Formula α := symF Spec.Sym.ans xs

/-- `z` is in the active domain. -/
noncomputable def inDomF (z : α) : (Lq q).Formula α :=
  Formula.iSup fun k : Fin (edbL q).length =>
    Formula.iSup fun j : Fin ((edbL q).get k).arity =>
      Formula.iExs (Fin ((edbL q).get k).arity)
        (dbAtF ((edbL q).get k) (edbL_get_isEdb k) (fun t => Sum.inr t) ⊓
          eqF (Sum.inr j) (Sum.inl z))

/-- The coordinates, in a hyperedge `x` of the rule `σ`, of the arguments of the atom `a`. -/
def atomCoords (σ : Rule) (a : RAtom) (x : Fin (dimq q) → α) (n : ℕ) : Fin n → α :=
  fun t => x (ix (vix σ (a.args.getD t 0)))

/-- `x` is a hyperedge of the rule `i`: canonical, with values in the active domain, and with
its extensional atoms in the database. -/
noncomputable def validF (i : Fin q.query.prog.length) (x : Fin (dimq q) → α) :
    (Lq q).Formula α :=
  canonF x (nvar i) ⊓
    ((Formula.iInf fun c : Fin (dimq q) => if c.val < nvar i then inDomF (x c) else ⊤) ⊓
      (Formula.iInf fun j : Fin (ruleOf i).body.length =>
        if h : Spec.IsEdb q ((ruleOf i).body.get j).pred then
          dbAtF _ h (atomCoords (ruleOf i) ((ruleOf i).body.get j) x _)
        else ⊤))

/-- The point `y` has as coordinates the instantiated arguments of the atom `a`. -/
noncomputable def matchF (σ : Rule) (a : RAtom) (x y : Fin (dimq q) → α) : (Lq q).Formula α :=
  Formula.iInf fun t : Fin (dimq q) =>
    if t.val < a.args.length then eqF (y t) (x (ix (vix σ (a.args.getD t 0)))) else ⊤

/-- The lifted well-formedness sentence. -/
noncomputable def wfLiftF : (Lq q).Formula α :=
  ((LHom.sumInl : Spec.L q →ᴸ Lq q).onSentence (Spec.wfSentence q)).relabel Empty.elim

/-- No element is foreign. -/
noncomputable def noForeignF : (Lq q).Formula α :=
  Formula.iAlls Unit (∼(foreignF (Sum.inr ())))

/-- `ans` has exactly one tuple. -/
noncomputable def ansOneF : (Lq q).Formula α :=
  Formula.iExs (Fin q.query.ans.arity)
    (ansAtF (fun s => Sum.inr s) ⊓
      Formula.iAlls (Fin q.query.ans.arity)
        ((ansAtF (fun s => Sum.inr s)).imp
          (Formula.iInf fun s => eqF (Sum.inr s) (Sum.inl (Sum.inr s)))))

/-- The tuples of `ans` are in the active domain. -/
noncomputable def ansDomF : (Lq q).Formula α :=
  Formula.iAlls (Fin q.query.ans.arity)
    ((ansAtF (fun s => Sum.inr s)).imp (Formula.iInf fun s => inDomF (Sum.inr s)))

/-- The bag is a bag of facts of the database with positive multiplicities, given by a
function. -/
noncomputable def bagOKF : (Lq q).Formula α :=
  Formula.iInf fun k : Fin (edbL q).length =>
    Formula.iAlls (Fin (((edbL q).get k).arity + 1))
      ((bagAtF _ (edbL_get_isEdb k) (Sum.inr 0) (fun s => Sum.inr s.succ)).imp
        (dbAtF _ (edbL_get_isEdb k) (fun s => Sum.inr s.succ) ⊓
          (Formula.iExs Unit (bitF (Sum.inl (Sum.inr 0)) (Sum.inr ())) ⊓
            Formula.iAlls Unit
              ((bagAtF _ (edbL_get_isEdb k) (Sum.inr ()) (fun s => Sum.inl (Sum.inr s.succ))).imp
                (Formula.iAlls Unit
                  ((bitF (Sum.inl (Sum.inl (Sum.inr 0))) (Sum.inr ())).iff
                    (bitF (Sum.inl (Sum.inr ())) (Sum.inr ()))))))))

/-- The guard: the conditions on the input that do not involve proof trees. -/
noncomputable def guardF : (Lq q).Formula α :=
  wfLiftF ⊓ (noForeignF ⊓ (ansOneF ⊓ (ansDomF ⊓ bagOKF)))

end Builders

/-! ### The interpretation -/

/-- The coordinates of the `a`-th argument. -/
abbrev co {n : ℕ} (a : Fin n) : Fin (dimq q) → Fin n × Fin (dimq q) := fun c => (a, c)

/-- The defining formula of `ord`. -/
noncomputable def ordForm (t : Fin 2 → Tg q) : (Lq q).Formula (Fin 2 × Fin (dimq q)) :=
  if (t 0).idx < (t 1).idx then ⊤ else if t 0 = t 1 then lexF (co 0) (co 1) else ⊥

/-- The defining formula of `posn`. -/
noncomputable def posnForm (t : Fin 1 → Tg q) : (Lq q).Formula (Fin 1 × Fin (dimq q)) :=
  match t 0 with
  | .posLow => posnF (0, ix 0) ⊓ canonF (co 0) 1
  | .posHigh => ⊤
  | _ => ⊥

/-- The defining formula of `bit`. -/
noncomputable def bitForm (t : Fin 2 → Tg q) : (Lq q).Formula (Fin 2 × Fin (dimq q)) :=
  match t 0, t 1 with
  | .fact k, .posLow =>
    canonF (co 0) ((edbL q).get k).arity ⊓ (canonF (co 1) 1 ⊓ (posnF (1, ix 0) ⊓
      Formula.iExs Unit (bagAtF _ (edbL_get_isEdb k) (Sum.inr ())
        (fun s => Sum.inl (0, ix s)) ⊓ bitF (Sum.inr ()) (Sum.inl (1, ix 0)))))
  | _, _ => ⊥

/-- The defining formula of `one`. -/
noncomputable def oneForm (t : Fin 1 → Tg q) : (Lq q).Formula (Fin 1 × Fin (dimq q)) :=
  match t 0 with
  | .root => canonF (co 0) 0 ⊓ guardF
  | _ => ⊥

/-- The defining formula of `src`. -/
noncomputable def srcForm (t : Fin 2 → Tg q) : (Lq q).Formula (Fin 2 × Fin (dimq q)) :=
  match t 0, t 1 with
  | .edge i, .node k =>
    if (idbL q).get k = (ruleOf i).head.pred then
      validF i (co 0) ⊓ (canonF (co 1) ((idbL q).get k).arity ⊓
        matchF (ruleOf i) (ruleOf i).head (co 0) (co 1))
    else ⊥
  | _, _ => ⊥

/-- The defining formula of `pe`. -/
noncomputable def peForm (t : Fin 2 → Tg q) : (Lq q).Formula (Fin 2 × Fin (dimq q)) :=
  match t 0, t 1 with
  | .port i j, .edge i' =>
    if i = i' ∧ j.val < (ruleOf i).body.length then
      validF i (co 1) ⊓ Formula.iInf fun c : Fin (dimq q) => eqF (0, c) (1, c)
    else ⊥
  | _, _ => ⊥

/-- The defining formula of `pt`. -/
noncomputable def ptForm (t : Fin 2 → Tg q) : (Lq q).Formula (Fin 2 × Fin (dimq q)) :=
  match t 0, t 1 with
  | .port i j, .node k =>
    if h : j.val < (ruleOf i).body.length then
      if idb q.query.prog ((ruleOf i).body.get ⟨j, h⟩).pred ∧
          (idbL q).get k = ((ruleOf i).body.get ⟨j, h⟩).pred then
        validF i (co 0) ⊓ (canonF (co 1) ((idbL q).get k).arity ⊓
          matchF (ruleOf i) ((ruleOf i).body.get ⟨j, h⟩) (co 0) (co 1))
      else ⊥
    else ⊥
  | .root, .node k =>
    if (idbL q).get k = q.query.ans then
      canonF (co 0) 0 ⊓ (guardF ⊓ (canonF (co 1) q.query.ans.arity ⊓
        ansAtF (fun s => (1, ix s))))
    else ⊥
  | _, _ => ⊥

/-- The defining formula of `lf`. -/
noncomputable def lfForm (t : Fin 2 → Tg q) : (Lq q).Formula (Fin 2 × Fin (dimq q)) :=
  match t 0, t 1 with
  | .port i j, .fact k =>
    if h : j.val < (ruleOf i).body.length then
      if ¬ idb q.query.prog ((ruleOf i).body.get ⟨j, h⟩).pred ∧
          (edbL q).get k = ((ruleOf i).body.get ⟨j, h⟩).pred then
        validF i (co 0) ⊓ (canonF (co 1) ((edbL q).get k).arity ⊓
          matchF (ruleOf i) ((ruleOf i).body.get ⟨j, h⟩) (co 0) (co 1))
      else ⊥
    else ⊥
  | _, _ => ⊥

variable (q) in
/-- **The interpretation of the ground hypergraph.** -/
noncomputable def interp : FOInterpretation (Lq q) Language.hflow (Tg q) (dimq q) where
  relFormula {n} R :=
    match n, R with
    | _, .ord => ordForm
    | _, .posn => posnForm
    | _, .bit => bitForm
    | _, .one => oneForm
    | _, .src => srcForm
    | _, .pe => peForm
    | _, .pt => ptForm
    | _, .lf => lfForm

end Proof.Red
