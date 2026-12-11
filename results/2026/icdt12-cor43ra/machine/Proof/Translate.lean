import Spec
import CslibFrontier.Logics.FirstOrder.Trakhtenbrot.Undecidability

/-!
# Translation of raw first-order formulas into relational algebra

A raw first-order formula `φ` is translated into a relational algebra query over the schema
`1 :: (atoms φ).map Prod.snd`: relation symbol `0` is a unary "domain" relation `D`, and the pair
`(r, k)` of a relation symbol of `φ` with an arity at which it occurs is the RA symbol
`atoms.idxOf (r, k) + 1`, of arity `k`.

With `V` a bound on the variables, the subformula `ψ` is translated into an expression `T ψ` of
arity `V` whose answer is the set of tuples `t ∈ D^V` such that `ψ` holds under the assignment
`x ↦ t[x]`, in the structure with universe `D`.
-/

namespace Proof

open Problem Problem.RAExpr
open Cslib.Logic.FO

/-- The RA symbol of the FO symbol `r` used at arity `k`. -/
def symOf (A : List (ℕ × ℕ)) (r k : ℕ) : ℕ := A.idxOf (r, k) + 1

/-- The schema: the domain relation and the atoms. -/
def schemaOf (A : List (ℕ × ℕ)) : Schema := 1 :: A.map Prod.snd

/-- `D^V`. -/
def dom (V : ℕ) : RAExpr := (RAExpr.prod (RAExpr.rel 0))^[V] (RAExpr.proj [] (RAExpr.const 0))

theorem dom_zero : dom 0 = RAExpr.proj [] (RAExpr.const 0) := rfl

theorem dom_succ (V : ℕ) : dom (V + 1) = RAExpr.prod (RAExpr.rel 0) (dom V) :=
  Function.iterate_succ_apply' _ _ _

/-- A chain of equality selections. -/
def sels (L : List (ℕ × ℕ)) (q : RAExpr) : RAExpr :=
  L.foldr (fun p q => RAExpr.selEq p.1 p.2 q) q

/-- Selection pairs of an atom `rel r args` over `D^V × R`. -/
def relPairs (V : ℕ) (args : List ℕ) : List (ℕ × ℕ) :=
  (List.range args.length).map fun i => (args[i]?.getD 0, V + i)

/-- The query of the atom `rel r args`. -/
def relQ (A : List (ℕ × ℕ)) (V r : ℕ) (args : List ℕ) : RAExpr :=
  RAExpr.proj (List.range V)
    (sels (relPairs V args) (RAExpr.prod (dom V) (RAExpr.rel (symOf A r args.length))))

/-- Selection pairs for existential quantification of `x`. -/
def exPairs (V x : ℕ) : List (ℕ × ℕ) :=
  (List.range V).map fun j => if j = x then (j, j) else (j, V + j)

/-- Existential quantification of `x` over a query `N` of arity `V`. -/
def exQ (V x : ℕ) (N : RAExpr) : RAExpr :=
  RAExpr.proj (List.range V) (sels (exPairs V x) (RAExpr.prod (dom V) N))

/-- The translation of a formula. -/
def T (A : List (ℕ × ℕ)) (V : ℕ) : RawFormula → RAExpr
  | .falsum => RAExpr.diff (dom V) (dom V)
  | .equal x y => RAExpr.selEq x y (dom V)
  | .rel r args => relQ A V r args
  | .imp φ ψ => RAExpr.union (RAExpr.diff (dom V) (T A V φ)) (T A V ψ)
  | .all x φ => RAExpr.diff (dom V) (exQ V x (RAExpr.diff (dom V) (T A V φ)))

/-- The query of a sentence. -/
def queryOf (φ : RawFormula) : RAExpr :=
  RAExpr.proj [] (RAExpr.prod (T φ.atoms φ.varBound φ) (RAExpr.rel 0))

/-- The `MA^RA_dec` input of a formula. -/
def instOf (φ : RawFormula) : Problem.Instance :=
  ⟨schemaOf φ.atoms, queryOf φ, ∅, []⟩

/-! ### Schema facts -/

theorem schemaOf_getD_zero (A : List (ℕ × ℕ)) : (schemaOf A).getD 0 0 = 1 := rfl

theorem schemaOf_length (A : List (ℕ × ℕ)) : (schemaOf A).length = A.length + 1 := by
  simp [schemaOf]

theorem schemaOf_getD_sym {A : List (ℕ × ℕ)} {r k : ℕ} (h : (r, k) ∈ A) :
    (schemaOf A).getD (symOf A r k) 0 = k := by
  have hi : A.idxOf (r, k) < A.length := List.idxOf_lt_length_iff.2 h
  simp only [schemaOf, symOf, List.getD_cons_succ]
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp [List.getElem_idxOf hi]

theorem sym_lt_iff {A : List (ℕ × ℕ)} {r k : ℕ} :
    symOf A r k < (schemaOf A).length ↔ (r, k) ∈ A := by
  rw [schemaOf_length, symOf, Nat.add_lt_add_iff_right]
  exact List.idxOf_lt_length_iff

theorem symOf_ne_zero (A : List (ℕ × ℕ)) (r k : ℕ) : symOf A r k ≠ 0 := by simp [symOf]

theorem symOf_inj {A : List (ℕ × ℕ)} {r k r' k' : ℕ} (h : (r, k) ∈ A)
    (he : symOf A r k = symOf A r' k') : (r, k) = (r', k') := by
  simp only [symOf, Nat.add_right_cancel_iff] at he
  have hi : A.idxOf (r, k) < A.length := List.idxOf_lt_length_iff.2 h
  have hi' : A.idxOf (r', k') < A.length := he ▸ hi
  have h' : (r', k') ∈ A := List.idxOf_lt_length_iff.1 hi'
  rw [← List.getElem_idxOf hi, ← List.getElem_idxOf hi']
  simp [he]

end Proof
