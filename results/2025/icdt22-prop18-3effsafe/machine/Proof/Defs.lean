import Spec
import CslibFrontier.Logics.FirstOrder.Trakhtenbrot.Undecidability
import CslibFrontier.Logics.FirstOrder.Raw.Primrec

/-!
# Translation of first-order formulas into RA expressions

The paper's proof of Proposition 18.3 reduces from the undecidability of emptiness of RA
expressions without external predicates ([2, Ch. 8], i.e. Trakhtenbrot's theorem). We make
that reduction explicit: a raw first-order formula `φ` (library `Cslib.Logic.FO.RawFormula`) is
translated into an RA expression `tr N φ` of arity `N` (with `N > varBound φ`) whose value on a
database `D` is the set of satisfying assignments of `φ` in the structure whose universe is the
unary relation `R₀` and whose relation symbol `r`, used at arity `k`, is `R_{⟨r,k⟩+1}`.
-/

namespace RAProof

open Problem Cslib.Logic.FO RawFormula

/-- `R₀ × ⋯ × R₀` (`k` factors); for `k = 0` the constant `()`. -/
def pow : ℕ → Expr
  | 0 => .const []
  | k + 1 => .prod (.rel 0) (pow k)

/-- A sequence of selections `σ_{i=j}`. -/
def selAll (ps : List (ℕ × ℕ)) (e : Expr) : Expr :=
  ps.foldr (fun p e => Expr.sel p.1 p.2 e) e

/-- The projection list `1, …, N`. -/
def idProj (N : ℕ) : List ℕ := (List.range N).map (· + 1)

/-- Database predicate used for relation symbol `r` at arity `k`. -/
def relIdx (r k : ℕ) : ℕ := Nat.pair r k + 1

/-- Selections for an atom `r(args)`. -/
def relPairs (N : ℕ) (args : List ℕ) : List (ℕ × ℕ) :=
  (List.range args.length).map fun j => (N + 1 + j, args.getD j 0 + 1)

/-- Translation of an atom. -/
def trRel (N r : ℕ) (args : List ℕ) : Expr :=
  .proj (idProj N) (selAll (relPairs N args) (.prod (pow N) (.rel (relIdx r args.length))))

/-- Selections for an existential quantification of variable `x`. -/
def exPairs (N x : ℕ) : List (ℕ × ℕ) :=
  (List.range N).map fun i => (i + 1, if i = x then i + 1 else N + i + 1)

/-- Existential quantification of variable `x` (an `N`-ary expression). -/
def exProj (N x : ℕ) (θ : Expr) : Expr :=
  .proj (idProj N) (selAll (exPairs N x) (.prod (pow N) θ))

/-- The translation of a formula into an `N`-ary RA expression. -/
def tr (N : ℕ) : RawFormula → Expr
  | falsum => .diff (pow N) (pow N)
  | equal x y => .sel (x + 1) (y + 1) (pow N)
  | rel r args => trRel N r args
  | imp φ ψ => .diff (pow N) (.diff (tr N φ) (tr N ψ))
  | all x φ => .diff (pow N) (exProj N x (.diff (pow N) (tr N φ)))

/-- Number of database predicates used for `φ`. -/
def bnd (φ : RawFormula) : ℕ :=
  (φ.atoms.map fun p => Nat.pair p.1 p.2 + 2).foldr max 1

/-- The database schema used for `φ`. -/
def schema (φ : RawFormula) : List ℕ :=
  (List.range (bnd φ)).map fun i => if i = 0 then 1 else (Nat.unpair (i - 1)).2

/-- The access schema: one unary external predicate `L₀`, with only the trivial pattern. -/
def accS : List ExtPred := [⟨1, []⟩]

/-- The instance of the reduction: `L₀ × F_φ`. -/
def inst (φ : RawFormula) : Instance :=
  ⟨schema φ, accS, .prod (.ext 0) (tr (φ.varBound + 1) φ)⟩

/-- Assignment restricted to the first `N` variables, as a tuple. -/
def vec {M : Type*} (e : M → ℕ) (N : ℕ) (v : ℕ → M) : List ℕ :=
  (List.range N).map fun i => e (v i)

end RAProof
