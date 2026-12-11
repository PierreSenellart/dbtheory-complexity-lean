import Problem
import CslibFrontier.Logics.Propositional.CNF.ModelCount

/-!
# The query `q₀` and the reduction from #3SAT

The query is `q₀ = ∃ x₁ p₁ x₂ p₂ x₃ p₃ z, C(x₁,p₁,x₂,p₂,x₃,p₃) ∧ L(x₁,p₁) ∧ L(x₂,p₂) ∧ L(x₃,p₃) ∧ P(z)`
(relation names `C = 0`, `L = 1`, `P = 2`).  It plays the role of the paper's
`q₀ = q₁ ∧ P(z)`: the component `q' = C ∧ L ∧ L ∧ L` replaces the paper's `q₁ = R ∧ S ∧ T`, and
the instances encode a 3-CNF directly, instead of going through `SVC^dr_{q₁}`.

From a CNF `φ` (clauses of width at most three) and `i : ℕ` we build:
* endogenous facts: `L(v,0)`, `L(v,1)` for each variable `v` of `φ` (`L(v,b)` means "`v` has
  value `b`"), `i` dummy facts `L(k,2)` (`k < i`), and `μ = P(0)`;
* exogenous facts: for each nonempty clause, `C` applied to the facts that falsify its literals
  (padded by repetition to three literals); for each variable `v` the pseudo-clause
  `C(v,1,v,0,v,0)`; and for each dummy `C(k,2,k,2,k,2)`.
-/

namespace Proof

open Problem Cslib.Logic.PL

/-- The query `q₀`. -/
def q0 : CQ :=
  ⟨[⟨0, [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5]⟩, ⟨1, [.var 0, .var 1]⟩,
    ⟨1, [.var 2, .var 3]⟩, ⟨1, [.var 4, .var 5]⟩, ⟨2, [.var 6]⟩]⟩

/-- The fixed part. -/
def param : Param := ⟨.single, q0⟩

/-- The fact `L(v,p)`. -/
def lfact (v p : ℕ) : Fact := ⟨1, [v, p]⟩

/-- The fact `μ = P(0)`. -/
def mu : Fact := ⟨2, [0]⟩

/-- The arguments `v, ¬b` of the fact falsifying the literal `(v, b)`. -/
def litArgs (l : Literal ℕ) : List ℕ := [l.1, (!l.2).toNat]

/-- First, second and third literal of a clause, padded by repetition. -/
def lit1 (c : Clause ℕ) : Literal ℕ := c.headD (0, true)
def lit2 (c : Clause ℕ) : Literal ℕ := (c.drop 1).headD (lit1 c)
def lit3 (c : Clause ℕ) : Literal ℕ := (c.drop 2).headD (lit2 c)

/-- The exogenous fact of a clause. -/
def clauseFact (c : Clause ℕ) : Fact :=
  ⟨0, litArgs (lit1 c) ++ litArgs (lit2 c) ++ litArgs (lit3 c)⟩

/-- The pseudo-clause of a variable. -/
def pairFact (v : ℕ) : Fact := ⟨0, [v, 1, v, 0, v, 0]⟩

/-- The exogenous fact of a dummy. -/
def dummyClause (k : ℕ) : Fact := ⟨0, [k, 2, k, 2, k, 2]⟩

/-- The `L`-facts of the variables. -/
def varFacts (φ : CNF ℕ) : List Fact := φ.vars.flatMap fun v => [lfact v 0, lfact v 1]

/-- The dummy facts. -/
def dummyFacts (i : ℕ) : List Fact := (List.range i).map fun k => lfact k 2

def endoList (φ : CNF ℕ) (i : ℕ) : List Fact := varFacts φ ++ dummyFacts i ++ [mu]

def nonemptyClauses (φ : CNF ℕ) : CNF ℕ := φ.filter fun c => !c.isEmpty

def exoList (φ : CNF ℕ) (i : ℕ) : List Fact :=
  (nonemptyClauses φ).map clauseFact ++ φ.vars.map pairFact ++ (List.range i).map dummyClause

/-- The instance `D_i` built from `φ`. -/
def inst (x : CNF ℕ × ℕ) : Instance :=
  ⟨(endoList x.1 x.2).toFinset, (exoList x.1 x.2).toFinset, mu⟩

end Proof
