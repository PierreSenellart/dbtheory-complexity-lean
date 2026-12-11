import Problem
import CslibFrontier.Computability.Complexity.CookLevin.Counting

/-!
# The reduction from #SAT to #ADORNMENTS

For a CNF formula `φ` with clauses `C₀, …, C_{m-1}`, the program has
* predicate `0` (`b`): rules `b(0) ← e()` and `b(1) ← e()` (two Boolean values);
* predicate `1` (`e`): a 0-ary EDB predicate;
* predicate `2` (`q`): the rule `q(x̄) ← b(0), sat₀(x̄₀), …, sat_{m-1}(x̄_{m-1})`, where `x̄` lists
  the variables of `φ` and `x̄ⱼ` those of `Cⱼ`;
* predicate `j + 3` (`satⱼ`): the rule `satⱼ(x̄ⱼ) ← satⱼ(x̄ⱼ)` and, for each literal `l` of `Cⱼ`,
  a rule whose head is `x̄ⱼ` with the positions of `l` replaced by the constant making `l` true,
  and whose body is `b(t)` for each head term `t`.
Every adornment of `q` has a head made of constants; they correspond to the satisfying
assignments.
-/

namespace Reduction

open Problem Cslib.Logic.PL

/-- Boolean as `0`/`1`. -/
def b2n (b : Bool) : ℕ := if b then 1 else 0

def bRuleP (c : ℕ) : Rule := ⟨⟨0, [.const c]⟩, [⟨1, []⟩]⟩

def clAtom (j : ℕ) (c : Clause ℕ) : Atom := ⟨j + 3, c.map fun l => .var l.1⟩

def litTerm (l : Literal ℕ) (l' : Literal ℕ) : Term :=
  if l' = l then .const (b2n l.2) else .var l'.1

def litHeadP (c : Clause ℕ) (l : Literal ℕ) : List Term := c.map (litTerm l)

def litRuleP (j : ℕ) (c : Clause ℕ) (l : Literal ℕ) : Rule :=
  ⟨⟨j + 3, litHeadP c l⟩, (litHeadP c l).map fun t => ⟨0, [t]⟩⟩

def recRuleP (j : ℕ) (c : Clause ℕ) : Rule := ⟨clAtom j c, [clAtom j c]⟩

def clauseRulesP (j : ℕ) (c : Clause ℕ) : List Rule := recRuleP j c :: c.map (litRuleP j c)

def qRuleP (φ : CNF ℕ) : Rule :=
  ⟨⟨2, φ.vars.map .var⟩, ⟨0, [.const 0]⟩ :: φ.zipIdx.map fun p => clAtom p.2 p.1⟩

def program (φ : CNF ℕ) : Program :=
  [bRuleP 0, bRuleP 1, qRuleP φ] ++ φ.zipIdx.flatMap (fun p => clauseRulesP p.2 p.1)

def reduce (φ : CNF ℕ) : Instance := ⟨program φ, 2⟩

end Reduction
