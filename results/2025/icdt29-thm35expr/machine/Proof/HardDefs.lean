import Proof.Basic
import CslibFrontier.Computability.Complexity.Classes.Space.GeneralizedGeography.Reduction
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# The reduction from `TQBFCNF` to linear FC-Datalog on the word `a`

For the rounds `(x₁, y₁), …, (xₙ, yₙ)` with quantified variables `xs` (of length `L = 2n`) and a
formula `ψ` in conjunctive normal form, the program has

* `Ans() ← T₀()`;
* for each position `i < L`, a relation `Tᵢ` (symbol `i + 1`, arity `i`) with
  `Tᵢ(1, …, i) ← Tᵢ₊₁(1, …, i + 1)` for an existential position and
  `Tᵢ(1, …, i) ← Tᵢ₊₁(1, …, i + 1), i + 1 ≐ ε, Tᵢ₊₁(1, …, i, L + 1), L + 1 ≐ a` for a universal one;
* `T_L(1, …, L) ← triv, C₀(1, …, L), …, C_{m-1}(1, …, L)`;
* for each literal `(v, b)` of the clause `c`, `C_c(1, …, L) ← triv, p ≐ [b]` where `p` is one
  plus the position of the last quantifier over `v`, and `[true] = a`, `[false] = ε`.

Here `triv` is the list of trivial equations `j ≐ j` for `j ≤ L`. The variable `j + 1` holds the
value of position `j`, with `ε` for false and `a` for true. The dependency graph is acyclic, so the
program is linear (it is even non-recursive). This adapts Lemma 3.16 of the paper: instead of the
configurations of a space-bounded machine, the relations encode the quantifier prefix of a
quantified Boolean formula, which is evaluated over the two factors `ε` and `a` of the word `a`.
-/

open Turing.MultiTapeTM Problem Cslib.Logic.PL Cslib.Complexity

namespace Proof.Hard

/-- The variables `1, …, i`. -/
def posVars (i : ℕ) : List ℕ := (List.range i).map (· + 1)

/-- Trivial equations `j ≐ j` for `j ≤ L`. -/
def triv (L : ℕ) : List Atom := (List.range (L + 1)).map fun j => Atom.eq j [Sym.var j]

/-- `Ans() ← T₀()`. -/
def ansRule : Rule := ruleOfTuple (0, [], [Atom.rel 1 []])

/-- The rule of an existential position `i`. -/
def exRule (i : ℕ) : Rule := ruleOfTuple (i + 1, posVars i, [Atom.rel (i + 2) (posVars (i + 1))])

/-- The rule of a universal position `i`. -/
def allRule (L i : ℕ) : Rule :=
  ruleOfTuple (i + 1, posVars i,
    [Atom.rel (i + 2) (posVars (i + 1)), Atom.eq (i + 1) [],
      Atom.rel (i + 2) (posVars i ++ [L + 1]), Atom.eq (L + 1) [Sym.term 0]])

/-- The rules of the quantifier positions, two per round. -/
def qRules (L n : ℕ) : List Rule :=
  (List.range n).flatMap fun r => [exRule (2 * r), allRule L (2 * r + 1)]

/-- The rule of the matrix. -/
def topRule (L m : ℕ) : Rule :=
  ruleOfTuple (L + 1, posVars L,
    triv L ++ (List.range m).map fun c => Atom.rel (L + 2 + c) (posVars L))

/-- The word of a truth value: `a` for true, `ε` for false. -/
def litPat (b : Bool) : List Sym := if b then [Sym.term 0] else []

/-- The rule of a literal `l` of the clause `c`. -/
def litRule (xs : List ℕ) (c : ℕ) (l : ℕ × Bool) : Rule :=
  ruleOfTuple (xs.length + 2 + c, posVars xs.length,
    triv xs.length ++ [Atom.eq (GeneralizedGeography.lastIdx xs l.1 + 1) (litPat l.2)])

/-- The rules of the clauses. -/
def clauseRules (xs : List ℕ) (ψ : CNF ℕ) : List Rule :=
  ψ.zipIdx.flatMap fun p => p.1.map fun l => litRule xs p.2 l

/-- The declared relations. -/
def rels (L m : ℕ) : List (ℕ × ℕ) :=
  (0, 0) :: ((List.range (L + 1)).map fun i => (i + 1, i)) ++
    (List.range m).map fun c => (L + 2 + c, L)

/-- The program of a closed formula. -/
def qbfProgram (ps : List (ℕ × ℕ)) (ψ : CNF ℕ) : Program :=
  progOfTuple (0, rels (QBF.roundVars ps).length ψ.length, 0,
    ansRule :: topRule (QBF.roundVars ps).length ψ.length ::
      qRules (QBF.roundVars ps).length ps.length ++ clauseRules (QBF.roundVars ps) ψ)

/-- A program accepting nothing. -/
def emptyProgram : Program := progOfTuple (0, [(0, 0)], 0, [])

/-- **The reduction.** -/
def reduce (x : List (ℕ × ℕ) × CNF ℕ) : Program :=
  if x.2.all (fun c => c.all fun l => decide (l.1 ∈ QBF.roundVars x.1)) then
    qbfProgram x.1 x.2
  else emptyProgram

/-! ### Polynomial time -/

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

@[fun_prop] theorem posVars_pt {i : γ → ℕ} (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => posVars (i x)) encIn (encList encNat) := by
  unfold posVars
  polytime

@[fun_prop] theorem triv_pt {i : γ → ℕ} (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => triv (i x)) encIn (encList Spec.encAtom) := by
  unfold triv
  polytime

@[fun_prop] theorem exRule_pt {i : γ → ℕ} (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => exRule (i x)) encIn Spec.encRule := by
  unfold exRule
  polytime

@[fun_prop] theorem allRule_pt {L i : γ → ℕ} (hL : ComputableInPolyTime L encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => allRule (L x) (i x)) encIn Spec.encRule := by
  unfold allRule
  polytime

@[fun_prop] theorem qRules_pt {L n : γ → ℕ} (hL : ComputableInPolyTime L encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x => qRules (L x) (n x)) encIn (encList Spec.encRule) := by
  unfold qRules
  polytime

@[fun_prop] theorem topRule_pt {L m : γ → ℕ} (hL : ComputableInPolyTime L encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun x => topRule (L x) (m x)) encIn Spec.encRule := by
  unfold topRule
  polytime

@[fun_prop] theorem litPat_pt {b : γ → Bool} (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun x => litPat (b x)) encIn (encList Spec.encSym) := by
  unfold litPat
  polytime

@[fun_prop] theorem litRule_pt {xs : γ → List ℕ} {c : γ → ℕ} {l : γ → ℕ × Bool}
    (hxs : ComputableInPolyTime xs encIn (encList encNat))
    (hc : ComputableInPolyTime c encIn encUnary)
    (hl : ComputableInPolyTime l encIn (encPair encNat encBool)) :
    ComputableInPolyTime (fun x => litRule (xs x) (c x) (l x)) encIn Spec.encRule := by
  unfold litRule
  polytime

@[fun_prop] theorem clauseRules_pt {xs : γ → List ℕ} {ψ : γ → CNF ℕ}
    (hxs : ComputableInPolyTime xs encIn (encList encNat))
    (hψ : ComputableInPolyTime ψ encIn encCNF) :
    ComputableInPolyTime (fun x => clauseRules (xs x) (ψ x)) encIn (encList Spec.encRule) := by
  unfold clauseRules
  unfold encCNF at hψ
  polytime

theorem rels_pt0 : ComputableInPolyTime (fun p : ℕ × ℕ => rels p.1 p.2)
    (encPair encUnary encUnary) (encList (encPair encNat encNat)) := by
  unfold rels
  polytime

@[fun_prop] theorem rels_pt {L m : γ → ℕ} (hL : ComputableInPolyTime L encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun x => rels (L x) (m x)) encIn (encList (encPair encNat encNat)) :=
  rels_pt0.comp (hL.prod hm)

theorem reduce_pt : ComputableInPolyTime reduce encPrenexCNF Spec.enc := by
  unfold reduce qbfProgram emptyProgram QBF.roundVars encPrenexCNF
  simp only [List.decide_mem_eq_any]
  unfold encCNF
  polytime

end PolyTime

end Proof.Hard
