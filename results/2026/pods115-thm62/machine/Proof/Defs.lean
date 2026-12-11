import Spec
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Logics.Propositional.CNF.Compact
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime

namespace FNNRed

open Cslib.Logic.PL Problem

/-- The integer weight `z / 1`. -/
def wt (z : ℤ) : Weight := ⟨z, 1⟩

/-- The incoming edge of the literal-occurrence node `u`. -/
def litEdge (ψ : CNF ℕ) (u : ℕ) : Edge :=
  ⟨2 * (((occurrences ψ).getD (u - 2 * ψ.vars.length - 1) default).lit.1 + 1), u,
    wt (if ((occurrences ψ).getD (u - 2 * ψ.vars.length - 1) default).lit.2 then 2 else -2)⟩

/-- The incoming edges of the chain node `r'_k` of clause `k`, from the literal nodes. -/
def clauseEdges (ψ : CNF ℕ) (u : ℕ) : List Edge :=
  ((occurrences ψ).zipIdx.filter fun p =>
      decide (p.1.clause = (u - 3 * ψ.vars.length - 2) / 2)).map
    fun p => ⟨2 * ψ.vars.length + 1 + p.2, u, wt (-1)⟩

/-- The edges into the output node `u`. -/
def outEdges (u : ℕ) : List Edge :=
  (List.range u).map fun v => ⟨v, u, wt (if v + 1 = u then 1 else 0)⟩

/-- The incoming edges of node `u`. -/
def inEdges (ψ : CNF ℕ) (u : ℕ) : List Edge :=
  if u = 0 then []
  else if u ≤ 2 * ψ.vars.length then
    (if u % 2 = 1 then [⟨u - 1, u, wt 2⟩] else [⟨u - 2, u, wt 2⟩, ⟨u - 1, u, wt (-2)⟩])
  else if u ≤ 3 * ψ.vars.length then [litEdge ψ u]
  else if u = 3 * ψ.vars.length + 1 then [⟨0, u, wt 0⟩]
  else if u ≤ 3 * ψ.vars.length + 2 * ψ.length + 1 then
    (if (u - 3 * ψ.vars.length) % 2 = 0 then ⟨u - 1, u, wt 1⟩ :: clauseEdges ψ u
      else [⟨u - 2, u, wt 1⟩, ⟨u - 1, u, wt (-1)⟩])
  else outEdges u

/-- The bias of node `u`. -/
def biasW (ψ : CNF ℕ) (u : ℕ) : Weight :=
  if u = 0 then wt 0
  else if u ≤ 2 * ψ.vars.length then (if u % 2 = 1 then wt (-1) else wt 0)
  else if u ≤ 3 * ψ.vars.length then
    wt (if ((occurrences ψ).getD (u - 2 * ψ.vars.length - 1) default).lit.2 then -1 else 1)
  else if u = 3 * ψ.vars.length + 1 then wt 1
  else wt 0

/-- The number of nodes. -/
def numN (ψ : CNF ℕ) : ℕ := 3 * ψ.vars.length + 2 * ψ.length + 3

/-- The network built from a formula with variables below `ψ.vars.length`. -/
def build (ψ : CNF ℕ) : Instance :=
  ⟨(List.range (numN ψ)).map (biasW ψ), (List.range (numN ψ)).flatMap (inEdges ψ)⟩

/-- The reduction. -/
def reduction (φ : CNF ℕ) : Instance := build φ.compact

end FNNRed
