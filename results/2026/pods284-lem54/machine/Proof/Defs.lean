import Problem

/-!
# The databases of the reductions

Both reductions start from a Boolean table `A` (an `n × n` matrix, `n = A.length`), read as a
bipartite graph with left vertices `0, …, n-1`, right vertices `0, …, n-1` and an edge `(i, j)`
whenever entry `j` of row `i` is `true`.

The database has
* an endogenous fact `S(y e)` for every edge `e`, and the distinguished endogenous fact `S(1)`;
* the exogenous fact `S(0)`;
* exogenous facts `R(x, 0)` for `oP` positive and `oN` nonpositive "padding" answers `x`;
* the exogenous fact `R(4, 1)`: the fact `S(1)` brings the fresh positive answer `4`;
* for every edge `e = (i, j)`, exogenous facts `R(x, y e)` for `K` answers `x` of the left vertex
  `i`, `K` answers of the right vertex `n + j`, and `Z` private (nonpositive) answers of `e`.

Answers are labelled by `Lab`; `val` maps labels injectively to rational constants.
-/

namespace Proof

open Problem

/-- Labels of the answers of the constructed databases. -/
inductive Lab : Type
  | vert (v c : ℕ)
  | priv (i j c : ℕ)
  | exoP (l : ℕ)
  | exoN (l : ℕ)
  | fresh
  deriving DecidableEq

/-- Magnitude of the constant of a label. -/
def mag : Lab → ℕ
  | .vert v c => 1 + 4 * Nat.pair v c
  | .priv i j c => 2 + 4 * Nat.pair (Nat.pair i j) c
  | .exoP l => 3 + 4 * l
  | .exoN l => 3 + 4 * l
  | .fresh => 4

/-- Sign of the constant of a label (`true` = positive); vertex answers have sign `vpos`. -/
def pos (vpos : Bool) : Lab → Bool
  | .vert _ _ => vpos
  | .priv _ _ _ => false
  | .exoP _ => true
  | .exoN _ => false
  | .fresh => true

/-- The constant of a label. -/
def val (vpos : Bool) (l : Lab) : ℚ :=
  if pos vpos l then (mag l : ℚ) else -(mag l : ℚ)

/-- The `y`-constant of an edge. -/
def yv (e : ℕ × ℕ) : ℚ := ((Nat.pair e.1 e.2 + 2 : ℕ) : ℚ)

/-- Parameters of a database. -/
structure Cfg : Type where
  K : ℕ
  Z : ℕ
  oP : ℕ
  oN : ℕ
  vpos : Bool

/-- The edges of a Boolean table, as a list. -/
def edgesL (A : List (List Bool)) : List (ℕ × ℕ) :=
  (List.range A.length).flatMap fun i =>
    ((List.range A.length).filter fun j => (A.getD i []).getD j false).map fun j => (i, j)

/-- The exogenous facts attached to one edge. -/
def edgeFacts (c : Cfg) (n : ℕ) (e : ℕ × ℕ) : List Fact :=
  ((List.range c.K).flatMap fun k =>
      [Fact.R (val c.vpos (.vert e.1 k)) (yv e), Fact.R (val c.vpos (.vert (n + e.2) k)) (yv e)]) ++
    (List.range c.Z).map fun k => Fact.R (val c.vpos (.priv e.1 e.2 k)) (yv e)

/-- The endogenous facts, as a list. -/
def endoL (A : List (List Bool)) : List Fact :=
  (edgesL A).map (fun e => Fact.S (yv e)) ++ [Fact.S 1]

/-- The exogenous facts, as a list. -/
def exoL (c : Cfg) (A : List (List Bool)) : List Fact :=
  [Fact.S 0] ++ (List.range c.oP).map (fun l => Fact.R (val c.vpos (.exoP l)) 0) ++
    (List.range c.oN).map (fun l => Fact.R (val c.vpos (.exoN l)) 0) ++
    [Fact.R 4 1] ++ (edgesL A).flatMap (edgeFacts c A.length)

/-- The constructed instance. -/
def inst (c : Cfg) (A : List (List Bool)) : Instance where
  endo := (endoL A).toFinset
  exo := (exoL c A).toFinset
  fact := Fact.S 1

end Proof
