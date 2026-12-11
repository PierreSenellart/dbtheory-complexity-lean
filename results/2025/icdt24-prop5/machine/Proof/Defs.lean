import Spec
import CslibFrontier.Computability.Complexity.Problems.VertexCover

/-!
# The reduction from VertexCover (definitions)
-/

namespace Proof

open Problem Problem.OTree Cslib.Complexity

/-- A leaf labelled `b`. -/
def lf (b : Bool) : STree := .node b []

/-- The comb with side children `L`: a spine of `false`-labelled nodes, the `j`-th having the
`j`-th element of `L` as left child, ending in a `false` leaf. -/
def comb : List STree → STree
  | [] => .node false []
  | x :: L => .node false [x, comb L]

/-- Is `d` an endpoint of `e`? -/
def isEnd (e : ℕ × ℕ) (d : ℕ) : Bool := decide (d = e.1) || decide (d = e.2)

/-- The marker tree of edge `e`: a comb whose side leaves are `true` exactly at the endpoints. -/
def markT (V : List ℕ) (e : ℕ × ℕ) : STree := comb (V.map fun d => lf (isEnd e d))

/-- The side children of the source tree of edge `e`. -/
def sides (V : List ℕ) (e : ℕ × ℕ) : List STree :=
  V.map fun d => if isEnd e d then markT V e else lf false

/-- The source tree of edge `e`: a unary root above the comb of the sides. -/
def srcT (V : List ℕ) (e : ℕ × ℕ) : STree := .node false [comb (sides V e)]

/-- Is `e` an edge between two distinct declared vertices? -/
def goodEdge (V : List ℕ) (e : ℕ × ℕ) : Bool :=
  decide (e.1 ∈ V) && decide (e.2 ∈ V) && !decide (e.1 = e.2)

/-- The edges between distinct declared vertices. -/
def goodEdges (G : Graph) : List (ℕ × ℕ) := G.edges.filter (goodEdge G.vertices)

/-- The main instance. -/
def mainInst (x : VertexCoverInstance) : Instance :=
  ⟨(goodEdges x.graph).map (fun e => (srcT x.graph.vertices e, markT x.graph.vertices e)), x.k⟩

/-- A fixed no-instance. -/
def noInst : Instance := ⟨[(lf true, lf false)], 0⟩

/-- The reduction. -/
def red (x : VertexCoverInstance) : Instance :=
  if x.k ≤ x.graph.vertices.toFinset.card then mainInst x else noInst

/-! ## Bit-level description -/

def markBits (V : List ℕ) (e : ℕ × ℕ) : List Bool :=
  V.flatMap (fun d => true :: false :: true :: isEnd e d :: [false]) ++
    ([true, false, false] ++ List.replicate V.length false)

def srcBits (V : List ℕ) (e : ℕ × ℕ) : List Bool :=
  true :: false :: (V.flatMap (fun d => true :: false ::
    (if isEnd e d then markBits V e else [true, false, false])) ++
    ([true, false, false] ++ List.replicate V.length false) ++ [false])

def mainBits (x : VertexCoverInstance) : List Bool :=
  (goodEdges x.graph).flatMap (fun e => srcBits x.graph.vertices e ++ markBits x.graph.vertices e)
    ++ false :: Turing.MultiTapeTM.encNat x.k

end Proof
