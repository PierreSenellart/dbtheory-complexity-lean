import Proof.Patterns
import CslibFrontier.Computability.Complexity.Problems.VertexCover

/-! Definitions of the verifier and of the reduction, on token lists. -/

namespace PT

open Problem Turing.MultiTapeTM Cslib.Complexity

/-- Tokens of input trees: `(label, number of children)`. -/
abbrev Tok := ℕ × ℕ
/-- Tokens of patterns: `((kind, value), number of children)`, kind `0` a symbol, `1` a node
variable, otherwise a tree variable. -/
abbrev PTok := (ℕ × ℕ) × ℕ
abbrev encTok : Tok ↪ List Bool := encPair encNat encNat
abbrev encPTok : PTok ↪ List Bool := encPair (encPair encNat encNat) encNat

/-- Value of a node variable in an association list (default `0`). -/
def lookN (βN : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  ((βN.find? (fun q => decide (q.1 = x))).map Prod.snd).getD 0

/-- Value of a tree variable in an association list (default: a leaf labelled `0`). -/
def lookT (βT : List (ℕ × List Tok)) (x : ℕ) : List Tok :=
  ((βT.find? (fun q => decide (q.1 = x))).map Prod.snd).getD [(0, 0)]

/-- Valuations as association lists. -/
abbrev Val := List (ℕ × ℕ) × List (ℕ × List Tok)
abbrev encVal : Val ↪ List Bool :=
  encPair (encList (encPair encNat encNat)) (encList (encPair encNat (encList encTok)))

def instTok (β : Val) (p : PTok) : List Tok :=
  if p.1.1 = 0 then [(p.1.2, p.2)] else if p.1.1 = 1 then [(lookN β.1 p.1.2, p.2)]
  else lookT β.2 p.1.2

/-- Instantiation of a pattern, on tokens. -/
def instT (β : Val) (P : List PTok) : List Tok := P.flatMap (instTok β)

/-- A transformation as the token lists of its body and head. -/
abbrev Rho := List PTok × List PTok
abbrev encRho : Rho ↪ List Bool := encPair (encList encPTok) (encList encPTok)
/-- A certificate for one example pair: the transformation, the context `(A, B)` and the
valuation. -/
abbrev Cert := Rho × ((List Tok × List Tok) × Val)
abbrev encCert : Cert ↪ List Bool :=
  encPair encRho (encPair (encPair (encList encTok) (encList encTok)) encVal)
/-- Witnesses: the set `Γ` and certificates. -/
abbrev W := List Rho × List Cert
abbrev encW : W ↪ List Bool := encPair (encList encRho) (encList encCert)
/-- Instances in token form. -/
abbrev TI := List (List Tok × List Tok) × ℕ
abbrev encTI : TI ↪ List Bool :=
  encPair (encList (encPair (encList encTok) (encList encTok))) encNat

def tvLeaf (P : List PTok) : Bool :=
  P.all (fun p => decide (p.1.1 = 0) || decide (p.1.1 = 1) || decide (p.2 = 0))

def rhoOK (ρ : Rho) : Bool :=
  wf ρ.1 && wf ρ.2 && tvLeaf ρ.1 && tvLeaf ρ.2 &&
    ρ.2.all (fun h => decide (h.1.1 = 0) || decide (h.1 ∈ ρ.1.map Prod.fst))

def certOK (G : List Rho) (pr : List Tok × List Tok) (c : Cert) : Bool :=
  G.any (fun g => decide (g = c.1)) && c.2.2.2.all (fun q => wf q.2) &&
  decide (pr.1 = c.2.1.1 ++ instT c.2.2 c.1.1 ++ c.2.1.2) &&
  decide (pr.2 = c.2.1.1 ++ instT c.2.2 c.1.2 ++ c.2.1.2)

/-- The check of the verifier. -/
def check (x : TI × W) : Bool :=
  decide (x.2.1.length ≤ x.1.2) && x.2.1.all rhoOK &&
  x.1.1.all (fun pr => decide (pr.1 = pr.2) || x.2.2.any (fun c => certOK x.2.1 pr c))

/-- An instance in token form. -/
def tokI (i : Instance) : TI := (i.pairs.map (fun p => (Spec.toks p.1, Spec.toks p.2)), i.r)

theorem enc_eq_tokI (i : Instance) : Spec.enc i = encTI (tokI i) := by
  show Spec.encode i = _
  rw [Spec.encode_eq]
  rfl

/-! ### The reduction from vertex cover -/

/-- Edges kept: both endpoints declared and distinct. -/
def keptEdges (G : Graph) : List (ℕ × ℕ) :=
  G.edges.filter (fun e => decide (e.1 ∈ G.vertices) && decide (e.2 ∈ G.vertices) &&
    !decide (e.1 = e.2))

/-- The label of the leaf for vertex `d` in the tree of edge `e`. -/
def lab (e : ℕ × ℕ) (d : ℕ) : ℕ := if d = e.1 ∨ d = e.2 then e.1 + 1 else 0

def leafTok (e : ℕ × ℕ) (d : ℕ) : Tok := (lab e d, 0)

def srcToks (D : List ℕ) (e : ℕ × ℕ) : List Tok := (0, D.length) :: D.map (leafTok e)

def edgePair (D : List ℕ) (e : ℕ × ℕ) : List Tok × List Tok := (srcToks D e, [(e.1 + 1, 0)])

def redT (x : VertexCoverInstance) : TI :=
  if x.k ≤ x.graph.distinctVertices.length then
    ((keptEdges x.graph).map (edgePair x.graph.distinctVertices), x.k)
  else ([([(0, 0)], [(1, 0)])], 0)

/-- The source tree of an edge: a root labelled `0` with one leaf per vertex. -/
def srcTree (D : List ℕ) (e : ℕ × ℕ) : OTree ℕ :=
  .node 0 (D.map (fun d => .node (lab e d) []))

/-- The reduction. -/
def red (x : VertexCoverInstance) : Instance :=
  if x.k ≤ x.graph.distinctVertices.length then
    ⟨(keptEdges x.graph).map (fun e => (srcTree x.graph.distinctVertices e,
      .node (e.1 + 1) [])), x.k⟩
  else ⟨[(.node 0 [], .node 1 [])], 0⟩

theorem tokI_red (x : VertexCoverInstance) : tokI (red x) = redT x := by
  unfold red redT tokI
  split_ifs
  · simp only [List.map_map, Prod.mk.injEq, and_true]
    apply List.map_congr_left
    intro e _
    simp only [Function.comp_apply, edgePair, srcToks, srcTree, toks_eq_gtoks, gtoks_node,
      List.length_map, List.map_map, Prod.mk.injEq]
    constructor
    · congr 1
      induction x.graph.distinctVertices with
      | nil => rfl
      | cons d D ih => simpa [gtoks_node, leafTok] using ih
    · simp
  · simp [toks_eq_gtoks, gtoks_node]

end PT
