import Spec
import CslibFrontier.Computability.Complexity.Problems.Clique
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Tactic.PolyTime

/-!
# The computations: verifier check and reduction

* `Proof.check`: the polynomial-time check of the NP verifier. A witness is a list of pairs
  `(u, v)` describing the renaming `ρ` on the variables of `q₂`.
* `Proof.red`: the reduction from `Clique`. A graph `G` and a target `m` are sent to the
  "overlays" (with a clique `R` and unary markers `P`) of `K_m` and of `G`, following the paper's
  reduction from subgraph isomorphism, specialised to cliques.
-/

namespace Proof

open Problem Turing.MultiTapeTM Spec Cslib.Complexity

/-! ### Boolean tests -/

/-- Executable safety test. -/
def safeB (q : CQ) : Bool := q.head.all fun x => q.body.any fun α => α.args.contains x

/-- Executable test that each relation symbol has a single arity. -/
def schemaB (l : List Atom) : Bool :=
  l.all fun α => l.all fun β => !(decide (α.rel = β.rel)) || decide (α.args.length = β.args.length)

/-- Executable test for repetition-freeness. -/
def nodupB (l : List ℕ) : Bool := decide l.Nodup

theorem nodupB_polyTime {γ : Type} {encIn : γ ↪ List Bool} {list : γ → List ℕ}
    (h : ComputableInPolyTime list encIn (encList encNat)) :
    ComputableInPolyTime (fun x => nodupB (list x)) encIn encBool :=
  ComputableInPolyTime.decide_nodup h

attribute [fun_prop] nodupB_polyTime

/-- Executable well-formedness test. -/
def wfB (i : Instance) : Bool :=
  decide (i.q1.head.length = i.q2.head.length) && nodupB i.q1.head && nodupB i.q2.head &&
    safeB i.q1 && safeB i.q2 && schemaB (i.q1.body ++ i.q2.body)

/-- The renaming described by a list of pairs: the second component of the first pair whose first
component is `u` (and `u` itself if there is none). -/
def ren (w : List (ℕ × ℕ)) (u : ℕ) : ℕ :=
  ((w.filter fun p => decide (p.1 = u)).map Prod.snd).headD u

/-- Number of distinct atoms of a list. -/
def card' (l : List Atom) : ℕ := (l.eraseDupsBy fun a b => decide (a = b)).length

/-- Number of atoms in exactly one of the two lists. -/
def symmCount (L1 L2 : List Atom) : ℕ :=
  card' (L1.filter fun a => !(L2.contains a)) + card' (L2.filter fun a => !(L1.contains a))

/-- The variables occurring in the body of a query. -/
def vars (q : CQ) : List ℕ := q.body.flatMap Atom.args

/-- The check of the NP verifier, on an instance and a witness list of pairs. -/
def check (x : Instance × List (ℕ × ℕ)) : Bool :=
  wfB x.1 && nodupB (x.2.map Prod.fst) && nodupB (x.2.map Prod.snd) &&
  (vars x.1.q2).all (fun u => (x.2.map Prod.fst).contains u) &&
  decide (x.1.q2.head.map (ren x.2) = x.1.q1.head) &&
  decide (symmCount x.1.q1.body (x.1.q2.body.map (Atom.rename (ren x.2))) ≤ x.1.n)

theorem check_polyTime :
    ComputableInPolyTime check (encPair encInstance (encList (encPair encNat encNat))) encBool := by
  unfold check wfB safeB schemaB ren symmCount card' vars Atom.rename
  fun_prop

/-! ### The reduction -/

/-- The overlay of a graph on the vertex list `U` (adjacency `adj`) with a clique: atoms `P(u)`
for every vertex, `R(u, v)` for distinct vertices and `E(u, v)` for adjacent ones; the
relation symbols `P`, `R`, `E` are `0`, `1`, `2`. -/
def overlay (U : List ℕ) (adj : ℕ → ℕ → Bool) : List Atom :=
  U.map (fun u => (⟨0, [u]⟩ : Atom)) ++
  U.flatMap (fun u => (U.filter (fun v => !decide (u = v))).map fun v => (⟨1, [u, v]⟩ : Atom)) ++
  U.flatMap (fun u => (U.filter (fun v => adj u v)).map fun v => (⟨2, [u, v]⟩ : Atom))

/-- A fixed no-instance satisfying the promise. -/
def noInst : Instance :=
  ⟨⟨[], overlay [0] (fun u v => !decide (u = v))⟩, ⟨[], overlay [] (fun u v => !decide (u = v))⟩, 0⟩

/-- The first `m` naturals, computed as a filter of `range L` (equal to `range m` when `m ≤ L`). -/
def initSeg (L m : ℕ) : List ℕ := (List.range L).filter (fun i => decide (i < m))

/-- The reduction from `Clique`. -/
def red (x : CliqueInstance) : Instance :=
  if x.m ≤ x.graph.distinctVertices.length then
    ⟨⟨[], overlay (initSeg x.graph.distinctVertices.length x.m) (fun u v => !decide (u = v))⟩,
     ⟨[], overlay x.graph.distinctVertices x.graph.adjBool⟩,
     card' (overlay x.graph.distinctVertices x.graph.adjBool) -
      card' (overlay (initSeg x.graph.distinctVertices.length x.m) (fun u v => !decide (u = v)))⟩
  else noInst

theorem red_polyTime : ComputableInPolyTime red encCliqueInstance encInstance := by
  unfold red overlay card' noInst initSeg
  fun_prop

end Proof
