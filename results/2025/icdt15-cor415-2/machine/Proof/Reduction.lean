import Spec
import CslibFrontier.Computability.Complexity.Problems.SATUNSAT
import CslibFrontier.Computability.Complexity.Problems.Coloring
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

namespace Proof

open Problem Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-- The binary atom `r(u, v)` of an edge `(u, v)`. -/
def edgeAtom (r : ℕ) (e : ℕ × ℕ) : Atom := ⟨r, [e.1, e.2]⟩

/-- The atoms of the gadget graph of `φ`, over the relation name `r`. -/
def gadgetAtoms (r : ℕ) (φ : CNF ℕ) : List Atom :=
  (SAT.toThreeColoring φ).edges.map (edgeAtom r)

def theQuery (p : CNF ℕ × CNF ℕ) : CQ := ⟨[], gadgetAtoms 0 p.1 ++ gadgetAtoms 1 p.2⟩

attribute [fun_prop] Spec.encAtom_mk_polyTime Spec.encCQ_mk_polyTime Spec.encInstance_mk_polyTime

theorem poly_edgeAtom (r : ℕ) :
    ComputableInPolyTime (edgeAtom r) (encPair encNat encNat) Spec.encAtom := by
  unfold edgeAtom
  fun_prop


/-- The 6 facts of the triangle `K₃` on `{0, 1, 2}`, over the relation name `r`. -/
def k3Facts (r : ℕ) : List Atom :=
  [⟨r, [0, 1]⟩, ⟨r, [1, 0]⟩, ⟨r, [0, 2]⟩, ⟨r, [2, 0]⟩, ⟨r, [1, 2]⟩, ⟨r, [2, 1]⟩]

/-- The 9 facts of the complete relation with loops on `{0, 1, 2}`, over the relation name `r`. -/
def fullFacts (r : ℕ) : List Atom :=
  [⟨r, [0, 0]⟩, ⟨r, [1, 1]⟩, ⟨r, [2, 2]⟩] ++ k3Facts r

def posEx : DataExample := ⟨k3Facts 0 ++ fullFacts 1, []⟩
def negEx : DataExample := ⟨fullFacts 0 ++ k3Facts 1, []⟩

def reduce (p : CNF ℕ × CNF ℕ) : Instance := ⟨theQuery p, [posEx], [negEx], theQuery p⟩

attribute [local fun_prop] poly_edgeAtom

theorem poly_gadgetAtoms (r : ℕ) :
    ComputableInPolyTime (gadgetAtoms r) encCNF (encList Spec.encAtom) := by
  unfold gadgetAtoms
  fun_prop

attribute [local fun_prop] poly_gadgetAtoms

theorem poly_theQuery :
    ComputableInPolyTime theQuery (encPair encCNF encCNF) Spec.encCQ := by
  unfold theQuery
  fun_prop

attribute [local fun_prop] poly_theQuery

theorem poly_reduce :
    ComputableInPolyTime reduce (encPair encCNF encCNF) Spec.enc := by
  unfold reduce Spec.enc
  fun_prop

end Proof
