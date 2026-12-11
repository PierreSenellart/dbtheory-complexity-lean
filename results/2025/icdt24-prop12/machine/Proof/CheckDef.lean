import Proof.Basic

/-!
# The verifier on token lists
-/

namespace Proof

open Problem Spec Turing.MultiTapeTM

/-- Witness entries: a variable (as the bits of its pattern label) and a forest (as token lists). -/
abbrev Entry := List Bool × List (List TTok)

/-- Label bits `11`: interval variable. -/
def isIntB (l : List Bool) : Bool := l.headD false && l.tail.headD false
/-- Label bits `10`: tree variable. -/
def isTreeB (l : List Bool) : Bool := l.headD false && !l.tail.headD false
/-- Label bits `01`: node variable. -/
def isNodeB (l : List Bool) : Bool := !l.headD false && l.tail.headD false
/-- Label bits of a variable. -/
def isVarB (l : List Bool) : Bool := l.headD false || l.tail.headD false
/-- Label bits of the form `plabelBits`. -/
def canonB (l : List Bool) : Bool :=
  decide (2 ≤ l.length) && decide (encNat (ofBits (l.drop 2)) = l.drop 2)

/-- The value of a variable in the witness. -/
def lookup (E : List Entry) (l : List Bool) : List (List TTok) :=
  ((E.filter fun e => e.1 == l).headD ([], [])).2

/-- `take` with a binary count. -/
def takeB {α : Type} (k : ℕ) (L : List α) : List α :=
  (L.zipIdx.filter fun q => decide (q.2 < k)).map Prod.fst

/-- `drop` with a binary count. -/
def dropB {α : Type} (k : ℕ) (L : List α) : List α :=
  (L.zipIdx.filter fun q => decide (k ≤ q.2)).map Prod.fst

/-- Stack of forests (each a list of tree token lists). -/
abbrev Stack := List (List (List TTok))

/-- Label of a sym or node-variable token. -/
def nodeLabel (E : List Entry) (l : List Bool) : ℕ :=
  if isNodeB l then (((lookup E l).headD []).headD (0, 0)).1 else ofBits (l.drop 2)

/-- The new tree of a sym or node-variable token, built from its children. -/
def buildTree (lab : ℕ) (kids : Stack) : List TTok :=
  (lab, kids.flatten.length) :: kids.flatten.flatten

/-- One step of the instantiation, reading the pattern tokens from the right. -/
def istep (E : List Entry) (st : Stack) (tok : PTok) : Stack :=
  if isIntB tok.1 then lookup E tok.1 :: st
  else if isTreeB tok.1 then [(lookup E tok.1).headD [(0, 0)]] :: st
  else [buildTree (nodeLabel E tok.1) (takeB tok.2 st)] :: dropB tok.2 st

/-- Instantiation of a serialised pattern. -/
def inst (E : List Entry) (S : List PTok) : Stack := S.reverse.foldl (istep E) []

/-- Validity step: number of trees still expected and success flag. -/
def vstep (s : ℕ × Bool) (k : ℕ) : ℕ × Bool := (s.1 - 1 + k, s.2 && decide (0 < s.1))

/-- A list of arities is the arity list of the preorder serialisation of one tree. -/
def validA (ks : List ℕ) : Bool :=
  let r := ks.foldl vstep (1, true)
  r.2 && decide (r.1 = 0)

/-- The single tree produced by an instantiation. -/
def theTree (R : Stack) : List TTok := (R.headD []).headD []

end Proof
