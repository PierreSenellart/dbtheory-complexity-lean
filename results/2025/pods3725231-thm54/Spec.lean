import Problem
import Coding
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.PSpace

/-!
# Synchronous resets of timed CEA, on finite structures

The decision problem of `Problem` (does a timed CEA have synchronous resets?)
stated over finite relational structures with the library
`DescriptiveComplexity`.

* `Spec.L`: the vocabulary. The universe of an encoded timed CEA `T` consists
  of an *index block* `0, …, |T|` (its elements are, at the same time, the
  states, the variables, the clocks and the bit positions, each a prefix of the
  block), one element per transition, and one element per node of each
  predicate and of each clock condition. A linear order `lt` lays out the
  universe; numbers in predicates and clock conditions are written in binary,
  as the set of index elements carrying their `1` bits.
* `Spec.encoding`: the encoding of `Problem.Instance`, with size
  `Problem.size`. The encoder walks predicates and clock conditions with a
  list of pending subterms, for at most `Problem.size` steps.
* `Spec.decoding`: the computable decoder of presented structures, which first
  relabels a presented structure along `lt` and then reads the timed CEA off
  positions; predicates and clock conditions are read with a recursion on a
  budget (`Coding.Budget`) of one unit per node, with the number of elements
  of the structure as budget.
* `Spec.problem`: a structure is a yes-instance when the timed CEA it decodes to
  is well-formed and has synchronous resets.
* `Spec.wfSentence`: the first-order well-formedness sentence, whose models are
  the encodings of well-formed timed CEA, up to the length of the index block
  and the interleaving of transitions and nodes in the order.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity Problem

/-! ## The vocabulary -/

/-- The sort of an element of an encoded timed CEA. -/
inductive Kind
  /-- an element of the index block (state, variable, clock, bit position) -/
  | idx
  /-- a transition -/
  | trans
  /-- a predicate node `true` -/
  | pTop
  /-- a predicate node `P_R` -/
  | pType
  /-- a predicate node `A ∼ a` -/
  | pAttr
  /-- a predicate node `P₁ ∩ P₂` -/
  | pInter
  /-- a predicate node `E \ P` -/
  | pCompl
  /-- a clock-condition node `true` -/
  | cTop
  /-- a clock-condition node `z ∼ c` -/
  | cAtom
  /-- a clock-condition node `γ₁ ∧ γ₂` -/
  | cAnd
  /-- a clock-condition node `γ₁ ∨ γ₂` -/
  | cOr
  deriving DecidableEq

instance : Fintype Kind :=
  ⟨{.idx, .trans, .pTop, .pType, .pAttr, .pInter, .pCompl, .cTop, .cAtom, .cAnd, .cOr},
    fun k => by cases k <;> decide⟩

instance : Fintype Cmp :=
  ⟨{.eq, .lt, .le, .ge, .gt}, fun k => by cases k <;> decide⟩

/-- The relation symbols. -/
inductive Rel : ℕ → Type
  /-- `lt a b`: the strict linear order laying out the universe. -/
  | lt : Rel 2
  /-- `kind k a`: the element `a` is of sort `k`. -/
  | kind (k : Kind) : Rel 1
  /-- `state q`: the index element `q` is a state. -/
  | state : Rel 1
  /-- `var x`: the index element `x` is a variable. -/
  | var : Rel 1
  /-- `clock z`: the index element `z` is a clock. -/
  | clock : Rel 1
  /-- `init q`: `q` is the initial state. -/
  | init : Rel 1
  /-- `final q`: `q` is a final state. -/
  | final : Rel 1
  /-- `src t q`: the transition `t` leaves the state `q`. -/
  | src : Rel 2
  /-- `dst t q`: the transition `t` enters the state `q`. -/
  | dst : Rel 2
  /-- `label t x`: the transition `t` marks the variable `x`. -/
  | label : Rel 2
  /-- `reset t z`: the transition `t` resets the clock `z`. -/
  | reset : Rel 2
  /-- `pRoot t n`: the node `n` is the root of the predicate of `t`. -/
  | pRoot : Rel 2
  /-- `gRoot t n`: the node `n` is the root of the clock condition of `t`. -/
  | gRoot : Rel 2
  /-- `left n c`: `c` is the first (or only) child of the node `n`. -/
  | left : Rel 2
  /-- `right n c`: `c` is the second child of the node `n`. -/
  | right : Rel 2
  /-- `aclock n z`: the atom `n` tests the clock `z`. -/
  | aclock : Rel 2
  /-- `op c n`: the comparison of the node `n` is `c`. -/
  | op (c : Cmp) : Rel 1
  /-- `neg n`: the data value of the node `n` is negative. -/
  | neg : Rel 1
  /-- `idBit n b`: bit `b` of the event type `R` (in `P_R`) or of the
  attribute name `A` (in `A ∼ a`) of the node `n` is `1`. -/
  | idBit : Rel 2
  /-- `numBit n b`: bit `b` of the absolute value of the numerator of the
  constant of the node `n` is `1`. -/
  | numBit : Rel 2
  /-- `denBit n b`: bit `b` of the denominator of the constant of the node
  `n` is `1`. -/
  | denBit : Rel 2

/-- The relational vocabulary of encoded timed CEA. -/
def L : Language := ⟨fun _ => Empty, Rel⟩

instance : L.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- `lt` as a symbol of `L`. -/ abbrev sLt : L.Relations 2 := Rel.lt
/-- `kind k` as a symbol of `L`. -/ abbrev sKind (k : Kind) : L.Relations 1 := Rel.kind k
/-- `state` as a symbol of `L`. -/ abbrev sState : L.Relations 1 := Rel.state
/-- `var` as a symbol of `L`. -/ abbrev sVar : L.Relations 1 := Rel.var
/-- `clock` as a symbol of `L`. -/ abbrev sClock : L.Relations 1 := Rel.clock
/-- `init` as a symbol of `L`. -/ abbrev sInit : L.Relations 1 := Rel.init
/-- `final` as a symbol of `L`. -/ abbrev sFinal : L.Relations 1 := Rel.final
/-- `src` as a symbol of `L`. -/ abbrev sSrc : L.Relations 2 := Rel.src
/-- `dst` as a symbol of `L`. -/ abbrev sDst : L.Relations 2 := Rel.dst
/-- `label` as a symbol of `L`. -/ abbrev sLabel : L.Relations 2 := Rel.label
/-- `reset` as a symbol of `L`. -/ abbrev sReset : L.Relations 2 := Rel.reset
/-- `pRoot` as a symbol of `L`. -/ abbrev sPRoot : L.Relations 2 := Rel.pRoot
/-- `gRoot` as a symbol of `L`. -/ abbrev sGRoot : L.Relations 2 := Rel.gRoot
/-- `left` as a symbol of `L`. -/ abbrev sLeft : L.Relations 2 := Rel.left
/-- `right` as a symbol of `L`. -/ abbrev sRight : L.Relations 2 := Rel.right
/-- `aclock` as a symbol of `L`. -/ abbrev sAclock : L.Relations 2 := Rel.aclock
/-- `op c` as a symbol of `L`. -/ abbrev sOp (c : Cmp) : L.Relations 1 := Rel.op c
/-- `neg` as a symbol of `L`. -/ abbrev sNeg : L.Relations 1 := Rel.neg
/-- `idBit` as a symbol of `L`. -/ abbrev sIdBit : L.Relations 2 := Rel.idBit
/-- `numBit` as a symbol of `L`. -/ abbrev sNumBit : L.Relations 2 := Rel.numBit
/-- `denBit` as a symbol of `L`. -/ abbrev sDenBit : L.Relations 2 := Rel.denBit

/-! ## Flattening predicates and clock conditions

The nodes of a predicate (of a clock condition) are laid out in preorder from
an offset `o`: the root at `o`, then the nodes of the first subterm, then those
of the second. A node record stores the positions of its children. -/

/-- The number of nodes of a predicate. -/
def pcnt : Pred → ℕ
  | .inter P₁ P₂ => 1 + pcnt P₁ + pcnt P₂
  | .compl P => 1 + pcnt P
  | _ => 1

/-- The number of nodes of a clock condition. -/
def gcnt : ClockCond → ℕ
  | .and γ₁ γ₂ => 1 + gcnt γ₁ + gcnt γ₂
  | .or γ₁ γ₂ => 1 + gcnt γ₁ + gcnt γ₂
  | _ => 1

/-- A node of a flattened predicate; children are given by their positions. -/
inductive PRec
  | top
  | typeIs (R : ℕ)
  | attr (A : ℕ) (op : Cmp) (num : ℤ) (den : ℕ)
  | inter (l r : ℕ)
  | compl (c : ℕ)

/-- A node of a flattened clock condition; children are given by their
positions. -/
inductive GRec
  | top
  | atom (z : ℕ) (op : Cmp) (num den : ℕ)
  | and (l r : ℕ)
  | or (l r : ℕ)

/-- The nodes of a predicate, in preorder, from position `o`. -/
def flatP (o : ℕ) : Pred → List PRec
  | .top => [.top]
  | .typeIs R => [.typeIs R]
  | .attr A op num den => [.attr A op num den]
  | .inter P₁ P₂ => .inter (o + 1) (o + 1 + pcnt P₁) :: (flatP (o + 1) P₁ ++ flatP (o + 1 + pcnt P₁) P₂)
  | .compl P => .compl (o + 1) :: flatP (o + 1) P

/-- The nodes of a clock condition, in preorder, from position `o`. -/
def flatG (o : ℕ) : ClockCond → List GRec
  | .top => [.top]
  | .atom z op num den => [.atom z op num den]
  | .and γ₁ γ₂ => .and (o + 1) (o + 1 + gcnt γ₁) :: (flatG (o + 1) γ₁ ++ flatG (o + 1 + gcnt γ₁) γ₂)
  | .or γ₁ γ₂ => .or (o + 1) (o + 1 + gcnt γ₁) :: (flatG (o + 1) γ₁ ++ flatG (o + 1 + gcnt γ₁) γ₂)

/-- The predicates of a list of transitions, flattened one after the other
from position `o`. -/
def flatPs (o : ℕ) : List Transition → List PRec
  | [] => []
  | τ :: ts => flatP o τ.pred ++ flatPs (o + pcnt τ.pred) ts

/-- The clock conditions of a list of transitions, flattened one after the
other from position `o`. -/
def flatGs (o : ℕ) : List Transition → List GRec
  | [] => []
  | τ :: ts => flatG o τ.guard ++ flatGs (o + gcnt τ.guard) ts

/-- The position of the root of the predicate of the `j`-th transition. -/
def pOff (o : ℕ) (ts : List Transition) (j : ℕ) : ℕ :=
  o + ((ts.take j).map fun τ => pcnt τ.pred).sum

/-- The position of the root of the clock condition of the `j`-th
transition. -/
def gOff (o : ℕ) (ts : List Transition) (j : ℕ) : ℕ :=
  o + ((ts.take j).map fun τ => gcnt τ.guard).sum

/-! ## Computations over lists of subterms

The encoder walks predicates and clock conditions with a list of pending
subterms (a stack), one subterm per step, for at most `f` steps (the fuel). -/

/-- The size of an instance, `Problem.size`. -/
def sz : Instance → ℕ := Problem.size

/-- The number of nodes of the predicates of a list, counting at most `f`
nodes. -/
def pcntL : ℕ → List Pred → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | f + 1, .inter P₁ P₂ :: s => 1 + pcntL f (P₁ :: P₂ :: s)
  | f + 1, .compl P :: s => 1 + pcntL f (P :: s)
  | f + 1, .top :: s => 1 + pcntL f s
  | f + 1, .typeIs _ :: s => 1 + pcntL f s
  | f + 1, .attr .. :: s => 1 + pcntL f s

/-- The number of nodes of the clock conditions of a list, counting at most
`f` nodes. -/
def gcntL : ℕ → List ClockCond → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | f + 1, .and γ₁ γ₂ :: s => 1 + gcntL f (γ₁ :: γ₂ :: s)
  | f + 1, .or γ₁ γ₂ :: s => 1 + gcntL f (γ₁ :: γ₂ :: s)
  | f + 1, .top :: s => 1 + gcntL f s
  | f + 1, .atom .. :: s => 1 + gcntL f s

/-- The nodes of the predicates of a list, in preorder, one predicate after
the other, from position `o`, for at most `f` nodes; the positions of the
second children are computed with `pcntL B`. -/
def flatPL (B : ℕ) : ℕ → ℕ → List Pred → List PRec
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | f + 1, o, .top :: s => .top :: flatPL B f (o + 1) s
  | f + 1, o, .typeIs R :: s => .typeIs R :: flatPL B f (o + 1) s
  | f + 1, o, .attr A op num den :: s => .attr A op num den :: flatPL B f (o + 1) s
  | f + 1, o, .inter P₁ P₂ :: s =>
    .inter (o + 1) (o + 1 + pcntL B [P₁]) :: flatPL B f (o + 1) (P₁ :: P₂ :: s)
  | f + 1, o, .compl P :: s => .compl (o + 1) :: flatPL B f (o + 1) (P :: s)

/-- The nodes of the clock conditions of a list, in preorder, one clock
condition after the other, from position `o`, for at most `f` nodes; the
positions of the second children are computed with `gcntL B`. -/
def flatGL (B : ℕ) : ℕ → ℕ → List ClockCond → List GRec
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | f + 1, o, .top :: s => .top :: flatGL B f (o + 1) s
  | f + 1, o, .atom z op num den :: s => .atom z op num den :: flatGL B f (o + 1) s
  | f + 1, o, .and γ₁ γ₂ :: s =>
    .and (o + 1) (o + 1 + gcntL B [γ₁]) :: flatGL B f (o + 1) (γ₁ :: γ₂ :: s)
  | f + 1, o, .or γ₁ γ₂ :: s =>
    .or (o + 1) (o + 1 + gcntL B [γ₁]) :: flatGL B f (o + 1) (γ₁ :: γ₂ :: s)

/-- Whether all denominators in the predicates of a list are nonzero, looking
at most at `f` nodes. -/
def pwfL : ℕ → List Pred → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | f + 1, .attr _ _ _ den :: s => (den != 0) && pwfL f s
  | f + 1, .inter P₁ P₂ :: s => pwfL f (P₁ :: P₂ :: s)
  | f + 1, .compl P :: s => pwfL f (P :: s)
  | f + 1, .top :: s => pwfL f s
  | f + 1, .typeIs _ :: s => pwfL f s

/-- Whether all atoms in the clock conditions of a list test a clock below
`nc` and have a nonzero denominator, looking at most at `f` nodes. -/
def gwfL (nc : ℕ) : ℕ → List ClockCond → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | f + 1, .atom z _ _ den :: s => (decide (z < nc) && den != 0) && gwfL nc f s
  | f + 1, .and γ₁ γ₂ :: s => gwfL nc f (γ₁ :: γ₂ :: s)
  | f + 1, .or γ₁ γ₂ :: s => gwfL nc f (γ₁ :: γ₂ :: s)
  | f + 1, .top :: s => gwfL nc f s

/-! ## The layout of an encoded timed CEA -/

/-- The length `|T| + 1` of the index block. -/
def K (T : Instance) : ℕ := sz T + 1

/-- The position of the first predicate node (the transitions come right after
the index block, in list order). -/
def pBase (T : Instance) : ℕ := K T + T.trans.length

/-- The flattened predicates. -/
def pRecs (T : Instance) : List PRec :=
  flatPL (sz T) (sz T) (pBase T) (T.trans.map Transition.pred)

/-- The position of the first clock-condition node. -/
def gBase (T : Instance) : ℕ := pBase T + (pRecs T).length

/-- The flattened clock conditions. -/
def gRecs (T : Instance) : List GRec :=
  flatGL (sz T) (sz T) (gBase T) (T.trans.map Transition.guard)

/-- The position of the root of the predicate of the `j`-th transition. -/
def pRootPos (T : Instance) (j : ℕ) : ℕ :=
  pBase T + pcntL (sz T) ((T.trans.take j).map Transition.pred)

/-- The position of the root of the clock condition of the `j`-th
transition. -/
def gRootPos (T : Instance) (j : ℕ) : ℕ :=
  gBase T + gcntL (sz T) ((T.trans.take j).map Transition.guard)

/-- The number of elements of the universe. -/
def N (T : Instance) : ℕ := gBase T + (gRecs T).length

/-- What sits at a position of the universe. -/
inductive Info
  | idx
  | tr (j : ℕ) (τ : Transition)
  | pn (r : PRec)
  | gn (r : GRec)
  | out

/-- What sits at position `a` of the universe of `T`. -/
def info (T : Instance) (a : ℕ) : Info :=
  if a < K T then .idx
  else match T.trans[a - K T]? with
  | some τ => .tr (a - K T) τ
  | none => match (pRecs T)[a - pBase T]? with
    | some r => .pn r
    | none => match (gRecs T)[a - gBase T]? with
      | some r => .gn r
      | none => .out

/-- The sort of a position. -/
def kindOf (T : Instance) (a : ℕ) : Kind :=
  match info T a with
  | .idx => .idx
  | .tr _ _ => .trans
  | .pn .top => .pTop
  | .pn (.typeIs _) => .pType
  | .pn (.attr ..) => .pAttr
  | .pn (.inter ..) => .pInter
  | .pn (.compl _) => .pCompl
  | .gn .top => .cTop
  | .gn (.atom ..) => .cAtom
  | .gn (.and ..) => .cAnd
  | .gn (.or ..) => .cOr
  | .out => .idx

/-- The relations of the encoding of a well-formed timed CEA, on positions. -/
def encRel (T : Instance) : ∀ {n}, L.Relations n → (Fin n → ℕ) → Bool
  | _, .lt, x => decide (x 0 < x 1)
  | _, .kind k, x => decide (kindOf T (x 0) = k)
  | _, .state, x => decide (x 0 < T.numStates)
  | _, .var, x => decide (x 0 < T.numVars)
  | _, .clock, x => decide (x 0 < T.numClocks)
  | _, .init, x => decide (x 0 = T.init)
  | _, .final, x => decide (x 0 ∈ T.final)
  | _, .src, x => match info T (x 0) with
    | .tr _ τ => decide (x 1 = τ.src)
    | _ => false
  | _, .dst, x => match info T (x 0) with
    | .tr _ τ => decide (x 1 = τ.dst)
    | _ => false
  | _, .label, x => match info T (x 0) with
    | .tr _ τ => decide (x 1 ∈ τ.labels)
    | _ => false
  | _, .reset, x => match info T (x 0) with
    | .tr _ τ => decide (x 1 ∈ τ.resets)
    | _ => false
  | _, .pRoot, x => match info T (x 0) with
    | .tr j _ => decide (x 1 = pRootPos T j)
    | _ => false
  | _, .gRoot, x => match info T (x 0) with
    | .tr j _ => decide (x 1 = gRootPos T j)
    | _ => false
  | _, .left, x => match info T (x 0) with
    | .pn (.inter l _) => decide (x 1 = l)
    | .pn (.compl c) => decide (x 1 = c)
    | .gn (.and l _) => decide (x 1 = l)
    | .gn (.or l _) => decide (x 1 = l)
    | _ => false
  | _, .right, x => match info T (x 0) with
    | .pn (.inter _ r) => decide (x 1 = r)
    | .gn (.and _ r) => decide (x 1 = r)
    | .gn (.or _ r) => decide (x 1 = r)
    | _ => false
  | _, .aclock, x => match info T (x 0) with
    | .gn (.atom z _ _ _) => decide (x 1 = z)
    | _ => false
  | _, .op c, x => match info T (x 0) with
    | .pn (.attr _ c' _ _) => decide (c = c')
    | .gn (.atom _ c' _ _) => decide (c = c')
    | _ => false
  | _, .neg, x => match info T (x 0) with
    | .pn (.attr _ _ num _) => decide (num < 0)
    | _ => false
  | _, .idBit, x => match info T (x 0) with
    | .pn (.typeIs R) => decide (x 1 < K T) && R.testBit (x 1)
    | .pn (.attr A _ _ _) => decide (x 1 < K T) && A.testBit (x 1)
    | _ => false
  | _, .numBit, x => match info T (x 0) with
    | .pn (.attr _ _ num _) => decide (x 1 < K T) && num.natAbs.testBit (x 1)
    | .gn (.atom _ _ num _) => decide (x 1 < K T) && num.testBit (x 1)
    | _ => false
  | _, .denBit, x => match info T (x 0) with
    | .pn (.attr _ _ _ den) => decide (x 1 < K T) && den.testBit (x 1)
    | .gn (.atom _ _ _ den) => decide (x 1 < K T) && den.testBit (x 1)
    | _ => false

/-! ## Sizes -/

theorem length_flatP (o : ℕ) (P : Pred) : (flatP o P).length = pcnt P := by
  induction P generalizing o with
  | inter P₁ P₂ h₁ h₂ => simp [flatP, pcnt, h₁, h₂]; omega
  | compl P h => simp [flatP, pcnt, h]; omega
  | _ => rfl

theorem length_flatG (o : ℕ) (γ : ClockCond) : (flatG o γ).length = gcnt γ := by
  induction γ generalizing o with
  | and γ₁ γ₂ h₁ h₂ => simp [flatG, gcnt, h₁, h₂]; omega
  | or γ₁ γ₂ h₁ h₂ => simp [flatG, gcnt, h₁, h₂]; omega
  | _ => rfl

theorem length_flatPs (o : ℕ) (ts : List Transition) :
    (flatPs o ts).length = (ts.map fun τ => pcnt τ.pred).sum := by
  induction ts generalizing o with
  | nil => rfl
  | cons τ ts h => simp [flatPs, length_flatP, h]

theorem length_flatGs (o : ℕ) (ts : List Transition) :
    (flatGs o ts).length = (ts.map fun τ => gcnt τ.guard).sum := by
  induction ts generalizing o with
  | nil => rfl
  | cons τ ts h => simp [flatGs, length_flatG, h]

theorem pcnt_le_size (P : Pred) : pcnt P ≤ P.size := by
  induction P with
  | inter P₁ P₂ h₁ h₂ => simp only [pcnt, Pred.size]; omega
  | compl P h => simp only [pcnt, Pred.size]; omega
  | _ => simp only [pcnt, Pred.size]; omega

theorem gcnt_le_size (γ : ClockCond) : gcnt γ ≤ γ.size := by
  induction γ with
  | and γ₁ γ₂ h₁ h₂ => simp only [gcnt, ClockCond.size]; omega
  | or γ₁ γ₂ h₁ h₂ => simp only [gcnt, ClockCond.size]; omega
  | _ => simp only [gcnt, ClockCond.size]; omega

theorem trans_cnt_le (ts : List Transition) :
    ts.length + (ts.map fun τ => pcnt τ.pred).sum + (ts.map fun τ => gcnt τ.guard).sum ≤
      (ts.map Transition.size).sum := by
  induction ts with
  | nil => simp
  | cons τ ts h =>
    have h₁ := pcnt_le_size τ.pred
    have h₂ := gcnt_le_size τ.guard
    have h₃ : τ.pred.size + τ.guard.size + 1 ≤ τ.size := by
      simp only [Transition.size]; omega
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem trans_size_le {T : Instance} {τ : Transition} (h : τ ∈ T.trans) : τ.size ≤ size T := by
  have := List.single_le_sum (l := T.trans.map Transition.size) (fun _ _ => Nat.zero_le _) _
    (List.mem_map_of_mem h)
  simp only [size]; omega

theorem sz_eq (T : Instance) : sz T = size T := rfl

/-! ## The computations over lists of subterms -/

theorem pcntL_nil (f : ℕ) : pcntL f [] = 0 := by cases f <;> rfl

theorem gcntL_nil (f : ℕ) : gcntL f [] = 0 := by cases f <;> rfl

theorem pcntL_cons (P : Pred) (s : List Pred) (f : ℕ) (h : pcnt P ≤ f) :
    pcntL f (P :: s) = pcnt P + pcntL (f - pcnt P) s := by
  induction P generalizing f s with
  | inter P₁ P₂ h₁ h₂ =>
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [pcnt] at h; omega⟩
    simp only [pcnt] at h ⊢
    simp only [pcntL]
    rw [h₁ _ _ (by omega), h₂ _ _ (by omega),
      show f + 1 - (1 + pcnt P₁ + pcnt P₂) = f - pcnt P₁ - pcnt P₂ by omega]
    omega
  | compl P ih =>
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [pcnt] at h; omega⟩
    simp only [pcnt] at h ⊢
    simp only [pcntL]
    rw [ih _ _ (by omega), show f + 1 - (1 + pcnt P) = f - pcnt P by omega]
    omega
  | _ =>
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [pcnt] at h; omega⟩
    simp [pcntL, pcnt]

theorem gcntL_cons (γ : ClockCond) (s : List ClockCond) (f : ℕ) (h : gcnt γ ≤ f) :
    gcntL f (γ :: s) = gcnt γ + gcntL (f - gcnt γ) s := by
  induction γ generalizing f s with
  | and γ₁ γ₂ h₁ h₂ | or γ₁ γ₂ h₁ h₂ =>
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [gcnt] at h; omega⟩
    simp only [gcnt] at h ⊢
    simp only [gcntL]
    rw [h₁ _ _ (by omega), h₂ _ _ (by omega),
      show f + 1 - (1 + gcnt γ₁ + gcnt γ₂) = f - gcnt γ₁ - gcnt γ₂ by omega]
    omega
  | _ =>
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [gcnt] at h; omega⟩
    simp [gcntL, gcnt]

theorem pcntL_eq (l : List Pred) (f : ℕ) (h : (l.map pcnt).sum ≤ f) :
    pcntL f l = (l.map pcnt).sum := by
  induction l generalizing f with
  | nil => exact pcntL_nil f
  | cons P l ih =>
    simp only [List.map_cons, List.sum_cons] at h ⊢
    rw [pcntL_cons P l f (by omega), ih _ (by omega)]

theorem gcntL_eq (l : List ClockCond) (f : ℕ) (h : (l.map gcnt).sum ≤ f) :
    gcntL f l = (l.map gcnt).sum := by
  induction l generalizing f with
  | nil => exact gcntL_nil f
  | cons γ l ih =>
    simp only [List.map_cons, List.sum_cons] at h ⊢
    rw [gcntL_cons γ l f (by omega), ih _ (by omega)]

theorem pcntL_single (P : Pred) (f : ℕ) (h : pcnt P ≤ f) : pcntL f [P] = pcnt P := by
  rw [pcntL_cons P [] f h, pcntL_nil]; rfl

theorem gcntL_single (γ : ClockCond) (f : ℕ) (h : gcnt γ ≤ f) : gcntL f [γ] = gcnt γ := by
  rw [gcntL_cons γ [] f h, gcntL_nil]; rfl

theorem flatPL_nil (B f o : ℕ) : flatPL B f o [] = [] := by cases f <;> rfl

theorem flatGL_nil (B f o : ℕ) : flatGL B f o [] = [] := by cases f <;> rfl

theorem flatPL_cons (B : ℕ) (P : Pred) (s : List Pred) (f o : ℕ) (h : pcnt P ≤ f)
    (hB : pcnt P ≤ B) :
    flatPL B f o (P :: s) = flatP o P ++ flatPL B (f - pcnt P) (o + pcnt P) s := by
  induction P generalizing f o s with
  | inter P₁ P₂ h₁ h₂ =>
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [pcnt] at h; omega⟩
    simp only [pcnt] at h hB ⊢
    simp only [flatPL, flatP, pcntL_single P₁ B (by omega)]
    rw [h₁ _ _ _ (by omega) (by omega), h₂ _ _ _ (by omega) (by omega),
      show f + 1 - (1 + pcnt P₁ + pcnt P₂) = f - pcnt P₁ - pcnt P₂ by omega,
      show o + (1 + pcnt P₁ + pcnt P₂) = o + 1 + pcnt P₁ + pcnt P₂ by omega]
    simp
  | compl P ih =>
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [pcnt] at h; omega⟩
    simp only [pcnt] at h hB ⊢
    simp only [flatPL, flatP]
    rw [ih _ _ _ (by omega) (by omega), show f + 1 - (1 + pcnt P) = f - pcnt P by omega,
      show o + (1 + pcnt P) = o + 1 + pcnt P by omega]
    simp
  | _ =>
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [pcnt] at h; omega⟩
    simp [flatPL, flatP, pcnt]

theorem flatGL_cons (B : ℕ) (γ : ClockCond) (s : List ClockCond) (f o : ℕ) (h : gcnt γ ≤ f)
    (hB : gcnt γ ≤ B) :
    flatGL B f o (γ :: s) = flatG o γ ++ flatGL B (f - gcnt γ) (o + gcnt γ) s := by
  induction γ generalizing f o s with
  | and γ₁ γ₂ h₁ h₂ | or γ₁ γ₂ h₁ h₂ =>
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [gcnt] at h; omega⟩
    simp only [gcnt] at h hB ⊢
    simp only [flatGL, flatG, gcntL_single γ₁ B (by omega)]
    rw [h₁ _ _ _ (by omega) (by omega), h₂ _ _ _ (by omega) (by omega),
      show f + 1 - (1 + gcnt γ₁ + gcnt γ₂) = f - gcnt γ₁ - gcnt γ₂ by omega,
      show o + (1 + gcnt γ₁ + gcnt γ₂) = o + 1 + gcnt γ₁ + gcnt γ₂ by omega]
    simp
  | _ =>
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [gcnt] at h; omega⟩
    simp [flatGL, flatG, gcnt]

theorem flatPL_eq (B : ℕ) (ts : List Transition) (f o : ℕ)
    (h : (ts.map fun τ => pcnt τ.pred).sum ≤ f) (hB : (ts.map fun τ => pcnt τ.pred).sum ≤ B) :
    flatPL B f o (ts.map Transition.pred) = flatPs o ts := by
  induction ts generalizing f o with
  | nil => exact flatPL_nil B f o
  | cons τ ts ih =>
    simp only [List.map_cons, List.sum_cons] at h hB
    rw [List.map_cons, flatPL_cons B _ _ _ _ (by omega) (by omega), ih _ _ (by omega) (by omega)]
    rfl

theorem flatGL_eq (B : ℕ) (ts : List Transition) (f o : ℕ)
    (h : (ts.map fun τ => gcnt τ.guard).sum ≤ f) (hB : (ts.map fun τ => gcnt τ.guard).sum ≤ B) :
    flatGL B f o (ts.map Transition.guard) = flatGs o ts := by
  induction ts generalizing f o with
  | nil => exact flatGL_nil B f o
  | cons τ ts ih =>
    simp only [List.map_cons, List.sum_cons] at h hB
    rw [List.map_cons, flatGL_cons B _ _ _ _ (by omega) (by omega), ih _ _ (by omega) (by omega)]
    rfl

theorem pcnt_sum_le (T : Instance) : (T.trans.map fun τ => pcnt τ.pred).sum ≤ sz T := by
  have := trans_cnt_le T.trans
  simp only [sz_eq, size]; omega

theorem gcnt_sum_le (T : Instance) : (T.trans.map fun τ => gcnt τ.guard).sum ≤ sz T := by
  have := trans_cnt_le T.trans
  simp only [sz_eq, size]; omega

theorem pRecs_eq (T : Instance) : pRecs T = flatPs (pBase T) T.trans :=
  flatPL_eq _ _ _ _ (pcnt_sum_le T) (pcnt_sum_le T)

theorem gRecs_eq (T : Instance) : gRecs T = flatGs (gBase T) T.trans :=
  flatGL_eq _ _ _ _ (gcnt_sum_le T) (gcnt_sum_le T)

theorem sum_take_le {α : Type} (g : α → ℕ) (l : List α) (j : ℕ) :
    ((l.take j).map g).sum ≤ (l.map g).sum := by
  rw [List.map_take, ← List.sum_take_add_sum_drop (l.map g) j]
  omega

@[simp] theorem pRootPos_eq (T : Instance) (j : ℕ) : pRootPos T j = pOff (pBase T) T.trans j := by
  have h := le_trans (sum_take_le (fun τ => pcnt τ.pred) T.trans j) (pcnt_sum_le T)
  rw [pRootPos, pOff, pcntL_eq _ _ (by rwa [List.map_map])]
  simp only [List.map_map]
  rfl

@[simp] theorem gRootPos_eq (T : Instance) (j : ℕ) : gRootPos T j = gOff (gBase T) T.trans j := by
  have h := le_trans (sum_take_le (fun τ => gcnt τ.guard) T.trans j) (gcnt_sum_le T)
  rw [gRootPos, gOff, gcntL_eq _ _ (by rwa [List.map_map])]
  simp only [List.map_map]
  rfl

/-! ## Decidability of well-formedness -/

theorem pwfL_cons (P : Pred) (s : List Pred) (f : ℕ) (h : pcnt P ≤ f) :
    pwfL f (P :: s) = true ↔ P.WellFormed ∧ pwfL (f - pcnt P) s = true := by
  induction P generalizing f s with
  | inter P₁ P₂ h₁ h₂ =>
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [pcnt] at h; omega⟩
    simp only [pcnt] at h ⊢
    simp only [pwfL, Pred.WellFormed]
    rw [h₁ _ _ (by omega), h₂ _ _ (by omega),
      show f + 1 - (1 + pcnt P₁ + pcnt P₂) = f - pcnt P₁ - pcnt P₂ by omega, and_assoc]
  | compl P ih =>
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [pcnt] at h; omega⟩
    simp only [pcnt] at h ⊢
    simp only [pwfL, Pred.WellFormed]
    rw [ih _ _ (by omega), show f + 1 - (1 + pcnt P) = f - pcnt P by omega]
  | _ =>
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [pcnt] at h; omega⟩
    simp [pwfL, pcnt, Pred.WellFormed]

theorem gwfL_cons (nc : ℕ) (γ : ClockCond) (s : List ClockCond) (f : ℕ) (h : gcnt γ ≤ f) :
    gwfL nc f (γ :: s) = true ↔
      (γ.WellFormed ∧ γ.clocks ⊆ Finset.range nc) ∧ gwfL nc (f - gcnt γ) s = true := by
  induction γ generalizing f s with
  | and γ₁ γ₂ h₁ h₂ | or γ₁ γ₂ h₁ h₂ =>
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [gcnt] at h; omega⟩
    simp only [gcnt] at h ⊢
    simp only [gwfL, ClockCond.WellFormed, ClockCond.clocks, Finset.union_subset_iff]
    rw [h₁ _ _ (by omega), h₂ _ _ (by omega),
      show f + 1 - (1 + gcnt γ₁ + gcnt γ₂) = f - gcnt γ₁ - gcnt γ₂ by omega]
    tauto
  | atom z op num den =>
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [gcnt] at h; omega⟩
    simp [gwfL, gcnt, ClockCond.WellFormed, ClockCond.clocks]
    tauto
  | top =>
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [gcnt] at h; omega⟩
    simp [gwfL, gcnt, ClockCond.WellFormed, ClockCond.clocks]

theorem pwfL_single (P : Pred) (f : ℕ) (h : pcnt P ≤ f) : pwfL f [P] = true ↔ P.WellFormed := by
  rw [pwfL_cons P [] f h]
  cases f - pcnt P <;> simp [pwfL]

theorem gwfL_single (nc : ℕ) (γ : ClockCond) (f : ℕ) (h : gcnt γ ≤ f) :
    gwfL nc f [γ] = true ↔ γ.WellFormed ∧ γ.clocks ⊆ Finset.range nc := by
  rw [gwfL_cons nc γ [] f h]
  cases f - gcnt γ <;> simp [gwfL]

/-- `Problem.Instance.WellFormed`, as a computation. -/
def wfB (T : Instance) : Bool :=
  decide (T.init < T.numStates) && decide (∀ q ∈ T.final, q < T.numStates) &&
    T.trans.all fun τ =>
      decide (τ.src < T.numStates) && decide (τ.dst < T.numStates) &&
        decide (∀ x ∈ τ.labels, x < T.numVars) && decide (∀ z ∈ τ.resets, z < T.numClocks) &&
        gwfL T.numClocks (sz T) [τ.guard] && pwfL (sz T) [τ.pred]

theorem wfB_iff (T : Instance) : wfB T = true ↔ T.WellFormed := by
  have hp : ∀ τ ∈ T.trans, pcnt τ.pred ≤ sz T ∧ gcnt τ.guard ≤ sz T := fun τ hτ => by
    have h1 := trans_size_le hτ
    have h2 := pcnt_le_size τ.pred
    have h3 := gcnt_le_size τ.guard
    simp only [Transition.size] at h1
    rw [sz_eq]; omega
  simp only [wfB, Instance.WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    and_assoc]
  refine and_congr_right' (and_congr_right' (forall₂_congr fun τ hτ => ?_))
  rw [gwfL_single _ _ _ (hp τ hτ).2, pwfL_single _ _ (hp τ hτ).1]
  simp only [Finset.subset_iff, Finset.mem_range]
  tauto

instance : DecidablePred Instance.WellFormed := fun T => decidable_of_iff _ (wfB_iff T)

/-- The encoder: on a well-formed timed CEA, the relations `encRel`; on data
that do not describe a timed CEA, the structure with no relations. -/
def encBool (T : Instance) {n : ℕ} (R : L.Relations n) (x : Fin n → Fin (N T)) : Bool :=
  if T.WellFormed then encRel T R (fun j => (x j).val) else false

theorem N_eq (T : Instance) :
    N T = K T + T.trans.length + (T.trans.map fun τ => pcnt τ.pred).sum +
      (T.trans.map fun τ => gcnt τ.guard).sum := by
  simp [N, gBase, pBase, gRecs_eq, pRecs_eq, length_flatPs, length_flatGs]

theorem N_le (T : Instance) : N T ≤ 2 * (size T + 1) := by
  have h := trans_cnt_le T.trans
  have h' : (T.trans.map Transition.size).sum ≤ size T := by simp only [size]; omega
  rw [N_eq]; simp only [K, sz_eq]; omega

theorem size_lt_N (T : Instance) : size T < N T := by
  rw [N_eq]; simp only [K, sz_eq]; omega

/-- The encoding of timed CEA: the universe is `Fin (N T)`, laid out as the
index block, the transitions, the predicate nodes and the clock-condition
nodes, in this order. -/
def encoding : Encoding L Instance where
  size := size
  Univ T := Fin (N T)
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool T _ R x := encBool T R x
  card_le := Encoding.linear_bound (c := 2) fun T => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact N_le T
  le_card := Encoding.linear_bound (c := 1) fun T => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    have := size_lt_N T
    omega

theorem encoding_size : encoding.size = Problem.size := rfl

/-! ## Invariants of the flattening -/

/-- The children of a predicate node at position `p` lie strictly after it and
before `hi`. -/
def PPtr (p hi : ℕ) : PRec → Prop
  | .inter l r => p < l ∧ l < hi ∧ p < r ∧ r < hi
  | .compl c => p < c ∧ c < hi
  | _ => True

/-- The children of a clock-condition node at position `p` lie strictly after
it and before `hi`. -/
def GPtr (p hi : ℕ) : GRec → Prop
  | .and l r => p < l ∧ l < hi ∧ p < r ∧ r < hi
  | .or l r => p < l ∧ l < hi ∧ p < r ∧ r < hi
  | _ => True

theorem PPtr.mono {p hi hi' : ℕ} {r : PRec} (h : PPtr p hi r) (hh : hi ≤ hi') : PPtr p hi' r := by
  cases r <;> simp only [PPtr] at h ⊢ <;> omega

theorem GPtr.mono {p hi hi' : ℕ} {r : GRec} (h : GPtr p hi r) (hh : hi ≤ hi') : GPtr p hi' r := by
  cases r <;> simp only [GPtr] at h ⊢ <;> omega

theorem pcnt_pos (P : Pred) : 0 < pcnt P := by cases P <;> simp [pcnt]

theorem gcnt_pos (γ : ClockCond) : 0 < gcnt γ := by cases γ <;> simp [gcnt]

theorem getElem?_append_cons {α : Type} {l₁ l₂ : List α} {k : ℕ} {r : α}
    (h : (l₁ ++ l₂)[k]? = some r) :
    (k < l₁.length ∧ l₁[k]? = some r) ∨ (l₁.length ≤ k ∧ l₂[k - l₁.length]? = some r) := by
  by_cases hk : k < l₁.length
  · left; rw [List.getElem?_append_left hk] at h; exact ⟨hk, h⟩
  · right; rw [List.getElem?_append_right (by omega)] at h; exact ⟨by omega, h⟩

theorem flatP_ptr (P : Pred) (o k : ℕ) (r : PRec) (hk : (flatP o P)[k]? = some r) :
    PPtr (o + k) (o + pcnt P) r := by
  induction P generalizing o k with
  | inter P₁ P₂ h₁ h₂ =>
    have c₁ := pcnt_pos P₁
    have c₂ := pcnt_pos P₂
    rcases k with _ | k
    · simp only [flatP, List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk; simp only [PPtr, pcnt]; omega
    · simp only [flatP, List.getElem?_cons_succ] at hk
      rcases getElem?_append_cons hk with ⟨hk', h⟩ | ⟨hk', h⟩
      · have := h₁ (o + 1) k h
        rw [length_flatP] at hk'
        exact (show o + (k + 1) = o + 1 + k by omega) ▸ this.mono (by simp only [pcnt]; omega)
      · rw [length_flatP] at hk' h
        have := h₂ _ _ h
        refine (show o + (k + 1) = o + 1 + pcnt P₁ + (k - pcnt P₁) by omega) ▸ this.mono ?_
        simp only [pcnt]; omega
  | compl P h =>
    rcases k with _ | k
    · have := pcnt_pos P
      simp only [flatP, List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk; simp only [PPtr, pcnt]; omega
    · simp only [flatP, List.getElem?_cons_succ] at hk
      have := h (o + 1) k hk
      exact (show o + (k + 1) = o + 1 + k by omega) ▸ this.mono (by simp only [pcnt]; omega)
  | _ =>
    rcases k with _ | k
    · simp only [flatP, List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk; simp [PPtr]
    · simp [flatP] at hk

theorem flatG_ptr (γ : ClockCond) (o k : ℕ) (r : GRec) (hk : (flatG o γ)[k]? = some r) :
    GPtr (o + k) (o + gcnt γ) r := by
  induction γ generalizing o k with
  | and γ₁ γ₂ h₁ h₂ | or γ₁ γ₂ h₁ h₂ =>
    have c₁ := gcnt_pos γ₁
    have c₂ := gcnt_pos γ₂
    rcases k with _ | k
    · simp only [flatG, List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk; simp only [GPtr, gcnt]; omega
    · simp only [flatG, List.getElem?_cons_succ] at hk
      rcases getElem?_append_cons hk with ⟨hk', h⟩ | ⟨hk', h⟩
      · have := h₁ (o + 1) k h
        rw [length_flatG] at hk'
        exact (show o + (k + 1) = o + 1 + k by omega) ▸ this.mono (by simp only [gcnt]; omega)
      · rw [length_flatG] at hk' h
        have := h₂ _ _ h
        refine (show o + (k + 1) = o + 1 + gcnt γ₁ + (k - gcnt γ₁) by omega) ▸ this.mono ?_
        simp only [gcnt]; omega
  | _ =>
    rcases k with _ | k
    · simp only [flatG, List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk; simp [GPtr]
    · simp [flatG] at hk

theorem flatPs_ptr (ts : List Transition) (o k : ℕ) (r : PRec) (hk : (flatPs o ts)[k]? = some r) :
    PPtr (o + k) (o + (flatPs o ts).length) r := by
  induction ts generalizing o k with
  | nil => simp [flatPs] at hk
  | cons τ ts ih =>
    simp only [flatPs, List.length_append, length_flatP] at hk ⊢
    rcases getElem?_append_cons hk with ⟨hk', h⟩ | ⟨hk', h⟩
    · exact (flatP_ptr τ.pred o k r h).mono (by omega)
    · rw [length_flatP] at hk' h
      have := ih _ _ h
      refine (show o + k = o + pcnt τ.pred + (k - pcnt τ.pred) by omega) ▸ this.mono ?_
      omega

theorem flatGs_ptr (ts : List Transition) (o k : ℕ) (r : GRec) (hk : (flatGs o ts)[k]? = some r) :
    GPtr (o + k) (o + (flatGs o ts).length) r := by
  induction ts generalizing o k with
  | nil => simp [flatGs] at hk
  | cons τ ts ih =>
    simp only [flatGs, List.length_append, length_flatG] at hk ⊢
    rcases getElem?_append_cons hk with ⟨hk', h⟩ | ⟨hk', h⟩
    · exact (flatG_ptr τ.guard o k r h).mono (by omega)
    · rw [length_flatG] at hk' h
      have := ih _ _ h
      refine (show o + k = o + gcnt τ.guard + (k - gcnt τ.guard) by omega) ▸ this.mono ?_
      omega

/-- The data of a predicate leaf fit in `B` bits, and denominators are
nonzero. -/
def PRecOK (B : ℕ) : PRec → Prop
  | .typeIs R => R < 2 ^ B
  | .attr A _ num den => A < 2 ^ B ∧ num.natAbs < 2 ^ B ∧ den < 2 ^ B ∧ den ≠ 0
  | _ => True

/-- The data of a clock-condition leaf fit in `B` bits, its clock is below
`nc`, and denominators are nonzero. -/
def GRecOK (B nc : ℕ) : GRec → Prop
  | .atom z _ num den => z < nc ∧ num < 2 ^ B ∧ den < 2 ^ B ∧ den ≠ 0
  | _ => True

theorem lt_two_pow_of_natSize {n B : ℕ} (h : natSize n ≤ B) : n < 2 ^ B :=
  lt_of_lt_of_le (Nat.lt_size_self n)
    (Nat.pow_le_pow_right (by norm_num) (le_trans (le_max_left _ _) h))

theorem flatP_ok (P : Pred) (o B : ℕ) (hw : P.WellFormed) (hs : P.size ≤ B) :
    ∀ r ∈ flatP o P, PRecOK B r := by
  induction P generalizing o with
  | top => simp [flatP, PRecOK]
  | typeIs R =>
    simp only [flatP, List.mem_singleton, forall_eq, PRecOK]
    exact lt_two_pow_of_natSize (by simp only [Pred.size] at hs; omega)
  | attr A op num den =>
    simp only [flatP, List.mem_singleton, forall_eq, PRecOK]
    simp only [Pred.size, intSize] at hs
    simp only [Pred.WellFormed] at hw
    exact ⟨lt_two_pow_of_natSize (by omega), lt_two_pow_of_natSize (by omega),
      lt_two_pow_of_natSize (by omega), hw⟩
  | inter P₁ P₂ h₁ h₂ =>
    simp only [Pred.size] at hs
    simp only [Pred.WellFormed] at hw
    intro r hr
    simp only [flatP, List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | hr | hr
    · trivial
    · exact h₁ _ hw.1 (by omega) r hr
    · exact h₂ _ hw.2 (by omega) r hr
  | compl P h =>
    simp only [Pred.size] at hs
    simp only [Pred.WellFormed] at hw
    intro r hr
    simp only [flatP, List.mem_cons] at hr
    rcases hr with rfl | hr
    · trivial
    · exact h _ hw (by omega) r hr

theorem flatG_ok (γ : ClockCond) (o B nc : ℕ) (hw : γ.WellFormed)
    (hc : γ.clocks ⊆ Finset.range nc) (hs : γ.size ≤ B) :
    ∀ r ∈ flatG o γ, GRecOK B nc r := by
  induction γ generalizing o with
  | top => simp [flatG, GRecOK]
  | atom z op num den =>
    simp only [flatG, List.mem_singleton, forall_eq, GRecOK]
    simp only [ClockCond.size] at hs
    simp only [ClockCond.WellFormed] at hw
    simp only [ClockCond.clocks, Finset.singleton_subset_iff, Finset.mem_range] at hc
    exact ⟨hc, lt_two_pow_of_natSize (by omega), lt_two_pow_of_natSize (by omega), hw⟩
  | and γ₁ γ₂ h₁ h₂ | or γ₁ γ₂ h₁ h₂ =>
    simp only [ClockCond.size] at hs
    simp only [ClockCond.WellFormed] at hw
    simp only [ClockCond.clocks, Finset.union_subset_iff] at hc
    intro r hr
    simp only [flatG, List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | hr | hr
    · trivial
    · exact h₁ _ hw.1 hc.1 (by omega) r hr
    · exact h₂ _ hw.2 hc.2 (by omega) r hr

theorem mem_flatPs {r : PRec} {o : ℕ} {ts : List Transition} (h : r ∈ flatPs o ts) :
    ∃ τ ∈ ts, ∃ o', r ∈ flatP o' τ.pred := by
  induction ts generalizing o with
  | nil => simp [flatPs] at h
  | cons τ ts ih =>
    simp only [flatPs, List.mem_append] at h
    rcases h with h | h
    · exact ⟨τ, List.mem_cons_self, o, h⟩
    · obtain ⟨τ', h', o', h''⟩ := ih h
      exact ⟨τ', List.mem_cons_of_mem _ h', o', h''⟩

theorem mem_flatGs {r : GRec} {o : ℕ} {ts : List Transition} (h : r ∈ flatGs o ts) :
    ∃ τ ∈ ts, ∃ o', r ∈ flatG o' τ.guard := by
  induction ts generalizing o with
  | nil => simp [flatGs] at h
  | cons τ ts ih =>
    simp only [flatGs, List.mem_append] at h
    rcases h with h | h
    · exact ⟨τ, List.mem_cons_self, o, h⟩
    · obtain ⟨τ', h', o', h''⟩ := ih h
      exact ⟨τ', List.mem_cons_of_mem _ h', o', h''⟩

theorem pRecs_ok {T : Instance} (hT : T.WellFormed) : ∀ r ∈ pRecs T, PRecOK (K T) r := by
  intro r hr
  rw [pRecs_eq] at hr
  obtain ⟨τ, hτ, o', h⟩ := mem_flatPs hr
  have hs := trans_size_le hτ
  have := (hT.2.2 τ hτ)
  refine flatP_ok τ.pred o' (K T) this.2.2.2.2.2.2 ?_ r h
  simp only [Transition.size] at hs; simp only [K, sz_eq]; omega

theorem gRecs_ok {T : Instance} (hT : T.WellFormed) :
    ∀ r ∈ gRecs T, GRecOK (K T) T.numClocks r := by
  intro r hr
  rw [gRecs_eq] at hr
  obtain ⟨τ, hτ, o', h⟩ := mem_flatGs hr
  have hs := trans_size_le hτ
  have := (hT.2.2 τ hτ)
  refine flatG_ok τ.guard o' (K T) T.numClocks this.2.2.2.2.2.1 this.2.2.2.2.1 ?_ r h
  simp only [Transition.size] at hs; simp only [K, sz_eq]; omega

/-! ## The decoder

A presented structure is first relabeled along its order `lt` (when `lt` is a
strict linear order), so that position `k` is the `k`-th element; the timed CEA
is then read off positions: a state, variable or clock is the position of its
index element, a number is the sum of `2 ^ k` over the positions `k` of its `1`
bits. -/

section Decoder

variable (S : FinPresentation L)

/-- The order of a presentation. -/
def ltB (a b : Fin S.card) : Bool := S.relBool sLt ![a, b]

/-- Is the order of a presentation a strict linear order? -/
def isLinB : Bool :=
  decide (∀ a b c : Fin S.card, ltB S a a = false ∧
    (ltB S a b = true → ltB S b c = true → ltB S a c = true) ∧
    (ltB S a b = true ∨ a = b ∨ ltB S b a = true))

/-- The number of elements below an element. -/
def rank (a : Fin S.card) : ℕ := (Finset.univ.filter fun b => ltB S b a).card

/-- The element of rank `k`. -/
def unrank (k : Fin S.card) : Fin S.card :=
  ((List.finRange S.card).find? fun a => rank S a == k.val).getD k

/-- The presentation relabeled along its order: position `k` holds the element
of rank `k`. -/
def canon : FinPresentation L :=
  let perm := Array.ofFn (unrank S)
  ⟨S.card, fun R x => S.relBool R (fun j => perm[(x j).val]'(by simp [perm]))⟩

theorem canon_card : (canon S).card = S.card := rfl

theorem canon_relBool {n : ℕ} (R : L.Relations n) (x : Fin n → Fin (canon S).card) :
    (canon S).relBool R x = S.relBool R (unrank S ∘ x) := by
  simp only [canon, Array.getElem_ofFn]
  rfl

/-- A unary relation of a presentation. -/
def r1 (R : L.Relations 1) (a : Fin S.card) : Bool := S.relBool R ![a]

/-- A binary relation of a presentation. -/
def r2 (R : L.Relations 2) (a b : Fin S.card) : Bool := S.relBool R ![a, b]

/-- The first element (in position order) satisfying `p`. -/
def firstE (p : Fin S.card → Bool) : Option (Fin S.card) := (List.finRange S.card).find? p

/-- The position of the first element satisfying `p`, `0` if there is none. -/
def firstN (p : Fin S.card → Bool) : ℕ :=
  match firstE S p with
  | some b => b.val
  | none => 0

/-- The number whose `1` bits are at the positions `b` with `R a b`. -/
def numOf (R : L.Relations 2) (a : Fin S.card) : ℕ :=
  ∑ b ∈ Finset.univ.filter (fun b => r2 S R a b), 2 ^ b.val

/-- The set of positions `b` with `R a b`. -/
def setOf (R : L.Relations 2) (a : Fin S.card) : Finset ℕ :=
  (Finset.univ.filter fun b => r2 S R a b).image Fin.val

/-- The comparison of a node: the first `c` (in the order `=, <, ≤, ≥, >`)
with `op c`. -/
def cmpOf (a : Fin S.card) : Cmp :=
  if r1 S (sOp .eq) a then .eq
  else if r1 S (sOp .lt) a then .lt
  else if r1 S (sOp .le) a then .le
  else if r1 S (sOp .ge) a then .ge
  else if r1 S (sOp .gt) a then .gt
  else .eq

/-- The predicate rooted at a node, read on a budget: every node read spends
one unit. -/
def decPB : Fin S.card → Coding.Budget Pred :=
  Coding.Budget.fix fun rec a =>
    if r1 S (sKind .pType) a then pure (.typeIs (numOf S sIdBit a))
    else if r1 S (sKind .pAttr) a then
      pure (.attr (numOf S sIdBit a) (cmpOf S a)
        (if r1 S sNeg a then -(numOf S sNumBit a : ℤ) else (numOf S sNumBit a : ℤ))
        (numOf S sDenBit a))
    else if r1 S (sKind .pInter) a then
      match firstE S (r2 S sLeft a), firstE S (r2 S sRight a) with
      | some l, some r => do
        let P₁ ← rec l
        let P₂ ← rec r
        pure (.inter P₁ P₂)
      | _, _ => pure .top
    else if r1 S (sKind .pCompl) a then
      match firstE S (r2 S sLeft a) with
      | some c => do
        let P ← rec c
        pure (.compl P)
      | none => pure .top
    else pure .top

/-- The predicate rooted at a node, read with a budget of `S.card` nodes
(`true` if the budget does not suffice). -/
def decP (a : Fin S.card) : Pred := ((decPB S a).run S.card).getD .top

/-- The clock condition rooted at a node, read on a budget: every node read
spends one unit. -/
def decGB : Fin S.card → Coding.Budget ClockCond :=
  Coding.Budget.fix fun rec a =>
    if r1 S (sKind .cAtom) a then
      pure (.atom (firstN S (r2 S sAclock a)) (cmpOf S a) (numOf S sNumBit a)
        (numOf S sDenBit a))
    else if r1 S (sKind .cAnd) a then
      match firstE S (r2 S sLeft a), firstE S (r2 S sRight a) with
      | some l, some r => do
        let γ₁ ← rec l
        let γ₂ ← rec r
        pure (.and γ₁ γ₂)
      | _, _ => pure .top
    else if r1 S (sKind .cOr) a then
      match firstE S (r2 S sLeft a), firstE S (r2 S sRight a) with
      | some l, some r => do
        let γ₁ ← rec l
        let γ₂ ← rec r
        pure (.or γ₁ γ₂)
      | _, _ => pure .top
    else pure .top

/-- The clock condition rooted at a node, read with a budget of `S.card` nodes
(`true` if the budget does not suffice). -/
def decG (a : Fin S.card) : ClockCond := ((decGB S a).run S.card).getD .top

/-- The transition of a transition element. -/
def decT (a : Fin S.card) : Transition where
  src := firstN S (r2 S sSrc a)
  pred := match firstE S (r2 S sPRoot a) with
    | some b => decP S b
    | none => .top
  guard := match firstE S (r2 S sGRoot a) with
    | some b => decG S b
    | none => .top
  labels := setOf S sLabel a
  resets := setOf S sReset a
  dst := firstN S (r2 S sDst a)

/-- The timed CEA of a presentation whose position order is the layout
order. -/
def decodeOrd : Instance where
  numStates := (Finset.univ.filter fun a => r1 S sState a).card
  numVars := (Finset.univ.filter fun a => r1 S sVar a).card
  numClocks := (Finset.univ.filter fun a => r1 S sClock a).card
  trans := ((List.finRange S.card).filter fun a => r1 S (sKind .trans) a).map (decT S)
  init := firstN S (r1 S sInit)
  final := (Finset.univ.filter fun a => r1 S sFinal a).image Fin.val

/-- The decoder: relabel along the order, then read the timed CEA off
positions; `none` when the order is not a strict linear order. -/
def decode : Option Instance :=
  if isLinB S then some (decodeOrd (canon S)) else none

end Decoder

/-! ## Isomorphic presentations decode to the same timed CEA -/

section Canon

variable {S : FinPresentation L}

theorem isLinB_iff : isLinB S = true ↔ ∀ a b c : Fin S.card, ltB S a a = false ∧
    (ltB S a b = true → ltB S b c = true → ltB S a c = true) ∧
    (ltB S a b = true ∨ a = b ∨ ltB S b a = true) := by
  simp only [isLinB, decide_eq_true_eq]

theorem rank_lt (h : isLinB S = true) (a : Fin S.card) : rank S a < S.card := by
  have hirr := ((isLinB_iff.mp h) a a a).1
  calc rank S a < (Finset.univ : Finset (Fin S.card)).card := by
        refine Finset.card_lt_card ⟨Finset.subset_univ _, fun hs => ?_⟩
        have := hs (Finset.mem_univ a)
        simp [hirr] at this
    _ = S.card := by simp

theorem rank_injective (h : isLinB S = true) : Function.Injective (rank S) := by
  have hl := isLinB_iff.mp h
  have key : ∀ a b, ltB S a b = true → rank S a < rank S b := by
    intro a b hab
    refine Finset.card_lt_card ⟨fun c hc => ?_, fun hs => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact (hl c a b).2.1 hc hab
    · have := hs (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩)
      simp [(hl a a a).1] at this
  intro a b hab
  rcases (hl a b b).2.2 with h' | h' | h'
  · exact absurd hab (key a b h').ne
  · exact h'
  · exact absurd hab (key b a h').ne'

theorem rank_surj (h : isLinB S = true) (k : Fin S.card) : ∃ a, rank S a = k.val := by
  let f : Fin S.card → Fin S.card := fun a => ⟨rank S a, rank_lt h a⟩
  have hf : Function.Injective f := fun a b hab =>
    rank_injective h (congrArg Fin.val hab)
  obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp hf k
  exact ⟨a, congrArg Fin.val ha⟩

theorem rank_unrank (h : isLinB S = true) (k : Fin S.card) : rank S (unrank S k) = k.val := by
  obtain ⟨a, ha⟩ := rank_surj h k
  have hs : ((List.finRange S.card).find? fun a => rank S a == k.val).isSome = true :=
    List.find?_isSome.mpr ⟨a, List.mem_finRange a, by simp [ha]⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
  have := List.find?_some hx
  simp only [unrank, hx, Option.getD_some]
  simpa using this

theorem unrank_eq (h : isLinB S = true) {a : Fin S.card} {k : Fin S.card}
    (hk : rank S a = k.val) : unrank S k = a :=
  rank_injective h ((rank_unrank h k).trans hk.symm)

theorem comp_vec2 {α β : Type} (f : α → β) (a b : α) : f ∘ ![a, b] = ![f a, f b] := by
  funext i; fin_cases i <;> rfl

theorem pres_eq {S S' : FinPresentation L} (h : S.card = S'.card)
    (hr : ∀ {k} (R : L.Relations k) (x : Fin k → Fin S.card),
      S.relBool R x = S'.relBool R (Fin.cast h ∘ x)) : S = S' := by
  obtain ⟨n, r⟩ := S
  obtain ⟨n', r'⟩ := S'
  simp only at h
  subst h
  have : @r = @r' := by
    funext k R x
    exact hr R x
  rw [this]

/-- Isomorphic presentations decode to the same timed CEA. -/
theorem decode_iso (S S' : FinPresentation L) (e : Fin S.card ≃[L] Fin S'.card) :
    decode S = decode S' := by
  have hn : S.card = S'.card := by simpa using Fintype.card_congr e.toEquiv
  have hrel : ∀ {k} (R : L.Relations k) (x : Fin k → Fin S.card),
      S'.relBool R (e ∘ x) = S.relBool R x :=
    fun R x => Bool.eq_iff_iff.mpr (e.map_rel R x)
  have hlt : ∀ a b, ltB S' (e a) (e b) = ltB S a b := by
    intro a b
    simp only [ltB]
    rw [← comp_vec2]
    exact hrel _ _
  have hlt' : ∀ a b, ltB S' (e.toEquiv a) (e.toEquiv b) = ltB S a b := hlt
  have hlin : isLinB S' = isLinB S := by
    simp only [isLinB]
    congr 1
    apply propext
    constructor
    · intro H a b c
      have := H (e a) (e b) (e c)
      simpa [hlt, hlt'] using this
    · intro H a' b' c'
      obtain ⟨a, rfl⟩ := e.toEquiv.surjective a'
      obtain ⟨b, rfl⟩ := e.toEquiv.surjective b'
      obtain ⟨c, rfl⟩ := e.toEquiv.surjective c'
      have := H a b c
      simpa [hlt, hlt'] using this
  unfold decode
  rw [hlin]
  split
  · next h =>
    have h' : isLinB S' = true := hlin.trans h
    have hrank : ∀ a, rank S' (e a) = rank S a := by
      intro a
      simp only [rank]
      symm
      refine Finset.card_equiv e.toEquiv fun b => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_of_eq (congrArg (· = true) (hlt b a).symm)
    have hun : ∀ k, unrank S' (Fin.cast hn k) = e (unrank S k) := fun k =>
      unrank_eq h' (by rw [hrank, rank_unrank h]; rfl)
    have hc : canon S = canon S' := by
      refine pres_eq hn fun R (x : Fin _ → Fin S.card) => ?_
      have e1 := canon_relBool S R x
      have e2 := canon_relBool S' R (Fin.cast hn ∘ x)
      have h3 : (unrank S' ∘ (Fin.cast hn ∘ x) : Fin _ → Fin S'.card) = e ∘ (unrank S ∘ x) :=
        funext fun j => hun (x j)
      exact e1.trans (((hrel R _).symm.trans (congrArg (S'.relBool R) h3.symm)).trans e2.symm)
    rw [hc]
  · rfl

end Canon

/-- **The decision problem.** A structure is a yes-instance when it is
isomorphic to a presented structure whose decoded timed CEA is well-formed and
has synchronous resets. -/
def problem : DecisionProblem L where
  Holds A _ := ∃ S : FinPresentation L, Nonempty (A ≃[L] Fin S.card) ∧
    ∃ T ∈ decode S, IsYes T
  iso_invariant {A B} _ _ e := by
    constructor
    · rintro ⟨S, ⟨f⟩, h⟩
      exact ⟨S, ⟨f.comp e.symm⟩, h⟩
    · rintro ⟨S, ⟨f⟩, h⟩
      exact ⟨S, ⟨f.comp e⟩, h⟩

end Spec

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity Problem

/-! ## Reading back an encoded timed CEA -/

section RoundTrip

variable {T : Instance}

theorem info_idx {a : ℕ} (h : a < K T) : info T a = .idx := by
  simp [info, h]

theorem info_tr {j : ℕ} {τ : Transition} (h : T.trans[j]? = some τ) :
    info T (K T + j) = .tr j τ := by
  simp [info, h]

theorem info_pn {k : ℕ} {r : PRec} (h : (pRecs T)[k]? = some r) :
    info T (pBase T + k) = .pn r := by
  have hk : k < (pRecs T).length := (List.getElem?_eq_some_iff.mp h).1
  have h1 : ¬ pBase T + k < K T := by simp only [pBase]; omega
  have h2 : T.trans[pBase T + k - K T]? = none := by
    rw [List.getElem?_eq_none_iff]; simp only [pBase]; omega
  simp only [info, h1, ite_false, h2, Nat.add_sub_cancel_left, h]

theorem info_gn {k : ℕ} {r : GRec} (h : (gRecs T)[k]? = some r) :
    info T (gBase T + k) = .gn r := by
  have h1 : ¬ gBase T + k < K T := by simp only [gBase, pBase]; omega
  have h2 : T.trans[gBase T + k - K T]? = none := by
    rw [List.getElem?_eq_none_iff]; simp only [gBase, pBase]; omega
  have h3 : (pRecs T)[gBase T + k - pBase T]? = none := by
    rw [List.getElem?_eq_none_iff]; simp only [gBase]; omega
  simp only [info, h1, ite_false, h2, h3, Nat.add_sub_cancel_left, h]

/-- Every position of the universe is an index element, a transition, a
predicate node or a clock-condition node. -/
theorem info_cases (a : ℕ) (ha : a < N T) :
    (a < K T ∧ info T a = .idx) ∨
    (∃ j τ, a = K T + j ∧ T.trans[j]? = some τ ∧ info T a = .tr j τ) ∨
    (∃ k r, a = pBase T + k ∧ (pRecs T)[k]? = some r ∧ info T a = .pn r) ∨
    (∃ k r, a = gBase T + k ∧ (gRecs T)[k]? = some r ∧ info T a = .gn r) := by
  by_cases h1 : a < K T
  · exact Or.inl ⟨h1, info_idx h1⟩
  by_cases h2 : a - K T < T.trans.length
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp
      (by simp [h2] : (T.trans[a - K T]?).isSome)
    refine Or.inr (Or.inl ⟨a - K T, τ, by omega, hτ, ?_⟩)
    have := info_tr (T := T) hτ
    rwa [show K T + (a - K T) = a by omega] at this
  by_cases h3 : a - pBase T < (pRecs T).length
  · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
      (by simp [h3] : ((pRecs T)[a - pBase T]?).isSome)
    have hp : pBase T ≤ a := by simp only [pBase]; omega
    refine Or.inr (Or.inr (Or.inl ⟨a - pBase T, r, by omega, hr, ?_⟩))
    have := info_pn (T := T) hr
    rwa [show pBase T + (a - pBase T) = a by omega] at this
  · have hg : gBase T ≤ a := by simp only [gBase, pBase] at *; omega
    have h4 : a - gBase T < (gRecs T).length := by
      simp only [N] at ha; omega
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
      (by simp [h4] : ((gRecs T)[a - gBase T]?).isSome)
    refine Or.inr (Or.inr (Or.inr ⟨a - gBase T, r, by omega, hr, ?_⟩))
    have := info_gn (T := T) hr
    rwa [show gBase T + (a - gBase T) = a by omega] at this

/-- The presentation computed by the encoder, on `Fin (N T)`. -/
def pres (T : Instance) : FinPresentation L := ⟨N T, fun R x => encBool T R x⟩

@[simp] theorem pres_card : (pres T).card = N T := rfl

/-- The position `a` of the encoded presentation. -/
def pt (T : Instance) (a : ℕ) (h : a < N T) : Fin (pres T).card := ⟨a, h⟩

@[simp] theorem pt_val (a : ℕ) (h : a < N T) : (pt T a h).val = a := rfl

@[simp] theorem eq_pt_iff (c : Fin (pres T).card) (a : ℕ) (h : a < N T) :
    c = pt T a h ↔ c.val = a := Fin.ext_iff

theorem r1_pres (hT : T.WellFormed) (R : L.Relations 1) (a : Fin (pres T).card) :
    r1 (pres T) R a = encRel T R ![a.val] := by
  simp only [r1, pres, encBool, hT, ite_true]
  congr 1
  funext j; fin_cases j; rfl

theorem r2_pres (hT : T.WellFormed) (R : L.Relations 2) (a b : Fin (pres T).card) :
    r2 (pres T) R a b = encRel T R ![a.val, b.val] := by
  simp only [r2, pres, encBool, hT, ite_true]
  congr 1
  funext j; fin_cases j <;> rfl

theorem find?_unique {α : Type} (l : List α) (p : α → Bool) (b : α) (hb : b ∈ l)
    (h : ∀ c, p c = true ↔ c = b) : l.find? p = some b := by
  cases hf : l.find? p with
  | none => exact absurd (List.find?_eq_none.mp hf b hb) (by simp [h])
  | some c => rw [(h c).mp (List.find?_some hf)]

theorem firstE_eq (S : FinPresentation L) (p : Fin S.card → Bool) (b : Fin S.card)
    (h : ∀ c, p c = true ↔ c = b) : firstE S p = some b :=
  find?_unique _ p b (List.mem_finRange b) h

theorem firstN_eq (S : FinPresentation L) (p : Fin S.card → Bool) (v : ℕ) (hv : v < S.card)
    (h : ∀ c : Fin S.card, p c = true ↔ c.val = v) : firstN S p = v := by
  rw [firstN, firstE_eq S p ⟨v, hv⟩ fun c => (h c).trans (by rw [Fin.ext_iff])]

theorem testBit_lt {v B i : ℕ} (hv : v < 2 ^ B) (h : v.testBit i = true) : i < B := by
  by_contra hi
  have : v < 2 ^ i := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [Nat.testBit_eq_false_of_lt this] at h
  exact Bool.false_ne_true h

theorem numOf_eq (S : FinPresentation L) (R : L.Relations 2) (a : Fin S.card) (v B : ℕ)
    (hv : v < 2 ^ B) (hB : B ≤ S.card)
    (h : ∀ c : Fin S.card, r2 S R a c = (decide (c.val < B) && v.testBit c.val)) :
    numOf S R a = v := by
  simp only [numOf]
  rw [show (∑ b ∈ Finset.univ.filter (fun b => r2 S R a b), 2 ^ b.val) =
    ∑ i ∈ (Finset.univ.filter (fun b => r2 S R a b)).map Fin.valEmbedding, 2 ^ i from
    (Finset.sum_map _ Fin.valEmbedding (fun i => 2 ^ i)).symm]
  conv_rhs => rw [← Finset.sum_toFinset_bitIndices_two_pow v]
  congr 1
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, h,
    Fin.valEmbedding_apply, List.mem_toFinset, Nat.mem_bitIndices, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨c, ⟨-, hc⟩, rfl⟩; exact hc
  · intro hi
    have := testBit_lt hv hi
    exact ⟨⟨i, by omega⟩, ⟨this, hi⟩, rfl⟩

theorem setOf_eq (S : FinPresentation L) (R : L.Relations 2) (a : Fin S.card) (s : Finset ℕ)
    (hs : ∀ x ∈ s, x < S.card)
    (h : ∀ c : Fin S.card, r2 S R a c = decide (c.val ∈ s)) :
    setOf S R a = s := by
  ext x
  simp only [setOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, h,
    decide_eq_true_eq]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact hc
  · intro hx; exact ⟨⟨x, hs x hx⟩, hx, rfl⟩

theorem getElem?_cons_append_left {α : Type} {x : α} {l₁ l₂ : List α} {k : ℕ} {r : α}
    (h : l₁[k]? = some r) : (x :: (l₁ ++ l₂))[k + 1]? = some r := by
  rw [List.getElem?_cons_succ, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]

theorem getElem?_cons_append_right {α : Type} {x : α} {l₁ l₂ : List α} {k : ℕ} {r : α}
    (h : l₂[k]? = some r) : (x :: (l₁ ++ l₂))[l₁.length + k + 1]? = some r := by
  rw [List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
  simpa using h

theorem getElem?_cons_left {α : Type} {x : α} {l : List α} {k : ℕ} {r : α}
    (h : l[k]? = some r) : (x :: l)[k + 1]? = some r := by
  rw [List.getElem?_cons_succ, h]

theorem cmpOf_pres (a : Fin (pres T).card) (op : Cmp)
    (h : ∀ c, r1 (pres T) (sOp c) a = decide (c = op)) : cmpOf (pres T) a = op := by
  simp only [cmpOf, h]
  cases op <;> simp

/-- The step of `decPB`. -/
def decPF (S : FinPresentation L) (rec : Fin S.card → Coding.Budget Pred) (a : Fin S.card) :
    Coding.Budget Pred :=
  if r1 S (sKind .pType) a then pure (.typeIs (numOf S sIdBit a))
  else if r1 S (sKind .pAttr) a then
    pure (.attr (numOf S sIdBit a) (cmpOf S a)
      (if r1 S sNeg a then -(numOf S sNumBit a : ℤ) else (numOf S sNumBit a : ℤ))
      (numOf S sDenBit a))
  else if r1 S (sKind .pInter) a then
    match firstE S (r2 S sLeft a), firstE S (r2 S sRight a) with
    | some l, some r => do
      let P₁ ← rec l
      let P₂ ← rec r
      pure (.inter P₁ P₂)
    | _, _ => pure .top
  else if r1 S (sKind .pCompl) a then
    match firstE S (r2 S sLeft a) with
    | some c => do
      let P ← rec c
      pure (.compl P)
    | none => pure .top
  else pure .top

theorem decPB_eq (S : FinPresentation L) : decPB S = Coding.Budget.fix (decPF S) := rfl

/-- The step of `decGB`. -/
def decGF (S : FinPresentation L) (rec : Fin S.card → Coding.Budget ClockCond)
    (a : Fin S.card) : Coding.Budget ClockCond :=
  if r1 S (sKind .cAtom) a then
    pure (.atom (firstN S (r2 S sAclock a)) (cmpOf S a) (numOf S sNumBit a)
      (numOf S sDenBit a))
  else if r1 S (sKind .cAnd) a then
    match firstE S (r2 S sLeft a), firstE S (r2 S sRight a) with
    | some l, some r => do
      let γ₁ ← rec l
      let γ₂ ← rec r
      pure (.and γ₁ γ₂)
    | _, _ => pure .top
  else if r1 S (sKind .cOr) a then
    match firstE S (r2 S sLeft a), firstE S (r2 S sRight a) with
    | some l, some r => do
      let γ₁ ← rec l
      let γ₂ ← rec r
      pure (.or γ₁ γ₂)
    | _, _ => pure .top
  else pure .top

theorem decGB_eq (S : FinPresentation L) : decGB S = Coding.Budget.fix (decGF S) := rfl

open Coding in
theorem decPF_pres (hT : T.WellFormed) (P : Pred) (o k n : ℕ) (hk : pcnt P ≤ k)
    (hn : pcnt P ≤ n)
    (hrec : ∀ k r, (flatP o P)[k]? = some r → info T (o + k) = .pn r)
    (hok : ∀ r ∈ flatP o P, PRecOK (K T) r) (ho : o + pcnt P ≤ N T) (hK : K T ≤ N T) :
    (Budget.fixAux (decPF (pres T)) k (pt T o (by have := pcnt_pos P; omega))).raw n =
      some (P, n - pcnt P) := by
  have hkind : ∀ (k : Kind) (a : Fin (pres T).card),
      r1 (pres T) (sKind k) a = decide (kindOf T a = k) :=
    fun k a => by rw [r1_pres hT]; rfl
  have hK' : K T ≤ (pres T).card := hK
  induction P generalizing o k n with
  | top =>
    have hroot : info T o = .pn .top := by simpa using hrec 0 .top (by simp [flatP])
    simp only [pcnt] at hk hn
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Budget.raw_fixAux_succ]
    simp [decPF, hkind, pt_val, kindOf, hroot, pcnt]
  | typeIs R =>
    have hroot : info T o = .pn (.typeIs R) := by simpa using hrec 0 (.typeIs R) (by simp [flatP])
    have hR : R < 2 ^ K T := by simpa [PRecOK] using hok (.typeIs R) (by simp [flatP])
    simp only [pcnt] at hk hn ho
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Budget.raw_fixAux_succ]
    simp only [decPF, hkind, pt_val, kindOf, hroot, decide_true, ite_true, Budget.raw_pure, pcnt]
    have : numOf (pres T) sIdBit (pt T o (by omega)) = R :=
      numOf_eq _ _ _ R (K T) hR hK' fun c => by rw [r2_pres hT]; simp [encRel, hroot]
    rw [this]; rfl
  | attr A op num den =>
    have hroot : info T o = .pn (.attr A op num den) := by
      simpa using hrec 0 (.attr A op num den) (by simp [flatP])
    have hd : A < 2 ^ K T ∧ num.natAbs < 2 ^ K T ∧ den < 2 ^ K T ∧ den ≠ 0 := by
      simpa [PRecOK] using hok (.attr A op num den) (by simp [flatP])
    simp only [pcnt] at hk hn ho
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Budget.raw_fixAux_succ]
    simp only [decPF, hkind, pt_val, kindOf, hroot, decide_true, ite_true, reduceCtorEq,
      decide_false, Bool.false_eq_true, ite_false, Budget.raw_pure, pcnt]
    have hA : numOf (pres T) sIdBit (pt T o (by omega)) = A :=
      numOf_eq _ _ _ A (K T) hd.1 hK' fun c => by rw [r2_pres hT]; simp [encRel, hroot]
    have hN : numOf (pres T) sNumBit (pt T o (by omega)) = num.natAbs :=
      numOf_eq _ _ _ _ (K T) hd.2.1 hK' fun c => by rw [r2_pres hT]; simp [encRel, hroot]
    have hD : numOf (pres T) sDenBit (pt T o (by omega)) = den :=
      numOf_eq _ _ _ _ (K T) hd.2.2.1 hK' fun c => by rw [r2_pres hT]; simp [encRel, hroot]
    have hC : cmpOf (pres T) (pt T o (by omega)) = op :=
      cmpOf_pres _ _ fun c => by rw [r1_pres hT]; simp [encRel, hroot]
    have hneg : r1 (pres T) sNeg (pt T o (by omega)) = decide (num < 0) := by
      rw [r1_pres hT]; simp [encRel, hroot]
    rw [hA, hN, hD, hC, hneg]
    have hv : (if decide (num < 0) = true then -(num.natAbs : ℤ) else (num.natAbs : ℤ)) = num := by
      by_cases hn : num < 0
      · simp only [hn, decide_true, ite_true]; omega
      · simp only [hn, decide_false, Bool.false_eq_true, ite_false]; omega
    rw [hv]; rfl
  | inter P₁ P₂ h₁ h₂ =>
    have hroot : info T o = .pn (.inter (o + 1) (o + 1 + pcnt P₁)) := by
      simpa using hrec 0 (.inter (o + 1) (o + 1 + pcnt P₁)) (by simp [flatP])
    have c₁ := pcnt_pos P₁
    have c₂ := pcnt_pos P₂
    simp only [pcnt] at ho hk hn ⊢
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Budget.raw_fixAux_succ]
    have hl : firstE (pres T) (r2 (pres T) sLeft (pt T o (by omega))) =
        some (pt T (o + 1) (by omega)) :=
      firstE_eq _ _ _ fun c => by
        rw [r2_pres hT]; simp [encRel, hroot]; exact (eq_pt_iff _ _ _).symm
    have hr : firstE (pres T) (r2 (pres T) sRight (pt T o (by omega))) =
        some (pt T (o + 1 + pcnt P₁) (by omega)) :=
      firstE_eq _ _ _ fun c => by
        rw [r2_pres hT]; simp [encRel, hroot]; exact (eq_pt_iff _ _ _).symm
    simp only [decPF, hkind, pt_val, kindOf, hroot, decide_true, ite_true, reduceCtorEq,
      decide_false, Bool.false_eq_true, ite_false, hl, hr]
    have e₁ := h₁ (o + 1) k n (by omega) (by omega) (fun k r hk => by
        have := hrec (k + 1) r (by simp only [flatP]; exact getElem?_cons_append_left hk)
        rwa [show o + (k + 1) = o + 1 + k by omega] at this)
      (fun r hr => hok r (by simp [flatP, hr])) (by omega)
    have e₂ := h₂ (o + 1 + pcnt P₁) k (n - pcnt P₁) (by omega) (by omega) (fun k r hk => by
        have := hrec ((flatP (o + 1) P₁).length + k + 1) r
          (by simp only [flatP]; exact getElem?_cons_append_right hk)
        rwa [length_flatP, show o + (pcnt P₁ + k + 1) = o + 1 + pcnt P₁ + k by omega] at this)
      (fun r hr => hok r (by simp [flatP, hr])) (by omega)
    simp only [Budget.raw_bind, e₁, e₂, Budget.raw_pure]
    congr 2
    omega
  | compl P h =>
    have hroot : info T o = .pn (.compl (o + 1)) := by
      simpa using hrec 0 (.compl (o + 1)) (by simp [flatP])
    have c₁ := pcnt_pos P
    simp only [pcnt] at ho hk hn ⊢
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Budget.raw_fixAux_succ]
    have hl : firstE (pres T) (r2 (pres T) sLeft (pt T o (by omega))) =
        some (pt T (o + 1) (by omega)) :=
      firstE_eq _ _ _ fun c => by
        rw [r2_pres hT]; simp [encRel, hroot]; exact (eq_pt_iff _ _ _).symm
    simp only [decPF, hkind, pt_val, kindOf, hroot, decide_true, ite_true, reduceCtorEq,
      decide_false, Bool.false_eq_true, ite_false, hl]
    have e₁ := h (o + 1) k n (by omega) (by omega) (fun k r hk => by
        have := hrec (k + 1) r (by simp only [flatP]; exact getElem?_cons_left hk)
        rwa [show o + (k + 1) = o + 1 + k by omega] at this)
      (fun r hr => hok r (by simp [flatP, hr])) (by omega)
    simp only [Budget.raw_bind, e₁, Budget.raw_pure]
    congr 2
    omega

theorem decP_pres (hT : T.WellFormed) (P : Pred) (o : ℕ)
    (hrec : ∀ k r, (flatP o P)[k]? = some r → info T (o + k) = .pn r)
    (hok : ∀ r ∈ flatP o P, PRecOK (K T) r) (ho : o + pcnt P ≤ N T) (hK : K T ≤ N T) :
    decP (pres T) (pt T o (by have := pcnt_pos P; omega)) = P := by
  have e := decPF_pres hT P o (pres T).card (pres T).card (by simp only [pres_card]; omega)
    (by simp only [pres_card]; omega) hrec hok ho hK
  simp only [decP, Coding.Budget.run, decPB_eq, Coding.Budget.raw_fix, e]
  rfl

open Coding in
theorem decGF_pres (hT : T.WellFormed) (γ : ClockCond) (o k n : ℕ) (hk : gcnt γ ≤ k)
    (hn : gcnt γ ≤ n)
    (hrec : ∀ k r, (flatG o γ)[k]? = some r → info T (o + k) = .gn r)
    (hok : ∀ r ∈ flatG o γ, GRecOK (K T) T.numClocks r) (ho : o + gcnt γ ≤ N T)
    (hK : K T ≤ N T) (hc : T.numClocks ≤ N T) :
    (Budget.fixAux (decGF (pres T)) k (pt T o (by have := gcnt_pos γ; omega))).raw n =
      some (γ, n - gcnt γ) := by
  have hkind : ∀ (k : Kind) (a : Fin (pres T).card),
      r1 (pres T) (sKind k) a = decide (kindOf T a = k) :=
    fun k a => by rw [r1_pres hT]; rfl
  have hK' : K T ≤ (pres T).card := hK
  induction γ generalizing o k n with
  | top =>
    have hroot : info T o = .gn .top := by simpa using hrec 0 .top (by simp [flatG])
    simp only [gcnt] at hk hn
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Budget.raw_fixAux_succ]
    simp [decGF, hkind, pt_val, kindOf, hroot, gcnt]
  | atom z op num den =>
    have hroot : info T o = .gn (.atom z op num den) := by
      simpa using hrec 0 (.atom z op num den) (by simp [flatG])
    have hd : z < T.numClocks ∧ num < 2 ^ K T ∧ den < 2 ^ K T ∧ den ≠ 0 := by
      simpa [GRecOK] using hok (.atom z op num den) (by simp [flatG])
    simp only [gcnt] at hk hn ho
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Budget.raw_fixAux_succ]
    simp only [decGF, hkind, pt_val, kindOf, hroot, decide_true, ite_true, Budget.raw_pure, gcnt]
    have hZ : firstN (pres T) (r2 (pres T) sAclock (pt T o (by omega))) = z :=
      firstN_eq _ _ z (by simp only [pres_card]; omega) fun c => by
        rw [r2_pres hT]; simp [encRel, hroot]
    have hN : numOf (pres T) sNumBit (pt T o (by omega)) = num :=
      numOf_eq _ _ _ _ (K T) hd.2.1 hK' fun c => by rw [r2_pres hT]; simp [encRel, hroot]
    have hD : numOf (pres T) sDenBit (pt T o (by omega)) = den :=
      numOf_eq _ _ _ _ (K T) hd.2.2.1 hK' fun c => by rw [r2_pres hT]; simp [encRel, hroot]
    have hC : cmpOf (pres T) (pt T o (by omega)) = op :=
      cmpOf_pres _ _ fun c => by rw [r1_pres hT]; simp [encRel, hroot]
    rw [hZ, hN, hD, hC]; rfl
  | and γ₁ γ₂ h₁ h₂ =>
    have hroot : info T o = .gn (.and (o + 1) (o + 1 + gcnt γ₁)) := by
      simpa using hrec 0 (.and (o + 1) (o + 1 + gcnt γ₁)) (by simp [flatG])
    have c₁ := gcnt_pos γ₁
    have c₂ := gcnt_pos γ₂
    simp only [gcnt] at ho hk hn ⊢
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Budget.raw_fixAux_succ]
    have hl : firstE (pres T) (r2 (pres T) sLeft (pt T o (by omega))) =
        some (pt T (o + 1) (by omega)) :=
      firstE_eq _ _ _ fun c => by
        rw [r2_pres hT]; simp [encRel, hroot]; exact (eq_pt_iff _ _ _).symm
    have hr : firstE (pres T) (r2 (pres T) sRight (pt T o (by omega))) =
        some (pt T (o + 1 + gcnt γ₁) (by omega)) :=
      firstE_eq _ _ _ fun c => by
        rw [r2_pres hT]; simp [encRel, hroot]; exact (eq_pt_iff _ _ _).symm
    simp only [decGF, hkind, pt_val, kindOf, hroot, decide_true, ite_true, reduceCtorEq,
      decide_false, Bool.false_eq_true, ite_false, hl, hr]
    have e₁ := h₁ (o + 1) k n (by omega) (by omega) (fun k r hk => by
        have := hrec (k + 1) r (by simp only [flatG]; exact getElem?_cons_append_left hk)
        rwa [show o + (k + 1) = o + 1 + k by omega] at this)
      (fun r hr => hok r (by simp [flatG, hr])) (by omega)
    have e₂ := h₂ (o + 1 + gcnt γ₁) k (n - gcnt γ₁) (by omega) (by omega) (fun k r hk => by
        have := hrec ((flatG (o + 1) γ₁).length + k + 1) r
          (by simp only [flatG]; exact getElem?_cons_append_right hk)
        rwa [length_flatG, show o + (gcnt γ₁ + k + 1) = o + 1 + gcnt γ₁ + k by omega] at this)
      (fun r hr => hok r (by simp [flatG, hr])) (by omega)
    simp only [Budget.raw_bind, e₁, e₂, Budget.raw_pure]
    congr 2
    omega
  | or γ₁ γ₂ h₁ h₂ =>
    have hroot : info T o = .gn (.or (o + 1) (o + 1 + gcnt γ₁)) := by
      simpa using hrec 0 (.or (o + 1) (o + 1 + gcnt γ₁)) (by simp [flatG])
    have c₁ := gcnt_pos γ₁
    have c₂ := gcnt_pos γ₂
    simp only [gcnt] at ho hk hn ⊢
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Budget.raw_fixAux_succ]
    have hl : firstE (pres T) (r2 (pres T) sLeft (pt T o (by omega))) =
        some (pt T (o + 1) (by omega)) :=
      firstE_eq _ _ _ fun c => by
        rw [r2_pres hT]; simp [encRel, hroot]; exact (eq_pt_iff _ _ _).symm
    have hr : firstE (pres T) (r2 (pres T) sRight (pt T o (by omega))) =
        some (pt T (o + 1 + gcnt γ₁) (by omega)) :=
      firstE_eq _ _ _ fun c => by
        rw [r2_pres hT]; simp [encRel, hroot]; exact (eq_pt_iff _ _ _).symm
    simp only [decGF, hkind, pt_val, kindOf, hroot, decide_true, ite_true, reduceCtorEq,
      decide_false, Bool.false_eq_true, ite_false, hl, hr]
    have e₁ := h₁ (o + 1) k n (by omega) (by omega) (fun k r hk => by
        have := hrec (k + 1) r (by simp only [flatG]; exact getElem?_cons_append_left hk)
        rwa [show o + (k + 1) = o + 1 + k by omega] at this)
      (fun r hr => hok r (by simp [flatG, hr])) (by omega)
    have e₂ := h₂ (o + 1 + gcnt γ₁) k (n - gcnt γ₁) (by omega) (by omega) (fun k r hk => by
        have := hrec ((flatG (o + 1) γ₁).length + k + 1) r
          (by simp only [flatG]; exact getElem?_cons_append_right hk)
        rwa [length_flatG, show o + (gcnt γ₁ + k + 1) = o + 1 + gcnt γ₁ + k by omega] at this)
      (fun r hr => hok r (by simp [flatG, hr])) (by omega)
    simp only [Budget.raw_bind, e₁, e₂, Budget.raw_pure]
    congr 2
    omega

theorem decG_pres (hT : T.WellFormed) (γ : ClockCond) (o : ℕ)
    (hrec : ∀ k r, (flatG o γ)[k]? = some r → info T (o + k) = .gn r)
    (hok : ∀ r ∈ flatG o γ, GRecOK (K T) T.numClocks r) (ho : o + gcnt γ ≤ N T)
    (hK : K T ≤ N T) (hc : T.numClocks ≤ N T) :
    decG (pres T) (pt T o (by have := gcnt_pos γ; omega)) = γ := by
  have e := decGF_pres hT γ o (pres T).card (pres T).card (by simp only [pres_card]; omega)
    (by simp only [pres_card]; omega) hrec hok ho hK hc
  simp only [decG, Coding.Budget.run, decGB_eq, Coding.Budget.raw_fix, e]
  rfl

theorem flatPs_sub (ts : List Transition) (o j : ℕ) (τ : Transition) (hj : ts[j]? = some τ)
    (k : ℕ) (r : PRec) (h : (flatP (pOff o ts j) τ.pred)[k]? = some r) :
    (flatPs o ts)[pOff o ts j - o + k]? = some r := by
  induction ts generalizing o j with
  | nil => simp at hj
  | cons τ' ts ih =>
    rcases j with _ | j
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      simp only [pOff, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero] at h ⊢
      simp only [flatPs, Nat.sub_self, Nat.zero_add]
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]
    · simp only [List.getElem?_cons_succ] at hj
      have hp : pOff o (τ' :: ts) (j + 1) = pOff (o + pcnt τ'.pred) ts j := by
        simp only [pOff, List.take_succ_cons, List.map_cons, List.sum_cons]; omega
      rw [hp] at h ⊢
      have := ih (o + pcnt τ'.pred) j hj h
      have hle : o + pcnt τ'.pred ≤ pOff (o + pcnt τ'.pred) ts j := by simp [pOff]
      simp only [flatPs]
      rw [List.getElem?_append_right (by rw [length_flatP]; omega), length_flatP]
      rwa [show pOff (o + pcnt τ'.pred) ts j - o + k - pcnt τ'.pred =
        pOff (o + pcnt τ'.pred) ts j - (o + pcnt τ'.pred) + k by omega]

theorem flatGs_sub (ts : List Transition) (o j : ℕ) (τ : Transition) (hj : ts[j]? = some τ)
    (k : ℕ) (r : GRec) (h : (flatG (gOff o ts j) τ.guard)[k]? = some r) :
    (flatGs o ts)[gOff o ts j - o + k]? = some r := by
  induction ts generalizing o j with
  | nil => simp at hj
  | cons τ' ts ih =>
    rcases j with _ | j
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      simp only [gOff, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero] at h ⊢
      simp only [flatGs, Nat.sub_self, Nat.zero_add]
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]
    · simp only [List.getElem?_cons_succ] at hj
      have hp : gOff o (τ' :: ts) (j + 1) = gOff (o + gcnt τ'.guard) ts j := by
        simp only [gOff, List.take_succ_cons, List.map_cons, List.sum_cons]; omega
      rw [hp] at h ⊢
      have := ih (o + gcnt τ'.guard) j hj h
      have hle : o + gcnt τ'.guard ≤ gOff (o + gcnt τ'.guard) ts j := by simp [gOff]
      simp only [flatGs]
      rw [List.getElem?_append_right (by rw [length_flatG]; omega), length_flatG]
      rwa [show gOff (o + gcnt τ'.guard) ts j - o + k - gcnt τ'.guard =
        gOff (o + gcnt τ'.guard) ts j - (o + gcnt τ'.guard) + k by omega]

theorem pOff_ge (o : ℕ) (ts : List Transition) (j : ℕ) : o ≤ pOff o ts j := by simp [pOff]

theorem gOff_ge (o : ℕ) (ts : List Transition) (j : ℕ) : o ≤ gOff o ts j := by simp [gOff]

theorem pOff_add_le (ts : List Transition) (o j : ℕ) (τ : Transition) (hj : ts[j]? = some τ) :
    pOff o ts j + pcnt τ.pred ≤ o + (flatPs o ts).length := by
  induction ts generalizing o j with
  | nil => simp at hj
  | cons τ' ts ih =>
    rcases j with _ | j
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      simp [pOff, flatPs, length_flatP]
    · simp only [List.getElem?_cons_succ] at hj
      have hp : pOff o (τ' :: ts) (j + 1) = pOff (o + pcnt τ'.pred) ts j := by
        simp only [pOff, List.take_succ_cons, List.map_cons, List.sum_cons]; omega
      have := ih (o + pcnt τ'.pred) j hj
      simp only [hp, flatPs, List.length_append, length_flatP]
      omega

theorem gOff_add_le (ts : List Transition) (o j : ℕ) (τ : Transition) (hj : ts[j]? = some τ) :
    gOff o ts j + gcnt τ.guard ≤ o + (flatGs o ts).length := by
  induction ts generalizing o j with
  | nil => simp at hj
  | cons τ' ts ih =>
    rcases j with _ | j
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      simp [gOff, flatGs, length_flatG]
    · simp only [List.getElem?_cons_succ] at hj
      have hp : gOff o (τ' :: ts) (j + 1) = gOff (o + gcnt τ'.guard) ts j := by
        simp only [gOff, List.take_succ_cons, List.map_cons, List.sum_cons]; omega
      have := ih (o + gcnt τ'.guard) j hj
      simp only [hp, flatGs, List.length_append, length_flatG]
      omega

theorem K_le_N (T : Instance) : K T ≤ N T := by
  rw [N_eq]; omega

theorem numStates_lt_K (T : Instance) : T.numStates < K T := by simp only [K, sz_eq, size]; omega
theorem numVars_lt_K (T : Instance) : T.numVars < K T := by simp only [K, sz_eq, size]; omega
theorem numClocks_lt_K (T : Instance) : T.numClocks < K T := by simp only [K, sz_eq, size]; omega

theorem gBase_le_N (T : Instance) : gBase T ≤ N T := by simp [N]

theorem decT_pres (hT : T.WellFormed) (j : ℕ) (τ : Transition) (hj : T.trans[j]? = some τ)
    (ha : K T + j < N T) : decT (pres T) (pt T (K T + j) ha) = τ := by
  have hroot : info T (K T + j) = .tr j τ := info_tr hj
  have hτ : τ ∈ T.trans := List.mem_of_getElem? hj
  have hw := hT.2.2 τ hτ
  have hS := numStates_lt_K T
  have hV := numVars_lt_K T
  have hC := numClocks_lt_K T
  have hKN := K_le_N T
  have hpo := pOff_add_le T.trans (pBase T) j τ hj
  have hgo := gOff_add_le T.trans (gBase T) j τ hj
  have hpb := pOff_ge (pBase T) T.trans j
  have hgb := gOff_ge (gBase T) T.trans j
  have hgN := gBase_le_N T
  have hpc := pcnt_pos τ.pred
  have hgc := gcnt_pos τ.guard
  have hgB : pBase T + (pRecs T).length = gBase T := rfl
  have hNg : gBase T + (gRecs T).length = N T := rfl
  rw [← pRecs_eq] at hpo
  rw [← gRecs_eq] at hgo
  have hsz : τ.size ≤ size T := trans_size_le hτ
  obtain ⟨src, pred, guard, labels, resets, dst⟩ := τ
  simp only at hw hpo hgo hpc hgc
  simp only [decT, Transition.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact firstN_eq _ _ _ (by simp only [pres_card]; omega) fun c => by
      rw [r2_pres hT]; simp [encRel, hroot]
  · have hf : firstE (pres T) (r2 (pres T) sPRoot (pt T (K T + j) ha)) =
        some (pt T (pOff (pBase T) T.trans j) (by omega)) :=
      firstE_eq _ _ _ fun c => by
        rw [r2_pres hT]; simp [encRel, hroot]; exact (eq_pt_iff _ _ _).symm
    rw [hf]
    refine decP_pres hT pred _ (fun k r hk => ?_) (fun r hr => ?_) (by omega) hKN
    · have := info_pn (T := T) (by rw [pRecs_eq]; exact flatPs_sub T.trans (pBase T) j _ hj k r hk)
      rwa [show pBase T + (pOff (pBase T) T.trans j - pBase T + k) =
        pOff (pBase T) T.trans j + k by omega] at this
    · exact pRecs_ok hT r (by
        rw [pRecs_eq]
        have := flatPs_sub T.trans (pBase T) j _ hj
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
        exact List.mem_of_getElem? (this k _ (List.getElem?_eq_getElem hk)))
  · have hf : firstE (pres T) (r2 (pres T) sGRoot (pt T (K T + j) ha)) =
        some (pt T (gOff (gBase T) T.trans j) (by omega)) :=
      firstE_eq _ _ _ fun c => by
        rw [r2_pres hT]; simp [encRel, hroot]; exact (eq_pt_iff _ _ _).symm
    rw [hf]
    refine decG_pres hT guard _ (fun k r hk => ?_) (fun r hr => ?_) (by omega) hKN
      (by omega)
    · have := info_gn (T := T) (by rw [gRecs_eq]; exact flatGs_sub T.trans (gBase T) j _ hj k r hk)
      rwa [show gBase T + (gOff (gBase T) T.trans j - gBase T + k) =
        gOff (gBase T) T.trans j + k by omega] at this
    · exact gRecs_ok hT r (by
        rw [gRecs_eq]
        have := flatGs_sub T.trans (gBase T) j _ hj
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
        exact List.mem_of_getElem? (this k _ (List.getElem?_eq_getElem hk)))
  · refine setOf_eq _ _ _ _ (fun x hx => ?_) fun c => by
      rw [r2_pres hT]; simp [encRel, hroot]
    have := Finset.mem_range.mp (hw.2.2.1 hx)
    simp only [pres_card]; omega
  · refine setOf_eq _ _ _ _ (fun x hx => ?_) fun c => by
      rw [r2_pres hT]; simp [encRel, hroot]
    have := Finset.mem_range.mp (hw.2.2.2.1 hx)
    simp only [pres_card]; omega
  · exact firstN_eq _ _ _ (by simp only [pres_card]; omega) fun c => by
      rw [r2_pres hT]; simp [encRel, hroot]

theorem kindOf_trans_iff (a : ℕ) (ha : a < N T) :
    kindOf T a = .trans ↔ K T ≤ a ∧ a < K T + T.trans.length := by
  rcases info_cases a ha with ⟨h1, h2⟩ | ⟨j, τ, rfl, hj, h2⟩ | ⟨k, r, rfl, hk, h2⟩ |
      ⟨k, r, rfl, hk, h2⟩
  · simp only [kindOf, h2, reduceCtorEq, false_iff]; omega
  · have := (List.getElem?_eq_some_iff.mp hj).1
    simp only [kindOf, h2, true_iff]; omega
  · have := (List.getElem?_eq_some_iff.mp hk).1
    have hp : pBase T = K T + T.trans.length := rfl
    cases r <;> simp only [kindOf, h2, reduceCtorEq, false_iff] <;> omega
  · have hp : gBase T = K T + T.trans.length + (pRecs T).length := rfl
    cases r <;> simp only [kindOf, h2, reduceCtorEq, false_iff] <;> omega

theorem range_filter_interval (n lo m : ℕ) (h : lo + m ≤ n) :
    (List.range n).filter (fun a => decide (lo ≤ a ∧ a < lo + m)) = List.range' lo m := by
  have e1 : List.range' 0 lo ++ List.range' lo (n - lo) = List.range' 0 n := by
    have := @List.range'_append 0 lo (n - lo) 1
    simpa [show lo + (n - lo) = n by omega] using this
  have e2 : List.range' lo m ++ List.range' (lo + m) (n - lo - m) = List.range' lo (n - lo) := by
    have := @List.range'_append lo m (n - lo - m) 1
    simp [show m + (n - lo - m) = n - lo by omega]
  have f1 : (List.range' 0 lo).filter (fun a => decide (lo ≤ a ∧ a < lo + m)) = [] :=
    List.filter_eq_nil_iff.mpr (fun a ha => by simp [List.mem_range'_1] at ha ⊢; omega)
  have f2 : (List.range' (lo + m) (n - lo - m)).filter (fun a => decide (lo ≤ a ∧ a < lo + m)) =
      [] :=
    List.filter_eq_nil_iff.mpr (fun a ha => by simp [List.mem_range'_1] at ha ⊢; omega)
  have f3 : (List.range' lo m).filter (fun a => decide (lo ≤ a ∧ a < lo + m)) =
      List.range' lo m :=
    List.filter_eq_self.mpr (fun a ha => by simp [List.mem_range'_1] at ha ⊢; omega)
  rw [List.range_eq_range', ← e1, ← e2, List.filter_append, List.filter_append, f1, f2, f3]
  simp

theorem card_filter_lt (n k : ℕ) {p : Fin n → Prop} [DecidablePred p]
    (hp : ∀ x, p x ↔ x.val < k) : (Finset.univ.filter p).card = min n k := by
  rw [← Fin.card_filter_val_lt]
  congr 1
  ext x
  simp [hp]

theorem filter_finRange_interval (n lo m : ℕ) (h : lo + m ≤ n) (p : Fin n → Bool)
    (hp : ∀ a : Fin n, p a = true ↔ lo ≤ a.val ∧ a.val < lo + m) :
    (List.finRange n).filter p =
      (List.finRange m).map (fun j => (⟨lo + j.val, by omega⟩ : Fin n)) := by
  apply List.map_injective_iff.mpr Fin.val_injective
  have hp' : p = (fun a : ℕ => decide (lo ≤ a ∧ a < lo + m)) ∘ Fin.val := by
    funext a; simp only [Function.comp_apply]; rw [Bool.eq_iff_iff]; simp [hp]
  rw [hp', ← List.filter_map, List.map_coe_finRange_eq_range, range_filter_interval n lo m h,
    List.map_map, List.range'_eq_map_range]
  have : (Fin.val ∘ fun j : Fin m => (⟨lo + j.val, by omega⟩ : Fin n)) =
      (fun x => lo + x) ∘ Fin.val := rfl
  rw [this, ← List.map_map, List.map_coe_finRange_eq_range]

theorem ltB_pres (hT : T.WellFormed) (a b : Fin (pres T).card) :
    ltB (pres T) a b = decide (a.val < b.val) := by
  change r2 (pres T) sLt a b = _
  rw [r2_pres hT]; rfl

theorem isLinB_pres (hT : T.WellFormed) : isLinB (pres T) = true := by
  rw [isLinB_iff]
  intro a b c
  simp only [ltB_pres hT, decide_eq_true_eq, decide_eq_false_iff_not, lt_irrefl,
    not_false_eq_true, true_and, Fin.ext_iff]
  omega

theorem canon_pres (hT : T.WellFormed) : canon (pres T) = pres T := by
  have hl := isLinB_pres hT
  have hrank : ∀ a, rank (pres T) a = a.val := by
    intro a
    simp only [rank, ltB_pres hT]
    rw [card_filter_lt _ a.val (fun x => by simp)]
    exact min_eq_right a.isLt.le
  have hu : unrank (pres T) = id := funext fun k => unrank_eq hl (hrank k)
  refine pres_eq rfl fun R (x : Fin _ → Fin (pres T).card) => ?_
  have e1 := canon_relBool (pres T) R x
  rw [e1, hu]
  rfl

theorem decodeOrd_pres (hT : T.WellFormed) : decodeOrd (pres T) = T := by
  have hS := numStates_lt_K T
  have hV := numVars_lt_K T
  have hC := numClocks_lt_K T
  have hKN := K_le_N T
  have hm : K T + T.trans.length ≤ N T := by rw [N_eq]; omega
  obtain ⟨numStates, numVars, numClocks, trans, init, final⟩ := T
  simp only at hS hV hC
  simp only [decodeOrd, Instance.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_filter_lt _ numStates (fun x => by rw [r1_pres hT]; simp [encRel])]; simp only [pres_card]; omega
  · rw [card_filter_lt _ numVars (fun x => by rw [r1_pres hT]; simp [encRel])]; simp only [pres_card]; omega
  · rw [card_filter_lt _ numClocks (fun x => by rw [r1_pres hT]; simp [encRel])]; simp only [pres_card]; omega
  · rw [filter_finRange_interval (pres _).card (K _) trans.length hm
      (fun a => r1 (pres _) (sKind .trans) a) fun a => by
      rw [r1_pres hT]
      change decide (kindOf _ a = Kind.trans) = true ↔ _
      rw [decide_eq_true_eq]
      exact kindOf_trans_iff a.val a.isLt]
    rw [List.map_map]
    conv_rhs => rw [← List.ofFn_getElem (xs := trans), List.ofFn_eq_map]
    refine List.map_congr_left fun j _ => ?_
    exact decT_pres hT j.val _ (List.getElem?_eq_getElem j.isLt) _
  · have hi := hT.1
    simp only at hi
    exact firstN_eq _ _ _ (by simp only [pres_card]; omega) fun c => by
      rw [r1_pres hT]; simp [encRel]
  · ext x
    have hf := hT.2.1
    simp only at hf
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, r1_pres hT,
      encRel, Matrix.cons_val_zero]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact of_decide_eq_true hc
    · intro hx
      have := hf x hx
      exact ⟨⟨x, by simp only [pres_card] at *; omega⟩, decide_eq_true hx, rfl⟩

/-- **Round trip.** The decoder reads back every well-formed timed CEA from
its encoding. -/
theorem decode_pres (hT : T.WellFormed) : decode (pres T) = some T := by
  simp only [decode, isLinB_pres hT, ite_true, canon_pres hT, decodeOrd_pres hT]

end RoundTrip

end Spec

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity Problem

/-! ## The well-formedness sentence -/

/-- `x` is a predicate node. -/
noncomputable def isPN {α : Type} (x : α) : L.Formula α :=
  fo%[x] (sKind .pTop)(x) ∨ (sKind .pType)(x) ∨ (sKind .pAttr)(x) ∨ (sKind .pInter)(x) ∨
    (sKind .pCompl)(x)

/-- `x` is a clock-condition node. -/
noncomputable def isGN {α : Type} (x : α) : L.Formula α :=
  fo%[x] (sKind .cTop)(x) ∨ (sKind .cAtom)(x) ∨ (sKind .cAnd)(x) ∨ (sKind .cOr)(x)

/-- `x` is a leaf node. -/
noncomputable def isLeaf {α : Type} (x : α) : L.Formula α :=
  fo%[x] (sKind .pTop)(x) ∨ (sKind .pType)(x) ∨ (sKind .pAttr)(x) ∨ (sKind .cTop)(x) ∨
    (sKind .cAtom)(x)

/-- `lt` is irreflexive. -/
noncomputable def wfIrrefl : L.Sentence := fo% ∀ x, ¬ sLt(x, x)

/-- `lt` is transitive. -/
noncomputable def wfTrans : L.Sentence := fo% ∀ x y z, sLt(x, y) ∧ sLt(y, z) → sLt(x, z)

/-- `lt` is total. -/
noncomputable def wfTotal : L.Sentence := fo% ∀ x y, sLt(x, y) ∨ x ≐ y ∨ sLt(y, x)

/-- Every element has a sort. -/
noncomputable def wfSort : L.Sentence := fo% ∀ x, ⋁ k : Kind, (sKind k)(x)

/-- No element has two sorts. -/
noncomputable def wfSortUnique : L.Sentence :=
  fo% ∀ x, ⋀ p : {p : Kind × Kind // p.1 ≠ p.2}, ¬ ((sKind p.1.1)(x) ∧ (sKind p.1.2)(x))

/-- States, variables and clocks are index elements; the initial and final
states are states. -/
noncomputable def wfIndex : L.Sentence :=
  fo% ∀ x, (sState(x) → (sKind .idx)(x)) ∧ (sVar(x) → (sKind .idx)(x)) ∧
    (sClock(x) → (sKind .idx)(x)) ∧ (sInit(x) → sState(x)) ∧ (sFinal(x) → sState(x))

/-- The index elements come first, and the states, the variables and the
clocks are each an initial segment of them. -/
noncomputable def wfPrefix : L.Sentence :=
  fo% ∀ x y, sLt(x, y) → ((sKind .idx)(y) → (sKind .idx)(x)) ∧ (sState(y) → sState(x)) ∧
    (sVar(y) → sVar(x)) ∧ (sClock(y) → sClock(x))

/-- There is exactly one initial state. -/
noncomputable def wfInit : L.Sentence := fo% ∃ x, sInit(x) ∧ ∀ y, sInit(y) → y ≐ x

/-- Every transition has exactly one source, one target, one predicate root and
one clock-condition root. -/
noncomputable def wfTransFields : L.Sentence :=
  fo% ∀ t, (sKind .trans)(t) →
    (∃ q, sSrc(t, q) ∧ ∀ r, sSrc(t, r) → r ≐ q) ∧
    (∃ q, sDst(t, q) ∧ ∀ r, sDst(t, r) → r ≐ q) ∧
    (∃ q, sPRoot(t, q) ∧ ∀ r, sPRoot(t, r) → r ≐ q) ∧
    (∃ q, sGRoot(t, q) ∧ ∀ r, sGRoot(t, r) → r ≐ q)

/-- The binary relations relate elements of the right sorts; children come
after their parent in the order and are nodes of the same kind of tree. -/
noncomputable def wfBinary : L.Sentence :=
  fo% ∀ x y,
    (sSrc(x, y) → (sKind .trans)(x) ∧ sState(y)) ∧
    (sDst(x, y) → (sKind .trans)(x) ∧ sState(y)) ∧
    (sLabel(x, y) → (sKind .trans)(x) ∧ sVar(y)) ∧
    (sReset(x, y) → (sKind .trans)(x) ∧ sClock(y)) ∧
    (sPRoot(x, y) → (sKind .trans)(x) ∧ isPN⟨y⟩) ∧
    (sGRoot(x, y) → (sKind .trans)(x) ∧ isGN⟨y⟩) ∧
    (sLeft(x, y) → sLt(x, y) ∧ ((isPN⟨x⟩ ∧ isPN⟨y⟩) ∨ (isGN⟨x⟩ ∧ isGN⟨y⟩))) ∧
    (sRight(x, y) → sLt(x, y) ∧ ((isPN⟨x⟩ ∧ isPN⟨y⟩) ∨ (isGN⟨x⟩ ∧ isGN⟨y⟩))) ∧
    (sAclock(x, y) → (sKind .cAtom)(x) ∧ sClock(y)) ∧
    (sIdBit(x, y) → ((sKind .pType)(x) ∨ (sKind .pAttr)(x)) ∧ (sKind .idx)(y)) ∧
    (sNumBit(x, y) → ((sKind .pAttr)(x) ∨ (sKind .cAtom)(x)) ∧ (sKind .idx)(y)) ∧
    (sDenBit(x, y) → ((sKind .pAttr)(x) ∨ (sKind .cAtom)(x)) ∧ (sKind .idx)(y))

/-- The unary relations on nodes hold of nodes of the right sorts. -/
noncomputable def wfUnary : L.Sentence :=
  fo% ∀ x, (sNeg(x) → (sKind .pAttr)(x)) ∧
    ⋀ c : Cmp, ((sOp c)(x) → (sKind .pAttr)(x) ∨ (sKind .cAtom)(x))

/-- Intersections, conjunctions and disjunctions have exactly one first and one
second child, complements exactly one first child and no second one, leaves no
child. -/
noncomputable def wfChildren : L.Sentence :=
  fo% ∀ x,
    (((sKind .pInter)(x) ∨ (sKind .cAnd)(x) ∨ (sKind .cOr)(x)) →
      (∃ y, sLeft(x, y) ∧ ∀ z, sLeft(x, z) → z ≐ y) ∧
      (∃ y, sRight(x, y) ∧ ∀ z, sRight(x, z) → z ≐ y)) ∧
    ((sKind .pCompl)(x) →
      (∃ y, sLeft(x, y) ∧ ∀ z, sLeft(x, z) → z ≐ y) ∧ ∀ y, ¬ sRight(x, y)) ∧
    (isLeaf⟨x⟩ → ∀ y, ¬ sLeft(x, y) ∧ ¬ sRight(x, y))

/-- Every node `A ∼ a` or `z ∼ c` has exactly one comparison and a nonzero
denominator, and every node `z ∼ c` exactly one clock. -/
noncomputable def wfAtoms : L.Sentence :=
  fo% ∀ x, (((sKind .pAttr)(x) ∨ (sKind .cAtom)(x)) →
      (⋁ c : Cmp, (sOp c)(x)) ∧
      (⋀ p : {p : Cmp × Cmp // p.1 ≠ p.2}, ¬ ((sOp p.1.1)(x) ∧ (sOp p.1.2)(x))) ∧
      ∃ y, sDenBit(x, y)) ∧
    ((sKind .cAtom)(x) → ∃ z, sAclock(x, z) ∧ ∀ w, sAclock(x, w) → w ≐ z)

/-- Every node has at most one parent: no two nodes or transitions have a
common child or root. -/
noncomputable def wfParent : L.Sentence :=
  fo% ∀ x y z, (sLeft(x, z) ∨ sRight(x, z) ∨ sPRoot(x, z) ∨ sGRoot(x, z)) ∧
    (sLeft(y, z) ∨ sRight(y, z) ∨ sPRoot(y, z) ∨ sGRoot(y, z)) → x ≐ y

/-- No node is both the first and the second child of a node. -/
noncomputable def wfSide : L.Sentence := fo% ∀ x z, ¬ (sLeft(x, z) ∧ sRight(x, z))

/-- Every node is a child of a node or a root of a transition. -/
noncomputable def wfRooted : L.Sentence :=
  fo% ∀ z, isPN⟨z⟩ ∨ isGN⟨z⟩ → ∃ x, sLeft(x, z) ∨ sRight(x, z) ∨ sPRoot(x, z) ∨ sGRoot(x, z)


/-! ## Encoded timed CEA are well-formed structures -/

section EncWF

variable {T : Instance}

theorem info_out {a : ℕ} (h : N T ≤ a) : info T a = .out := by
  have hN := N_eq T
  have hK : ¬ a < K T := by omega
  have h2 : T.trans[a - K T]? = none := by rw [List.getElem?_eq_none_iff]; omega
  have h3 : (pRecs T)[a - pBase T]? = none := by
    rw [List.getElem?_eq_none_iff]; simp only [N, gBase] at h; omega
  have h4 : (gRecs T)[a - gBase T]? = none := by
    rw [List.getElem?_eq_none_iff]; simp only [N] at h; omega
  simp only [info, hK, ite_false, h2, h3, h4]

theorem info_eq_idx {a : ℕ} (h : info T a = .idx) : a < K T := by
  by_cases ha : a < N T
  · rcases info_cases a ha with ⟨h1, -⟩ | ⟨j, τ, -, -, h2⟩ | ⟨k, r, -, -, h2⟩ | ⟨k, r, -, -, h2⟩
    · exact h1
    all_goals rw [h2] at h; cases h
  · rw [info_out (by omega)] at h; cases h

theorem info_eq_tr {a j : ℕ} {τ : Transition} (h : info T a = .tr j τ) :
    a = K T + j ∧ T.trans[j]? = some τ := by
  by_cases ha : a < N T
  · rcases info_cases a ha with ⟨-, h2⟩ | ⟨j', τ', h1, h3, h2⟩ | ⟨k, r, -, -, h2⟩ |
      ⟨k, r, -, -, h2⟩
    · rw [h2] at h; cases h
    · rw [h2] at h; cases h; exact ⟨h1, h3⟩
    all_goals rw [h2] at h; cases h
  · rw [info_out (by omega)] at h; cases h

theorem info_eq_pn {a : ℕ} {r : PRec} (h : info T a = .pn r) :
    ∃ k, a = pBase T + k ∧ (pRecs T)[k]? = some r := by
  by_cases ha : a < N T
  · rcases info_cases a ha with ⟨-, h2⟩ | ⟨j', τ', -, -, h2⟩ | ⟨k, r', h1, h3, h2⟩ |
      ⟨k, r', -, -, h2⟩
    · rw [h2] at h; cases h
    · rw [h2] at h; cases h
    · rw [h2] at h; cases h; exact ⟨k, h1, h3⟩
    · rw [h2] at h; cases h
  · rw [info_out (by omega)] at h; cases h

theorem info_eq_gn {a : ℕ} {r : GRec} (h : info T a = .gn r) :
    ∃ k, a = gBase T + k ∧ (gRecs T)[k]? = some r := by
  by_cases ha : a < N T
  · rcases info_cases a ha with ⟨-, h2⟩ | ⟨j', τ', -, -, h2⟩ | ⟨k, r', -, -, h2⟩ |
      ⟨k, r', h1, h3, h2⟩
    · rw [h2] at h; cases h
    · rw [h2] at h; cases h
    · rw [h2] at h; cases h
    · rw [h2] at h; cases h; exact ⟨k, h1, h3⟩
  · rw [info_out (by omega)] at h; cases h

theorem ptr_pn {a : ℕ} {r : PRec} (h : info T a = .pn r) : PPtr a (gBase T) r := by
  obtain ⟨k, rfl, hk⟩ := info_eq_pn h
  rw [pRecs_eq] at hk
  have := flatPs_ptr T.trans (pBase T) k r hk
  rwa [← pRecs_eq] at this

theorem ptr_gn {a : ℕ} {r : GRec} (h : info T a = .gn r) : GPtr a (N T) r := by
  obtain ⟨k, rfl, hk⟩ := info_eq_gn h
  rw [gRecs_eq] at hk
  have := flatGs_ptr T.trans (gBase T) k r hk
  rwa [← gRecs_eq] at this

theorem ok_pn (hT : T.WellFormed) {a : ℕ} {r : PRec} (h : info T a = .pn r) :
    PRecOK (K T) r := by
  obtain ⟨k, rfl, hk⟩ := info_eq_pn h
  exact pRecs_ok hT r (List.mem_of_getElem? hk)

theorem ok_gn (hT : T.WellFormed) {a : ℕ} {r : GRec} (h : info T a = .gn r) :
    GRecOK (K T) T.numClocks r := by
  obtain ⟨k, rfl, hk⟩ := info_eq_gn h
  exact gRecs_ok hT r (List.mem_of_getElem? hk)

theorem pn_region {b : ℕ} (h1 : pBase T ≤ b) (h2 : b < gBase T) : ∃ r, info T b = .pn r := by
  have hb : b < N T := lt_of_lt_of_le h2 (gBase_le_N T)
  rcases info_cases b hb with ⟨h3, -⟩ | ⟨j, τ, h3, h4, -⟩ | ⟨k, r, -, -, h5⟩ | ⟨k, r, h3, -, -⟩
  · simp only [pBase] at h1; omega
  · have := (List.getElem?_eq_some_iff.mp h4).1; simp only [pBase] at h1; omega
  · exact ⟨r, h5⟩
  · omega

theorem gn_region {b : ℕ} (h1 : gBase T ≤ b) (h2 : b < N T) : ∃ r, info T b = .gn r := by
  rcases info_cases b h2 with ⟨h3, -⟩ | ⟨j, τ, h3, h4, -⟩ | ⟨k, r, h3, h4, -⟩ | ⟨k, r, -, -, h5⟩
  · simp only [gBase, pBase] at h1; omega
  · have := (List.getElem?_eq_some_iff.mp h4).1; simp only [gBase, pBase] at h1; omega
  · have := (List.getElem?_eq_some_iff.mp h4).1; simp only [gBase] at h1; omega
  · exact ⟨r, h5⟩

theorem pOff_region {j : ℕ} {τ : Transition} (hj : T.trans[j]? = some τ) :
    pBase T ≤ pOff (pBase T) T.trans j ∧ pOff (pBase T) T.trans j < gBase T := by
  have := pOff_add_le T.trans (pBase T) j τ hj
  have := pOff_ge (pBase T) T.trans j
  have := pcnt_pos τ.pred
  exact ⟨by omega, by simp only [gBase, pRecs_eq]; omega⟩

theorem gOff_region {j : ℕ} {τ : Transition} (hj : T.trans[j]? = some τ) :
    gBase T ≤ gOff (gBase T) T.trans j ∧ gOff (gBase T) T.trans j < N T := by
  have := gOff_add_le T.trans (gBase T) j τ hj
  have := gOff_ge (gBase T) T.trans j
  have := gcnt_pos τ.guard
  exact ⟨by omega, by simp only [N, gRecs_eq]; omega⟩

theorem relMap_enc (hT : T.WellFormed) {n : ℕ} (R : L.Relations n) (x : Fin n → encoding.Univ T) :
    RelMap R x ↔ encRel T R (fun j => (x j).val) = true := by
  change encBool T R x = true ↔ _
  simp only [encBool, hT, ite_true]

theorem kindOf_idx_iff {a : ℕ} (ha : a < N T) : kindOf T a = .idx ↔ a < K T := by
  rcases info_cases a ha with ⟨h1, h2⟩ | ⟨j, τ, h1, h3, h2⟩ | ⟨k, r, h1, h3, h2⟩ |
      ⟨k, r, h1, h3, h2⟩
  · simp [kindOf, h2, h1]
  · simp only [kindOf, h2, reduceCtorEq, false_iff]; omega
  · have : K T ≤ pBase T := by simp [pBase]
    cases r <;> simp only [kindOf, h2, reduceCtorEq, false_iff] <;> omega
  · have : K T ≤ gBase T := by simp [gBase, pBase]; omega
    cases r <;> simp only [kindOf, h2, reduceCtorEq, false_iff] <;> omega

theorem kindOf_pn {a : ℕ} {r : PRec} (h : info T a = .pn r) :
    kindOf T a = .pTop ∨ kindOf T a = .pType ∨ kindOf T a = .pAttr ∨ kindOf T a = .pInter ∨
      kindOf T a = .pCompl := by
  cases r <;> simp [kindOf, h]

theorem kindOf_gn {a : ℕ} {r : GRec} (h : info T a = .gn r) :
    kindOf T a = .cTop ∨ kindOf T a = .cAtom ∨ kindOf T a = .cAnd ∨ kindOf T a = .cOr := by
  cases r <;> simp [kindOf, h]

theorem kindOf_eq_trans {a : ℕ} (ha : a < N T) (h : kindOf T a = .trans) :
    ∃ j τ, info T a = .tr j τ := by
  rcases info_cases a ha with ⟨-, h2⟩ | ⟨j, τ, -, -, h2⟩ | ⟨k, r, -, -, h2⟩ | ⟨k, r, -, -, h2⟩
  · simp [kindOf, h2] at h
  · exact ⟨j, τ, h2⟩
  · cases r <;> simp [kindOf, h2] at h
  · cases r <;> simp [kindOf, h2] at h

theorem kindOf_eq_pn {a : ℕ} (ha : a < N T)
    (h : kindOf T a = .pTop ∨ kindOf T a = .pType ∨ kindOf T a = .pAttr ∨
      kindOf T a = .pInter ∨ kindOf T a = .pCompl) :
    ∃ r, info T a = .pn r := by
  rcases info_cases a ha with ⟨-, h2⟩ | ⟨j, τ, -, -, h2⟩ | ⟨k, r, -, -, h2⟩ | ⟨k, r, -, -, h2⟩
  · simp [kindOf, h2] at h
  · simp [kindOf, h2] at h
  · exact ⟨r, h2⟩
  · cases r <;> simp [kindOf, h2] at h

theorem kindOf_eq_gn {a : ℕ} (ha : a < N T)
    (h : kindOf T a = .cTop ∨ kindOf T a = .cAtom ∨ kindOf T a = .cAnd ∨ kindOf T a = .cOr) :
    ∃ r, info T a = .gn r := by
  rcases info_cases a ha with ⟨-, h2⟩ | ⟨j, τ, -, -, h2⟩ | ⟨k, r, -, -, h2⟩ | ⟨k, r, -, -, h2⟩
  · simp [kindOf, h2] at h
  · simp [kindOf, h2] at h
  · cases r <;> simp [kindOf, h2] at h
  · exact ⟨r, h2⟩

/-- The position of an element of an encoded universe. -/
def pos (a : encoding.Univ T) : ℕ := Fin.val (n := N T) a

theorem pos_lt (a : encoding.Univ T) : pos a < N T := Fin.isLt (n := N T) a

theorem pos_inj {a b : encoding.Univ T} (h : pos a = pos b) : a = b := Fin.ext (n := N T) h

/-- The element at a position of an encoded universe. -/
def ept (T : Instance) (p : ℕ) (h : p < N T) : encoding.Univ T := (⟨p, h⟩ : Fin (N T))

@[simp] theorem pos_ept (p : ℕ) (h : p < N T) : pos (ept T p h) = p := rfl

theorem relMap_enc1 (hT : T.WellFormed) (R : L.Relations 1) (a : encoding.Univ T) :
    RelMap R ![a] ↔ encRel T R ![pos a] = true := by
  rw [relMap_enc hT]
  have : (fun j => ((![a] : Fin 1 → encoding.Univ T) j : Fin (N T)).val) = ![pos a] := by
    funext j; fin_cases j; rfl
  rw [this]

theorem relMap_enc2 (hT : T.WellFormed) (R : L.Relations 2) (a b : encoding.Univ T) :
    RelMap R ![a, b] ↔ encRel T R ![pos a, pos b] = true := by
  rw [relMap_enc hT]
  have : (fun j => ((![a, b] : Fin 2 → encoding.Univ T) j : Fin (N T)).val) =
      ![pos a, pos b] := by
    funext j; fin_cases j <;> rfl
  rw [this]

section EncRel
variable (p q : ℕ)
@[simp] theorem e_lt : encRel T sLt ![p, q] = decide (p < q) := rfl
@[simp] theorem e_kind (k : Kind) : encRel T (sKind k) ![p] = decide (kindOf T p = k) := rfl
@[simp] theorem e_state : encRel T sState ![p] = decide (p < T.numStates) := rfl
@[simp] theorem e_var : encRel T sVar ![p] = decide (p < T.numVars) := rfl
@[simp] theorem e_clock : encRel T sClock ![p] = decide (p < T.numClocks) := rfl
@[simp] theorem e_init : encRel T sInit ![p] = decide (p = T.init) := rfl
@[simp] theorem e_final : encRel T sFinal ![p] = decide (p ∈ T.final) := rfl
@[simp] theorem e_src : encRel T sSrc ![p, q] =
    (match info T p with | .tr _ τ => decide (q = τ.src) | _ => false) := rfl
@[simp] theorem e_dst : encRel T sDst ![p, q] =
    (match info T p with | .tr _ τ => decide (q = τ.dst) | _ => false) := rfl
@[simp] theorem e_label : encRel T sLabel ![p, q] =
    (match info T p with | .tr _ τ => decide (q ∈ τ.labels) | _ => false) := rfl
@[simp] theorem e_reset : encRel T sReset ![p, q] =
    (match info T p with | .tr _ τ => decide (q ∈ τ.resets) | _ => false) := rfl
@[simp] theorem e_pRoot : encRel T sPRoot ![p, q] =
    (match info T p with | .tr j _ => decide (q = pOff (pBase T) T.trans j) | _ => false) := by
  simp only [encRel, Matrix.cons_val_zero, Matrix.cons_val_one, pRootPos_eq]
@[simp] theorem e_gRoot : encRel T sGRoot ![p, q] =
    (match info T p with | .tr j _ => decide (q = gOff (gBase T) T.trans j) | _ => false) := by
  simp only [encRel, Matrix.cons_val_zero, Matrix.cons_val_one, gRootPos_eq]
@[simp] theorem e_left : encRel T sLeft ![p, q] =
    (match info T p with
      | .pn (.inter l _) => decide (q = l)
      | .pn (.compl c) => decide (q = c)
      | .gn (.and l _) => decide (q = l)
      | .gn (.or l _) => decide (q = l)
      | _ => false) := rfl
@[simp] theorem e_right : encRel T sRight ![p, q] =
    (match info T p with
      | .pn (.inter _ r) => decide (q = r)
      | .gn (.and _ r) => decide (q = r)
      | .gn (.or _ r) => decide (q = r)
      | _ => false) := rfl
@[simp] theorem e_aclock : encRel T sAclock ![p, q] =
    (match info T p with | .gn (.atom z _ _ _) => decide (q = z) | _ => false) := rfl
@[simp] theorem e_op (c : Cmp) : encRel T (sOp c) ![p] =
    (match info T p with
      | .pn (.attr _ c' _ _) => decide (c = c')
      | .gn (.atom _ c' _ _) => decide (c = c')
      | _ => false) := rfl
@[simp] theorem e_neg : encRel T sNeg ![p] =
    (match info T p with | .pn (.attr _ _ num _) => decide (num < 0) | _ => false) := rfl
@[simp] theorem e_idBit : encRel T sIdBit ![p, q] =
    (match info T p with
      | .pn (.typeIs R) => decide (q < K T) && R.testBit q
      | .pn (.attr A _ _ _) => decide (q < K T) && A.testBit q
      | _ => false) := rfl
@[simp] theorem e_numBit : encRel T sNumBit ![p, q] =
    (match info T p with
      | .pn (.attr _ _ num _) => decide (q < K T) && num.natAbs.testBit q
      | .gn (.atom _ _ num _) => decide (q < K T) && num.testBit q
      | _ => false) := rfl
@[simp] theorem e_denBit : encRel T sDenBit ![p, q] =
    (match info T p with
      | .pn (.attr _ _ _ den) => decide (q < K T) && den.testBit q
      | .gn (.atom _ _ _ den) => decide (q < K T) && den.testBit q
      | _ => false) := rfl
end EncRel

/-- The simp set unfolding the realization of a clause. -/
macro "wf_unfold" : tactic => `(tactic| simp only [Sentence.Realize, Formula.realize_iAlls,
  Formula.realize_iExs, Formula.realize_inf, Formula.realize_sup, Formula.realize_imp,
  Formula.realize_not, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal,
  Term.realize_var, Formula.realize_iInf, Formula.realize_iSup, isPN, isGN, isLeaf, Sum.elim_inr,
  Sum.elim_inl])

/-- Unfold a clause on an encoded instance down to the encoder. -/
macro "wf_enc" hT:term : tactic => `(tactic| (wf_unfold; simp only [relMap_enc1 $hT,
  relMap_enc2 $hT, e_lt, e_kind, e_state, e_var, e_clock, e_init, e_final, decide_eq_true_eq]))

theorem enc_wfIrrefl (hT : T.WellFormed) : encoding.Univ T ⊨ wfIrrefl := by
  rw [wfIrrefl]; wf_enc hT; simp

theorem enc_wfTrans (hT : T.WellFormed) : encoding.Univ T ⊨ wfTrans := by
  rw [wfTrans]; wf_enc hT; intro i h; omega

theorem enc_wfTotal (hT : T.WellFormed) : encoding.Univ T ⊨ wfTotal := by
  rw [wfTotal]; wf_enc hT; intro i
  rcases lt_trichotomy (pos (i 0)) (pos (i 1)) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (pos_inj h))
  · exact Or.inr (Or.inr h)

theorem enc_wfSort (hT : T.WellFormed) : encoding.Univ T ⊨ wfSort := by
  rw [wfSort]; wf_enc hT; intro i; exact ⟨_, rfl⟩

theorem enc_wfSortUnique (hT : T.WellFormed) : encoding.Univ T ⊨ wfSortUnique := by
  rw [wfSortUnique]; wf_enc hT
  rintro i ⟨⟨k, k'⟩, hk⟩ ⟨h1, h2⟩
  exact hk (h1.symm.trans h2)

theorem enc_wfIndex (hT : T.WellFormed) : encoding.Univ T ⊨ wfIndex := by
  rw [wfIndex]; wf_enc hT
  intro i
  have hS := numStates_lt_K T
  have hV := numVars_lt_K T
  have hC := numClocks_lt_K T
  have hk := kindOf_idx_iff (T := T) (pos_lt (i 0))
  refine ⟨fun h => hk.mpr (by omega), fun h => hk.mpr (by omega), fun h => hk.mpr (by omega),
    fun h => by rw [h]; exact hT.1, fun h => hT.2.1 _ h⟩

theorem enc_wfPrefix (hT : T.WellFormed) : encoding.Univ T ⊨ wfPrefix := by
  rw [wfPrefix]; wf_enc hT
  intro i hlt
  rw [kindOf_idx_iff (pos_lt (i 0)), kindOf_idx_iff (pos_lt (i 1))]
  omega

theorem enc_wfInit (hT : T.WellFormed) : encoding.Univ T ⊨ wfInit := by
  rw [wfInit]; wf_enc hT
  have := hT.1
  have := numStates_lt_K T
  have := K_le_N T
  refine ⟨fun _ => ept T T.init (by omega), rfl, fun j hj => ?_⟩
  exact pos_inj hj

theorem enc_wfTransFields (hT : T.WellFormed) : encoding.Univ T ⊨ wfTransFields := by
  rw [wfTransFields]; wf_enc hT
  intro i h
  obtain ⟨j, τ, hj⟩ := kindOf_eq_trans (pos_lt _) h
  obtain ⟨-, hjτ⟩ := info_eq_tr hj
  have hw := hT.2.2 τ (List.mem_of_getElem? hjτ)
  have := numStates_lt_K T
  have := K_le_N T
  have hp := pOff_region hjτ
  have hg := gOff_region hjτ
  have := gBase_le_N T
  simp only [e_src, e_dst, e_pRoot, e_gRoot, hj, decide_eq_true_eq]
  refine ⟨⟨fun _ => ept T τ.src (by omega), rfl, fun i2 h2 => pos_inj h2⟩,
    ⟨fun _ => ept T τ.dst (by omega), rfl, fun i2 h2 => pos_inj h2⟩,
    ⟨fun _ => ept T (pOff (pBase T) T.trans j) (by omega), rfl, fun i2 h2 => pos_inj h2⟩,
    ⟨fun _ => ept T _ hg.2, rfl, fun i2 h2 => pos_inj h2⟩⟩

theorem enc_wfBinary (hT : T.WellFormed) : encoding.Univ T ⊨ wfBinary := by
  rw [wfBinary]; wf_enc hT
  intro i
  have hS := numStates_lt_K T
  have hV := numVars_lt_K T
  have hC := numClocks_lt_K T
  have hKN := K_le_N T
  have hgN := gBase_le_N T
  have hq := pos_lt (i 1)
  have hidx := kindOf_idx_iff (T := T) hq
  rcases info_cases (pos (i 0)) (pos_lt _) with ⟨h1, h2⟩ | ⟨j, τ, h1, h3, h2⟩ |
      ⟨k, r, h1, h3, h2⟩ | ⟨k, r, h1, h3, h2⟩
  · simp [e_src, e_dst, e_label, e_reset, e_pRoot, e_gRoot, e_left, e_right, e_aclock,
      e_idBit, e_numBit, e_denBit, h2]
  · have hw := hT.2.2 τ (List.mem_of_getElem? h3)
    have hp := pOff_region h3
    have hg := gOff_region h3
    simp only [e_src, e_dst, e_label, e_reset, e_pRoot, e_gRoot, e_left, e_right, e_aclock,
      e_idBit, e_numBit, e_denBit, h2, decide_eq_true_eq, kindOf, Bool.false_eq_true,
      false_imp_iff, and_true, true_and]
    refine ⟨fun h => by omega, fun h => by omega,
      fun h => by have := Finset.mem_range.mp (hw.2.2.1 h); omega,
      fun h => by have := Finset.mem_range.mp (hw.2.2.2.1 h); omega, fun h => ?_, fun h => ?_⟩
    · obtain ⟨r, hr⟩ := pn_region (T := T) (b := pos (i 1)) (by omega) (by omega)
      exact kindOf_pn hr
    · obtain ⟨r, hr⟩ := gn_region (T := T) (b := pos (i 1)) (by omega) (by omega)
      exact kindOf_gn hr
  · have hptr := ptr_pn h2
    have hok := ok_pn hT h2
    have hpn := kindOf_pn h2
    have hb : pBase T ≤ pos (i 0) := by omega
    cases r with
    | inter l r =>
      simp only [PPtr] at hptr
      simp only [e_src, e_dst, e_label, e_reset, e_pRoot, e_gRoot, e_left, e_right, e_aclock,
        e_idBit, e_numBit, e_denBit, h2, decide_eq_true_eq, Bool.false_eq_true,
        false_imp_iff, and_true, true_and]
      refine ⟨fun h => ⟨by omega, Or.inl ⟨hpn, ?_⟩⟩, fun h => ⟨by omega, Or.inl ⟨hpn, ?_⟩⟩⟩
      · obtain ⟨r, hr⟩ := pn_region (T := T) (b := pos (i 1)) (by omega) (by omega)
        exact kindOf_pn hr
      · obtain ⟨r, hr⟩ := pn_region (T := T) (b := pos (i 1)) (by omega) (by omega)
        exact kindOf_pn hr
    | compl c =>
      simp only [PPtr] at hptr
      simp only [e_src, e_dst, e_label, e_reset, e_pRoot, e_gRoot, e_left, e_right, e_aclock,
        e_idBit, e_numBit, e_denBit, h2, decide_eq_true_eq, Bool.false_eq_true,
        false_imp_iff, and_true, true_and]
      refine fun h => ⟨by omega, Or.inl ⟨hpn, ?_⟩⟩
      obtain ⟨r, hr⟩ := pn_region (T := T) (b := pos (i 1)) (by omega) (by omega)
      exact kindOf_pn hr
    | top => simp [e_src, e_dst, e_label, e_reset, e_pRoot, e_gRoot, e_left, e_right, e_aclock,
        e_idBit, e_numBit, e_denBit, h2]
    | typeIs R =>
      simp only [e_src, e_dst, e_label, e_reset, e_pRoot, e_gRoot, e_left, e_right, e_aclock,
        e_idBit, e_numBit, e_denBit, h2, decide_eq_true_eq, Bool.false_eq_true,
        false_imp_iff, and_true, true_and, Bool.and_eq_true, kindOf]
      exact fun h => ⟨by simp, hidx.mpr h.1⟩
    | attr A op num den =>
      simp only [e_src, e_dst, e_label, e_reset, e_pRoot, e_gRoot, e_left, e_right, e_aclock,
        e_idBit, e_numBit, e_denBit, h2, decide_eq_true_eq, Bool.false_eq_true,
        false_imp_iff, true_and, Bool.and_eq_true, kindOf]
      exact ⟨fun h => ⟨by simp, hidx.mpr h.1⟩, fun h => ⟨by simp, hidx.mpr h.1⟩,
        fun h => ⟨by simp, hidx.mpr h.1⟩⟩
  · have hptr := ptr_gn h2
    have hgn := kindOf_gn h2
    have hb : gBase T ≤ pos (i 0) := by omega
    cases r with
    | and l r | or l r =>
      simp only [GPtr] at hptr
      simp only [e_src, e_dst, e_label, e_reset, e_pRoot, e_gRoot, e_left, e_right, e_aclock,
        e_idBit, e_numBit, e_denBit, h2, decide_eq_true_eq, Bool.false_eq_true,
        false_imp_iff, and_true, true_and]
      refine ⟨fun h => ⟨by omega, Or.inr ⟨hgn, ?_⟩⟩, fun h => ⟨by omega, Or.inr ⟨hgn, ?_⟩⟩⟩
      · obtain ⟨r, hr⟩ := gn_region (T := T) (b := pos (i 1)) (by omega) (by omega)
        exact kindOf_gn hr
      · obtain ⟨r, hr⟩ := gn_region (T := T) (b := pos (i 1)) (by omega) (by omega)
        exact kindOf_gn hr
    | top => simp [e_src, e_dst, e_label, e_reset, e_pRoot, e_gRoot, e_left, e_right, e_aclock,
        e_idBit, e_numBit, e_denBit, h2]
    | atom z op num den =>
      have hok := ok_gn hT h2
      simp only [GRecOK] at hok
      simp only [e_src, e_dst, e_label, e_reset, e_pRoot, e_gRoot, e_left, e_right, e_aclock,
        e_idBit, e_numBit, e_denBit, h2, decide_eq_true_eq, Bool.false_eq_true,
        false_imp_iff, true_and, Bool.and_eq_true, kindOf]
      exact ⟨fun h => by omega, fun h => ⟨by simp, hidx.mpr h.1⟩,
        fun h => ⟨by simp, hidx.mpr h.1⟩⟩

theorem enc_wfUnary (hT : T.WellFormed) : encoding.Univ T ⊨ wfUnary := by
  rw [wfUnary]; wf_enc hT
  intro i
  simp only [e_neg, e_op]
  cases h : info T (pos (i 0)) with
  | pn r => cases r <;> simp [kindOf, h]
  | gn r => cases r <;> simp [kindOf, h]
  | _ => simp

theorem enc_wfChildren (hT : T.WellFormed) : encoding.Univ T ⊨ wfChildren := by
  rw [wfChildren]; wf_enc hT
  intro i
  have hgN := gBase_le_N T
  simp only [e_left, e_right]
  cases h : info T (pos (i 0)) with
  | pn r =>
    have hptr := ptr_pn h
    cases r with
    | inter l r =>
      simp only [PPtr] at hptr
      simp only [kindOf, h, decide_eq_true_eq, true_implies, reduceCtorEq,
        or_false, and_true, IsEmpty.forall_iff]
      exact ⟨⟨fun _ => ept T l (by omega), rfl, fun i2 h2 => pos_inj h2⟩,
        ⟨fun _ => ept T r (by omega), rfl, fun i2 h2 => pos_inj h2⟩⟩
    | compl c =>
      simp only [PPtr] at hptr
      simp only [kindOf, h, decide_eq_true_eq, reduceCtorEq, false_implies, or_false,
        true_and, true_implies, and_true, Bool.false_eq_true, not_false_eq_true, implies_true]
      exact ⟨fun _ => ept T c (by omega), rfl, fun i2 h2 => pos_inj h2⟩
    | _ => simp [kindOf, h]
  | gn r =>
    have hptr := ptr_gn h
    cases r with
    | and l r | or l r =>
      simp only [GPtr] at hptr
      simp only [kindOf, h, decide_eq_true_eq, or_true, true_implies, reduceCtorEq,
        or_false, and_true, IsEmpty.forall_iff]
      exact ⟨⟨fun _ => ept T l (by omega), rfl, fun i2 h2 => pos_inj h2⟩,
        ⟨fun _ => ept T r (by omega), rfl, fun i2 h2 => pos_inj h2⟩⟩
    | _ => simp [kindOf, h]
  | _ => simp [kindOf, h]

theorem exists_bit {d B : ℕ} (hd : d ≠ 0) (hB : d < 2 ^ B) : ∃ i, i < B ∧ d.testBit i = true := by
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hd
  exact ⟨i, testBit_lt hB hi, hi⟩

theorem enc_wfAtoms (hT : T.WellFormed) : encoding.Univ T ⊨ wfAtoms := by
  rw [wfAtoms]; wf_enc hT
  intro i
  have hKN := K_le_N T
  have hC := numClocks_lt_K T
  simp only [e_op, e_denBit, e_aclock]
  cases h : info T (pos (i 0)) with
  | pn r =>
    cases r with
    | attr A op num den =>
      have hok := ok_pn hT h
      simp only [PRecOK] at hok
      obtain ⟨b, hb, hbit⟩ := exists_bit hok.2.2.2 hok.2.2.1
      simp only [kindOf, h, decide_eq_true_eq, true_or, true_implies, reduceCtorEq,
        false_implies, and_true, Bool.and_eq_true]
      refine ⟨⟨op, rfl⟩, fun p hp => ?_, fun _ => ept T b (by omega), by simpa using hb, hbit⟩
      exact p.2 (hp.1.trans hp.2.symm)
    | _ => simp [kindOf, h]
  | gn r =>
    cases r with
    | atom z op num den =>
      have hok := ok_gn hT h
      simp only [GRecOK] at hok
      obtain ⟨b, hb, hbit⟩ := exists_bit hok.2.2.2 hok.2.2.1
      simp only [kindOf, h, decide_eq_true_eq, or_true, true_implies, reduceCtorEq,
        Bool.and_eq_true]
      refine ⟨⟨⟨op, rfl⟩, fun p hp => ?_, fun _ => ept T b (by omega), by simpa using hb, hbit⟩,
        fun _ => ept T z (by omega), rfl, fun i2 h2 => pos_inj h2⟩
      exact p.2 (hp.1.trans hp.2.symm)
    | _ => simp [kindOf, h]
  | _ => simp [kindOf, h]


end EncWF


end Spec


namespace Spec

open FirstOrder Language Structure DescriptiveComplexity Problem

/-! ## Trees: every node has exactly one parent -/

/-- `z` is the first (`s = true`) or second (`s = false`) child of a predicate
node record. -/
def PChild : PRec → ℕ → Bool → Prop
  | .inter l r, z, s => (s = true ∧ z = l) ∨ (s = false ∧ z = r)
  | .compl c, z, s => s = true ∧ z = c
  | _, _, _ => False

/-- `z` is the first (`s = true`) or second (`s = false`) child of a
clock-condition node record. -/
def GChild : GRec → ℕ → Bool → Prop
  | .and l r, z, s => (s = true ∧ z = l) ∨ (s = false ∧ z = r)
  | .or l r, z, s => (s = true ∧ z = l) ∨ (s = false ∧ z = r)
  | _, _, _ => False

/-- The parent of a position in a flattened predicate, with the side. -/
def parentP (o : ℕ) : Pred → ℕ → Option (ℕ × Bool)
  | .inter P₁ P₂, z =>
    if z = o + 1 then some (o, true)
    else if z = o + 1 + pcnt P₁ then some (o, false)
    else if z < o + 1 + pcnt P₁ then parentP (o + 1) P₁ z
    else parentP (o + 1 + pcnt P₁) P₂ z
  | .compl P, z => if z = o + 1 then some (o, true) else parentP (o + 1) P z
  | _, _ => none

/-- The parent of a position in a flattened clock condition, with the side. -/
def parentG (o : ℕ) : ClockCond → ℕ → Option (ℕ × Bool)
  | .and γ₁ γ₂, z =>
    if z = o + 1 then some (o, true)
    else if z = o + 1 + gcnt γ₁ then some (o, false)
    else if z < o + 1 + gcnt γ₁ then parentG (o + 1) γ₁ z
    else parentG (o + 1 + gcnt γ₁) γ₂ z
  | .or γ₁ γ₂, z =>
    if z = o + 1 then some (o, true)
    else if z = o + 1 + gcnt γ₁ then some (o, false)
    else if z < o + 1 + gcnt γ₁ then parentG (o + 1) γ₁ z
    else parentG (o + 1 + gcnt γ₁) γ₂ z
  | _, _ => none

theorem PChild.ptr {p hi z : ℕ} {r : PRec} {s : Bool} (h : PPtr p hi r) (hc : PChild r z s) :
    p < z ∧ z < hi := by
  cases r <;> simp only [PPtr, PChild] at h hc <;> omega

theorem GChild.ptr {p hi z : ℕ} {r : GRec} {s : Bool} (h : GPtr p hi r) (hc : GChild r z s) :
    p < z ∧ z < hi := by
  cases r <;> simp only [GPtr, GChild] at h hc <;> omega

theorem flatP_parent (P : Pred) (o k z : ℕ) (r : PRec) (s : Bool)
    (hk : (flatP o P)[k]? = some r) (hc : PChild r z s) : parentP o P z = some (o + k, s) := by
  induction P generalizing o k with
  | inter P₁ P₂ h₁ h₂ =>
    have c₁ := pcnt_pos P₁
    rcases k with _ | k
    · simp only [flatP, List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simp only [PChild] at hc
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [parentP]
      · simp [parentP]; omega
    · simp only [flatP, List.getElem?_cons_succ] at hk
      rcases getElem?_append_cons hk with ⟨hk', h⟩ | ⟨hk', h⟩
      · have := h₁ (o + 1) k h
        have hp := (flatP_ptr _ _ _ r h)
        have hz := hc.ptr hp
        simp only [parentP]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), this]
        congr 2; omega
      · rw [length_flatP] at hk' h
        have := h₂ _ _ h
        have hp := (flatP_ptr _ _ _ r h)
        have hz := hc.ptr hp
        simp only [parentP]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), this]
        congr 2; omega
  | compl P h =>
    rcases k with _ | k
    · simp only [flatP, List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simp only [PChild] at hc
      obtain ⟨rfl, rfl⟩ := hc
      simp [parentP]
    · simp only [flatP, List.getElem?_cons_succ] at hk
      have := h (o + 1) k hk
      have hp := (flatP_ptr _ _ _ r hk)
      have hz := hc.ptr hp
      simp only [parentP]
      rw [ite_eq_right (by omega), this]
      congr 2; omega
  | _ =>
    rcases k with _ | k
    · simp only [flatP, List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk; simp [PChild] at hc
    · simp [flatP] at hk

theorem flatG_parent (γ : ClockCond) (o k z : ℕ) (r : GRec) (s : Bool)
    (hk : (flatG o γ)[k]? = some r) (hc : GChild r z s) : parentG o γ z = some (o + k, s) := by
  induction γ generalizing o k with
  | and γ₁ γ₂ h₁ h₂ | or γ₁ γ₂ h₁ h₂ =>
    have c₁ := gcnt_pos γ₁
    rcases k with _ | k
    · simp only [flatG, List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simp only [GChild] at hc
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [parentG]
      · simp [parentG]; omega
    · simp only [flatG, List.getElem?_cons_succ] at hk
      rcases getElem?_append_cons hk with ⟨hk', h⟩ | ⟨hk', h⟩
      · have := h₁ (o + 1) k h
        have hp := (flatG_ptr _ _ _ r h)
        have hz := hc.ptr hp
        simp only [parentG]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), this]
        congr 2; omega
      · rw [length_flatG] at hk' h
        have := h₂ _ _ h
        have hp := (flatG_ptr _ _ _ r h)
        have hz := hc.ptr hp
        simp only [parentG]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), this]
        congr 2; omega
  | _ =>
    rcases k with _ | k
    · simp only [flatG, List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk; simp [GChild] at hc
    · simp [flatG] at hk

theorem flatP_has_parent (P : Pred) (o z : ℕ) (h1 : o < z) (h2 : z < o + pcnt P) :
    ∃ (k : ℕ) (r : PRec) (s : Bool), (flatP o P)[k]? = some r ∧ PChild r z s := by
  induction P generalizing o with
  | inter P₁ P₂ ih₁ ih₂ =>
    simp only [pcnt] at h2
    by_cases e1 : z = o + 1
    · exact ⟨(0 : ℕ), .inter (o + 1) (o + 1 + pcnt P₁), true, by simp [flatP], by simp [PChild, e1]⟩
    by_cases e2 : z = o + 1 + pcnt P₁
    · exact ⟨(0 : ℕ), .inter (o + 1) (o + 1 + pcnt P₁), false, by simp [flatP], by simp [PChild, e2]⟩
    by_cases e3 : z < o + 1 + pcnt P₁
    · obtain ⟨k, r, s, hk, hc⟩ := ih₁ (o + 1) (by omega) e3
      exact ⟨k + 1, r, s, by simp only [flatP]; exact getElem?_cons_append_left hk, hc⟩
    · obtain ⟨k, r, s, hk, hc⟩ := ih₂ (o + 1 + pcnt P₁) (by omega) (by omega)
      exact ⟨_, r, s, by simp only [flatP]; exact getElem?_cons_append_right hk, hc⟩
  | compl P ih =>
    simp only [pcnt] at h2
    by_cases e1 : z = o + 1
    · exact ⟨(0 : ℕ), .compl (o + 1), true, by simp [flatP], by simp [PChild, e1]⟩
    · obtain ⟨k, r, s, hk, hc⟩ := ih (o + 1) (by omega) (by omega)
      exact ⟨k + 1, r, s, by simp only [flatP]; exact getElem?_cons_left hk, hc⟩
  | _ => simp only [pcnt] at h2; omega

theorem flatG_has_parent (γ : ClockCond) (o z : ℕ) (h1 : o < z) (h2 : z < o + gcnt γ) :
    ∃ (k : ℕ) (r : GRec) (s : Bool), (flatG o γ)[k]? = some r ∧ GChild r z s := by
  induction γ generalizing o with
  | and γ₁ γ₂ ih₁ ih₂ =>
    simp only [gcnt] at h2
    by_cases e1 : z = o + 1
    · exact ⟨(0 : ℕ), .and (o + 1) (o + 1 + gcnt γ₁), true, by simp [flatG], by simp [GChild, e1]⟩
    by_cases e2 : z = o + 1 + gcnt γ₁
    · exact ⟨(0 : ℕ), .and (o + 1) (o + 1 + gcnt γ₁), false, by simp [flatG], by simp [GChild, e2]⟩
    by_cases e3 : z < o + 1 + gcnt γ₁
    · obtain ⟨k, r, s, hk, hc⟩ := ih₁ (o + 1) (by omega) e3
      exact ⟨k + 1, r, s, by simp only [flatG]; exact getElem?_cons_append_left hk, hc⟩
    · obtain ⟨k, r, s, hk, hc⟩ := ih₂ (o + 1 + gcnt γ₁) (by omega) (by omega)
      exact ⟨_, r, s, by simp only [flatG]; exact getElem?_cons_append_right hk, hc⟩
  | or γ₁ γ₂ ih₁ ih₂ =>
    simp only [gcnt] at h2
    by_cases e1 : z = o + 1
    · exact ⟨(0 : ℕ), .or (o + 1) (o + 1 + gcnt γ₁), true, by simp [flatG], by simp [GChild, e1]⟩
    by_cases e2 : z = o + 1 + gcnt γ₁
    · exact ⟨(0 : ℕ), .or (o + 1) (o + 1 + gcnt γ₁), false, by simp [flatG], by simp [GChild, e2]⟩
    by_cases e3 : z < o + 1 + gcnt γ₁
    · obtain ⟨k, r, s, hk, hc⟩ := ih₁ (o + 1) (by omega) e3
      exact ⟨k + 1, r, s, by simp only [flatG]; exact getElem?_cons_append_left hk, hc⟩
    · obtain ⟨k, r, s, hk, hc⟩ := ih₂ (o + 1 + gcnt γ₁) (by omega) (by omega)
      exact ⟨_, r, s, by simp only [flatG]; exact getElem?_cons_append_right hk, hc⟩
  | _ => simp only [gcnt] at h2; omega


theorem off_succ (f : Transition → ℕ) (ts : List Transition) (j : ℕ) (τ : Transition)
    (hj : ts[j]? = some τ) :
    ((ts.take (j + 1)).map f).sum = ((ts.take j).map f).sum + f τ := by
  rw [List.take_add_one, hj]; simp

theorem off_le_succ (f : Transition → ℕ) (ts : List Transition) (j : ℕ) :
    ((ts.take j).map f).sum ≤ ((ts.take (j + 1)).map f).sum := by
  rw [List.take_add_one]; simp

theorem off_mono (f : Transition → ℕ) (ts : List Transition) {j j' : ℕ} (h : j ≤ j') :
    ((ts.take j).map f).sum ≤ ((ts.take j').map f).sum := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (off_le_succ f ts _)

theorem off_disj (f : Transition → ℕ) (ts : List Transition) {j j' : ℕ} {τ : Transition}
    (hj : ts[j]? = some τ) (h : j < j') :
    ((ts.take j).map f).sum + f τ ≤ ((ts.take j').map f).sum := by
  rw [← off_succ f ts j τ hj]; exact off_mono f ts h

theorem off_block (f : Transition → ℕ) (ts : List Transition) {j j' : ℕ} {τ τ' : Transition}
    (hj : ts[j]? = some τ) (hj' : ts[j']? = some τ') (a : ℕ)
    (h1 : ((ts.take j).map f).sum ≤ a) (h2 : a < ((ts.take j).map f).sum + f τ)
    (h1' : ((ts.take j').map f).sum ≤ a) (h2' : a < ((ts.take j').map f).sum + f τ') :
    j = j' := by
  rcases lt_trichotomy j j' with h | h | h
  · have := off_disj f ts hj h; omega
  · exact h
  · have := off_disj f ts hj' h; omega

theorem flatPs_dec (ts : List Transition) (o k : ℕ) (r : PRec) (h : (flatPs o ts)[k]? = some r) :
    ∃ j τ, ts[j]? = some τ ∧ pOff o ts j ≤ o + k ∧ o + k < pOff o ts j + pcnt τ.pred ∧
      (flatP (pOff o ts j) τ.pred)[o + k - pOff o ts j]? = some r := by
  induction ts generalizing o k with
  | nil => simp [flatPs] at h
  | cons τ ts ih =>
    simp only [flatPs] at h
    rcases getElem?_append_cons h with ⟨hk, h'⟩ | ⟨hk, h'⟩
    · rw [length_flatP] at hk
      exact ⟨0, τ, rfl, by simp [pOff], by simp [pOff]; omega, by simpa [pOff] using h'⟩
    · rw [length_flatP] at hk h'
      obtain ⟨j, τ', hj, h1, h2, h3⟩ := ih (o + pcnt τ.pred) _ h'
      have hp : pOff o (τ :: ts) (j + 1) = pOff (o + pcnt τ.pred) ts j := by
        simp only [pOff, List.take_succ_cons, List.map_cons, List.sum_cons]; omega
      refine ⟨j + 1, τ', by simpa using hj, ?_, ?_, ?_⟩
      · rw [hp]; omega
      · rw [hp]; omega
      · rw [hp, show o + k - pOff (o + pcnt τ.pred) ts j =
          o + pcnt τ.pred + (k - pcnt τ.pred) - pOff (o + pcnt τ.pred) ts j by omega]
        exact h3

theorem flatGs_dec (ts : List Transition) (o k : ℕ) (r : GRec) (h : (flatGs o ts)[k]? = some r) :
    ∃ j τ, ts[j]? = some τ ∧ gOff o ts j ≤ o + k ∧ o + k < gOff o ts j + gcnt τ.guard ∧
      (flatG (gOff o ts j) τ.guard)[o + k - gOff o ts j]? = some r := by
  induction ts generalizing o k with
  | nil => simp [flatGs] at h
  | cons τ ts ih =>
    simp only [flatGs] at h
    rcases getElem?_append_cons h with ⟨hk, h'⟩ | ⟨hk, h'⟩
    · rw [length_flatG] at hk
      exact ⟨0, τ, rfl, by simp [gOff], by simp [gOff]; omega, by simpa [gOff] using h'⟩
    · rw [length_flatG] at hk h'
      obtain ⟨j, τ', hj, h1, h2, h3⟩ := ih (o + gcnt τ.guard) _ h'
      have hp : gOff o (τ :: ts) (j + 1) = gOff (o + gcnt τ.guard) ts j := by
        simp only [gOff, List.take_succ_cons, List.map_cons, List.sum_cons]; omega
      refine ⟨j + 1, τ', by simpa using hj, ?_, ?_, ?_⟩
      · rw [hp]; omega
      · rw [hp]; omega
      · rw [hp, show o + k - gOff (o + gcnt τ.guard) ts j =
          o + gcnt τ.guard + (k - gcnt τ.guard) - gOff (o + gcnt τ.guard) ts j by omega]
        exact h3


section EncTree

variable {T : Instance}

theorem pOff_block {j : ℕ} {τ : Transition} (_hj : T.trans[j]? = some τ) :
    pOff (pBase T) T.trans j < pOff (pBase T) T.trans j + pcnt τ.pred := by
  have := pcnt_pos τ.pred; omega

theorem pblock_unique {j j' : ℕ} {τ τ' : Transition} (hj : T.trans[j]? = some τ)
    (hj' : T.trans[j']? = some τ') (a : ℕ)
    (h1 : pOff (pBase T) T.trans j ≤ a) (h2 : a < pOff (pBase T) T.trans j + pcnt τ.pred)
    (h1' : pOff (pBase T) T.trans j' ≤ a) (h2' : a < pOff (pBase T) T.trans j' + pcnt τ'.pred) :
    j = j' := by
  simp only [pOff] at h1 h2 h1' h2'
  exact off_block (fun τ => pcnt τ.pred) T.trans hj hj' (a - pBase T) (by omega) (by omega)
    (by omega) (by omega)

theorem gblock_unique {j j' : ℕ} {τ τ' : Transition} (hj : T.trans[j]? = some τ)
    (hj' : T.trans[j']? = some τ') (a : ℕ)
    (h1 : gOff (gBase T) T.trans j ≤ a) (h2 : a < gOff (gBase T) T.trans j + gcnt τ.guard)
    (h1' : gOff (gBase T) T.trans j' ≤ a) (h2' : a < gOff (gBase T) T.trans j' + gcnt τ'.guard) :
    j = j' := by
  simp only [gOff] at h1 h2 h1' h2'
  exact off_block (fun τ => gcnt τ.guard) T.trans hj hj' (a - gBase T) (by omega) (by omega)
    (by omega) (by omega)

/-- A predicate node lies in the block of the predicate of one transition. -/
theorem pn_block {x : ℕ} {r : PRec} (h : info T x = .pn r) :
    ∃ j τ, T.trans[j]? = some τ ∧ pOff (pBase T) T.trans j ≤ x ∧
      x < pOff (pBase T) T.trans j + pcnt τ.pred ∧
      (flatP (pOff (pBase T) T.trans j) τ.pred)[x - pOff (pBase T) T.trans j]? = some r := by
  obtain ⟨k, rfl, hk⟩ := info_eq_pn h
  rw [pRecs_eq] at hk
  exact flatPs_dec T.trans (pBase T) k r hk

/-- A clock-condition node lies in the block of the clock condition of one
transition. -/
theorem gn_block {x : ℕ} {r : GRec} (h : info T x = .gn r) :
    ∃ j τ, T.trans[j]? = some τ ∧ gOff (gBase T) T.trans j ≤ x ∧
      x < gOff (gBase T) T.trans j + gcnt τ.guard ∧
      (flatG (gOff (gBase T) T.trans j) τ.guard)[x - gOff (gBase T) T.trans j]? = some r := by
  obtain ⟨k, rfl, hk⟩ := info_eq_gn h
  rw [gRecs_eq] at hk
  exact flatGs_dec T.trans (gBase T) k r hk

theorem pn_child_block {x z : ℕ} {r : PRec} {s : Bool} (h : info T x = .pn r)
    (hc : PChild r z s) :
    ∃ j τ, T.trans[j]? = some τ ∧ pOff (pBase T) T.trans j ≤ x ∧ x < z ∧
      z < pOff (pBase T) T.trans j + pcnt τ.pred ∧
      parentP (pOff (pBase T) T.trans j) τ.pred z = some (x, s) := by
  obtain ⟨j, τ, hj, h1, h2, h3⟩ := pn_block h
  have hp := flatP_ptr _ _ _ _ h3
  have hz := hc.ptr hp
  have := flatP_parent _ _ _ z r s h3 hc
  refine ⟨j, τ, hj, h1, by omega, by omega, ?_⟩
  rwa [show pOff (pBase T) T.trans j + (x - pOff (pBase T) T.trans j) = x by omega] at this

theorem gn_child_block {x z : ℕ} {r : GRec} {s : Bool} (h : info T x = .gn r)
    (hc : GChild r z s) :
    ∃ j τ, T.trans[j]? = some τ ∧ gOff (gBase T) T.trans j ≤ x ∧ x < z ∧
      z < gOff (gBase T) T.trans j + gcnt τ.guard ∧
      parentG (gOff (gBase T) T.trans j) τ.guard z = some (x, s) := by
  obtain ⟨j, τ, hj, h1, h2, h3⟩ := gn_block h
  have hp := flatG_ptr _ _ _ _ h3
  have hz := hc.ptr hp
  have := flatG_parent _ _ _ z r s h3 hc
  refine ⟨j, τ, hj, h1, by omega, by omega, ?_⟩
  rwa [show gOff (gBase T) T.trans j + (x - gOff (gBase T) T.trans j) = x by omega] at this

theorem pn_parent_unique {x y z : ℕ} {rx ry : PRec} {sx sy : Bool} (hx : info T x = .pn rx)
    (hcx : PChild rx z sx) (hy : info T y = .pn ry) (hcy : PChild ry z sy) : x = y ∧ sx = sy := by
  obtain ⟨j, τ, hj, h1, h2, h3, h4⟩ := pn_child_block hx hcx
  obtain ⟨j', τ', hj', h1', h2', h3', h4'⟩ := pn_child_block hy hcy
  obtain rfl := pblock_unique hj hj' z (by omega) h3 (by omega) h3'
  rw [hj] at hj'
  cases hj'
  rw [h4] at h4'
  cases h4'
  exact ⟨rfl, rfl⟩

theorem gn_parent_unique {x y z : ℕ} {rx ry : GRec} {sx sy : Bool} (hx : info T x = .gn rx)
    (hcx : GChild rx z sx) (hy : info T y = .gn ry) (hcy : GChild ry z sy) : x = y ∧ sx = sy := by
  obtain ⟨j, τ, hj, h1, h2, h3, h4⟩ := gn_child_block hx hcx
  obtain ⟨j', τ', hj', h1', h2', h3', h4'⟩ := gn_child_block hy hcy
  obtain rfl := gblock_unique hj hj' z (by omega) h3 (by omega) h3'
  rw [hj] at hj'
  cases hj'
  rw [h4] at h4'
  cases h4'
  exact ⟨rfl, rfl⟩

theorem pn_child_not_root {y z j : ℕ} {ry : PRec} {s : Bool} {τ : Transition}
    (hy : info T y = .pn ry) (hcy : PChild ry z s) (hj : T.trans[j]? = some τ) :
    z ≠ pOff (pBase T) T.trans j := by
  rintro rfl
  obtain ⟨j', τ', hj', h1', h2', h3', -⟩ := pn_child_block hy hcy
  have := pOff_block hj
  obtain rfl := pblock_unique hj hj' _ le_rfl this (by omega) h3'
  omega

theorem gn_child_not_root {y z j : ℕ} {ry : GRec} {s : Bool} {τ : Transition}
    (hy : info T y = .gn ry) (hcy : GChild ry z s) (hj : T.trans[j]? = some τ) :
    z ≠ gOff (gBase T) T.trans j := by
  rintro rfl
  obtain ⟨j', τ', hj', h1', h2', h3', -⟩ := gn_child_block hy hcy
  have := gcnt_pos τ.guard
  obtain rfl := gblock_unique hj hj' _ le_rfl (by omega) (by omega) h3'
  omega

theorem pOff_inj {j j' : ℕ} {τ τ' : Transition} (hj : T.trans[j]? = some τ)
    (hj' : T.trans[j']? = some τ')
    (h : pOff (pBase T) T.trans j = pOff (pBase T) T.trans j') : j = j' := by
  have := pcnt_pos τ.pred
  have := pcnt_pos τ'.pred
  exact pblock_unique hj hj' _ le_rfl (by omega) (by omega) (by omega)

theorem gOff_inj {j j' : ℕ} {τ τ' : Transition} (hj : T.trans[j]? = some τ)
    (hj' : T.trans[j']? = some τ')
    (h : gOff (gBase T) T.trans j = gOff (gBase T) T.trans j') : j = j' := by
  have := gcnt_pos τ.guard
  have := gcnt_pos τ'.guard
  exact gblock_unique hj hj' _ le_rfl (by omega) (by omega) (by omega)

theorem pn_rooted {z : ℕ} {r : PRec} (h : info T z = .pn r) :
    (∃ j τ, T.trans[j]? = some τ ∧ z = pOff (pBase T) T.trans j) ∨
      (∃ y ry s, info T y = .pn ry ∧ PChild ry z s) := by
  obtain ⟨j, τ, hj, h1, h2, -⟩ := pn_block h
  by_cases hz : z = pOff (pBase T) T.trans j
  · exact Or.inl ⟨j, τ, hj, hz⟩
  · obtain ⟨k, rec, s, hk, hc⟩ := flatP_has_parent τ.pred _ z (by omega) h2
    have := info_pn (T := T) (by rw [pRecs_eq]; exact flatPs_sub T.trans (pBase T) j τ hj k rec hk)
    exact Or.inr ⟨_, rec, s, this, hc⟩

theorem gn_rooted {z : ℕ} {r : GRec} (h : info T z = .gn r) :
    (∃ j τ, T.trans[j]? = some τ ∧ z = gOff (gBase T) T.trans j) ∨
      (∃ y ry s, info T y = .gn ry ∧ GChild ry z s) := by
  obtain ⟨j, τ, hj, h1, h2, -⟩ := gn_block h
  by_cases hz : z = gOff (gBase T) T.trans j
  · exact Or.inl ⟨j, τ, hj, hz⟩
  · obtain ⟨k, rec, s, hk, hc⟩ := flatG_has_parent τ.guard _ z (by omega) h2
    have := info_gn (T := T) (by rw [gRecs_eq]; exact flatGs_sub T.trans (gBase T) j τ hj k rec hk)
    exact Or.inr ⟨_, rec, s, this, hc⟩

theorem left_iff (p q : ℕ) : encRel T sLeft ![p, q] = true ↔
    (∃ r, info T p = .pn r ∧ PChild r q true) ∨ (∃ r, info T p = .gn r ∧ GChild r q true) := by
  rw [e_left]
  cases h : info T p with
  | pn r => cases r <;> simp [PChild]
  | gn r => cases r <;> simp [GChild]
  | _ => simp

theorem right_iff (p q : ℕ) : encRel T sRight ![p, q] = true ↔
    (∃ r, info T p = .pn r ∧ PChild r q false) ∨ (∃ r, info T p = .gn r ∧ GChild r q false) := by
  rw [e_right]
  cases h : info T p with
  | pn r => cases r <;> simp [PChild]
  | gn r => cases r <;> simp [GChild]
  | _ => simp

theorem pRoot_iff (p q : ℕ) : encRel T sPRoot ![p, q] = true ↔
    ∃ j τ, info T p = .tr j τ ∧ q = pOff (pBase T) T.trans j := by
  rw [e_pRoot]
  cases h : info T p <;> simp

theorem gRoot_iff (p q : ℕ) : encRel T sGRoot ![p, q] = true ↔
    ∃ j τ, info T p = .tr j τ ∧ q = gOff (gBase T) T.trans j := by
  rw [e_gRoot]
  cases h : info T p <;> simp

/-- `p` is the parent of `q`: `q` is a child of the node `p`, or a root of the
transition `p`. -/
def EPar (T : Instance) (p q : ℕ) : Prop :=
  (∃ r s, info T p = .pn r ∧ PChild r q s) ∨ (∃ r s, info T p = .gn r ∧ GChild r q s) ∨
    (∃ j τ, info T p = .tr j τ ∧ q = pOff (pBase T) T.trans j) ∨
    (∃ j τ, info T p = .tr j τ ∧ q = gOff (gBase T) T.trans j)

theorem par_iff (p q : ℕ) :
    (encRel T sLeft ![p, q] = true ∨ encRel T sRight ![p, q] = true ∨
      encRel T sPRoot ![p, q] = true ∨ encRel T sGRoot ![p, q] = true) ↔ EPar T p q := by
  rw [left_iff, right_iff, pRoot_iff, gRoot_iff, EPar]
  constructor
  · rintro ((⟨r, h, c⟩ | ⟨r, h, c⟩) | (⟨r, h, c⟩ | ⟨r, h, c⟩) | h | h)
    · exact Or.inl ⟨r, _, h, c⟩
    · exact Or.inr (Or.inl ⟨r, _, h, c⟩)
    · exact Or.inl ⟨r, _, h, c⟩
    · exact Or.inr (Or.inl ⟨r, _, h, c⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (⟨r, s, h, c⟩ | ⟨r, s, h, c⟩ | h | h)
    · cases s
      · exact Or.inr (Or.inl (Or.inl ⟨r, h, c⟩))
      · exact Or.inl (Or.inl ⟨r, h, c⟩)
    · cases s
      · exact Or.inr (Or.inl (Or.inr ⟨r, h, c⟩))
      · exact Or.inl (Or.inr ⟨r, h, c⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

theorem pn_child_lt {x z : ℕ} {r : PRec} {s : Bool} (h : info T x = .pn r) (hc : PChild r z s) :
    z < gBase T := by
  have := hc.ptr (ptr_pn h); omega

theorem gn_child_ge {x z : ℕ} {r : GRec} {s : Bool} (h : info T x = .gn r) (hc : GChild r z s) :
    gBase T ≤ z := by
  obtain ⟨k, rfl, -⟩ := info_eq_gn h
  have := hc.ptr (ptr_gn h); omega

theorem EPar.unique {x y z : ℕ} (hx : EPar T x z) (hy : EPar T y z) : x = y := by
  rcases hx with ⟨r, s, h, c⟩ | ⟨r, s, h, c⟩ | ⟨j, τ, h, rfl⟩ | ⟨j, τ, h, rfl⟩ <;>
    rcases hy with ⟨r', s', h', c'⟩ | ⟨r', s', h', c'⟩ | ⟨j', τ', h', e'⟩ | ⟨j', τ', h', e'⟩
  · exact (pn_parent_unique h c h' c').1
  · have := pn_child_lt h c; have := gn_child_ge h' c'; omega
  · obtain ⟨-, hj⟩ := info_eq_tr h'
    exact absurd e' (pn_child_not_root h c hj)
  · obtain ⟨-, hj⟩ := info_eq_tr h'
    have := gOff_region hj; have := pn_child_lt h c; omega
  · have := pn_child_lt h' c'; have := gn_child_ge h c; omega
  · exact (gn_parent_unique h c h' c').1
  · obtain ⟨-, hj⟩ := info_eq_tr h'
    have := pOff_region hj; have := gn_child_ge h c; omega
  · obtain ⟨-, hj⟩ := info_eq_tr h'
    exact absurd e' (gn_child_not_root h c hj)
  · obtain ⟨-, hj⟩ := info_eq_tr h
    exact absurd rfl (pn_child_not_root h' c' hj)
  · obtain ⟨-, hj⟩ := info_eq_tr h
    have := pOff_region hj; have := gn_child_ge h' c'; omega
  · obtain ⟨hx, hj⟩ := info_eq_tr h
    obtain ⟨hy, hj'⟩ := info_eq_tr h'
    obtain rfl := pOff_inj hj hj' e'
    omega
  · obtain ⟨-, hj⟩ := info_eq_tr h
    obtain ⟨-, hj'⟩ := info_eq_tr h'
    have := pOff_region hj; have := gOff_region hj'; omega
  · obtain ⟨-, hj⟩ := info_eq_tr h
    have := gOff_region hj; have := pn_child_lt h' c'; omega
  · obtain ⟨-, hj⟩ := info_eq_tr h
    exact absurd rfl (gn_child_not_root h' c' hj)
  · obtain ⟨-, hj⟩ := info_eq_tr h
    obtain ⟨-, hj'⟩ := info_eq_tr h'
    have := gOff_region hj; have := pOff_region hj'; omega
  · obtain ⟨hx, hj⟩ := info_eq_tr h
    obtain ⟨hy, hj'⟩ := info_eq_tr h'
    obtain rfl := gOff_inj hj hj' e'
    omega

theorem enc_wfParent (hT : T.WellFormed) : encoding.Univ T ⊨ wfParent := by
  rw [wfParent]; wf_enc hT
  intro i ⟨h1, h2⟩
  rw [par_iff] at h1 h2
  exact pos_inj (h1.unique h2)

theorem enc_wfSide (hT : T.WellFormed) : encoding.Univ T ⊨ wfSide := by
  rw [wfSide]; wf_enc hT
  rintro i ⟨h1, h2⟩
  rw [left_iff] at h1
  rw [right_iff] at h2
  rcases h1 with ⟨r, h, c⟩ | ⟨r, h, c⟩ <;> rcases h2 with ⟨r', h', c'⟩ | ⟨r', h', c'⟩
  · exact absurd (pn_parent_unique h c h' c').2 (by simp)
  · rw [h] at h'; cases h'
  · rw [h] at h'; cases h'
  · exact absurd (gn_parent_unique h c h' c').2 (by simp)

theorem enc_wfRooted (hT : T.WellFormed) : encoding.Univ T ⊨ wfRooted := by
  rw [wfRooted]; wf_enc hT
  intro i hz
  have hlt := pos_lt (i 0)
  have hKN := K_le_N T
  simp only [par_iff]
  rcases hz with hz | hz
  · obtain ⟨r, hr⟩ := kindOf_eq_pn hlt hz
    rcases pn_rooted hr with ⟨j, τ, hj, he⟩ | ⟨y, ry, s, hy, hc⟩
    · have := (List.getElem?_eq_some_iff.mp hj).1
      have hm : K T + T.trans.length ≤ N T := by rw [N_eq]; omega
      exact ⟨fun _ => ept T (K T + j) (by omega), Or.inr (Or.inr (Or.inl
        ⟨j, τ, info_tr hj, he⟩))⟩
    · have : y < N T := by
        obtain ⟨k, rfl, -⟩ := info_eq_pn hy
        have := hc.ptr (ptr_pn hy); omega
      exact ⟨fun _ => ept T y this, Or.inl ⟨ry, s, hy, hc⟩⟩
  · obtain ⟨r, hr⟩ := kindOf_eq_gn hlt hz
    rcases gn_rooted hr with ⟨j, τ, hj, he⟩ | ⟨y, ry, s, hy, hc⟩
    · have := (List.getElem?_eq_some_iff.mp hj).1
      have hm : K T + T.trans.length ≤ N T := by rw [N_eq]; omega
      exact ⟨fun _ => ept T (K T + j) (by omega), Or.inr (Or.inr (Or.inr
        ⟨j, τ, info_tr hj, he⟩))⟩
    · have : y < N T := by
        obtain ⟨k, rfl, -⟩ := info_eq_gn hy
        have := hc.ptr (ptr_gn hy); omega
      exact ⟨fun _ => ept T y this, Or.inr (Or.inl ⟨ry, s, hy, hc⟩)⟩

end EncTree

end Spec

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity Problem

/-! ## The well-formedness sentence, assembled -/

/-- **The well-formedness sentence**: the conjunction of the clauses above. The
structures satisfying it are, up to isomorphism, the encodings of well-formed
timed CEA, with an index block of any length at least the needed one. -/
noncomputable def wfSentence : L.Sentence :=
  wfIrrefl ⊓ wfTrans ⊓ wfTotal ⊓ wfSort ⊓ wfSortUnique ⊓ wfIndex ⊓ wfPrefix ⊓ wfInit ⊓
    wfTransFields ⊓ wfBinary ⊓ wfUnary ⊓ wfChildren ⊓ wfAtoms ⊓ wfParent ⊓ wfSide ⊓ wfRooted

/-- The well-formed structures. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

theorem realize_wfSentence {A : Type} [L.Structure A] : A ⊨ wfSentence ↔
    A ⊨ wfIrrefl ∧ A ⊨ wfTrans ∧ A ⊨ wfTotal ∧ A ⊨ wfSort ∧ A ⊨ wfSortUnique ∧
      A ⊨ wfIndex ∧ A ⊨ wfPrefix ∧ A ⊨ wfInit ∧ A ⊨ wfTransFields ∧ A ⊨ wfBinary ∧
      A ⊨ wfUnary ∧ A ⊨ wfChildren ∧ A ⊨ wfAtoms ∧ A ⊨ wfParent ∧ A ⊨ wfSide ∧
      A ⊨ wfRooted := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, and_assoc]

/-- Every encoded well-formed timed CEA satisfies the well-formedness
sentence. -/
theorem enc_wf {T : Instance} (hT : T.WellFormed) : encoding.Univ T ⊨ wfSentence :=
  realize_wfSentence.mpr ⟨enc_wfIrrefl hT, enc_wfTrans hT, enc_wfTotal hT, enc_wfSort hT,
    enc_wfSortUnique hT, enc_wfIndex hT, enc_wfPrefix hT, enc_wfInit hT, enc_wfTransFields hT,
    enc_wfBinary hT, enc_wfUnary hT, enc_wfChildren hT, enc_wfAtoms hT, enc_wfParent hT,
    enc_wfSide hT, enc_wfRooted hT⟩

/-! ## Faithfulness and decoding -/

theorem enc_not_wf {T : Instance} (hT : ¬ T.WellFormed) : ¬ encoding.Univ T ⊨ wfSentence := by
  intro h
  have hi := (realize_wfSentence.mp h).2.2.2.2.2.2.2.1
  rw [wfInit] at hi
  simp only [Sentence.Realize, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_inf, Formula.realize_imp,
    Formula.realize_rel₁, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl] at hi
  obtain ⟨i, hi, -⟩ := hi
  change encBool T sInit _ = true at hi
  simp [encBool, hT] at hi

theorem isLinB_of_wf (S : FinPresentation L) (h : Fin S.card ⊨ wfSentence) :
    isLinB S = true := by
  obtain ⟨h1, h2, h3, -⟩ := realize_wfSentence.mp h
  rw [wfIrrefl] at h1
  rw [wfTrans] at h2
  rw [wfTotal] at h3
  simp only [Sentence.Realize, Formula.realize_iAlls,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_imp,
    Formula.realize_not, Formula.realize_rel₂, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr] at h1 h2 h3
  rw [isLinB_iff]
  intro a b c
  refine ⟨?_, fun hab hbc => ?_, ?_⟩
  · exact Bool.eq_false_iff.mpr (h1 ![a])
  · exact h2 ![a, b, c] ⟨hab, hbc⟩
  · exact h3 ![a, b]

/-- The identity map from an encoded universe to the encoder's presentation is
an isomorphism. -/
def encIso (T : Instance) : encoding.Univ T ≃[L] Fin (pres T).card where
  toEquiv := _root_.Equiv.refl _
  map_fun' := fun f => isEmptyElim f
  map_rel' := fun _ _ => Iff.rfl

theorem faithful : encoding.Faithful IsYes (wellFormed ⊓ problem) := by
  intro T
  by_cases hT : T.WellFormed
  · rw [DecisionProblem.min_holds]
    have hW : wellFormed (encoding.Univ T) := enc_wf hT
    constructor
    · intro h
      exact ⟨hW, pres T, ⟨encIso T⟩, T, decode_pres hT, h⟩
    · rintro ⟨-, S, ⟨e⟩, T', hT', h⟩
      rw [← decode_iso (pres T) S (e.comp (encIso T).symm), decode_pres hT] at hT'
      cases hT'
      exact h
  · rw [DecisionProblem.min_holds]
    exact iff_of_false (fun h => hT h.1) (fun h => enc_not_wf hT h.1)

/-- **The decoding**: the computable decoder `decode`, sound for the problem and
total on well-formed presentations. -/
def decoding : Decoding L wellFormed IsYes problem where
  dec := decode
  sound S T hT := by
    constructor
    · intro h
      exact ⟨S, ⟨FirstOrder.Language.Equiv.refl L _⟩, T, hT, h⟩
    · rintro ⟨S', ⟨e⟩, T', hT', h⟩
      rw [← decode_iso S S' e] at hT'
      rw [Option.mem_def] at hT hT'
      rw [hT] at hT'
      cases hT'
      exact h
  total S _ hW := by
    have := isLinB_of_wf S hW
    simp [decode, this]

end Spec

/-- **Theorem 5.4** (García, Riveros, PODS 2025): deciding whether a timed CEA
has synchronous resets is PSPACE-complete, stated on the well-formed encoded
structures. -/
def MainStatement : Prop := DescriptiveComplexity.PSPACE.Complete (Spec.wellFormed ⊓ Spec.problem)
