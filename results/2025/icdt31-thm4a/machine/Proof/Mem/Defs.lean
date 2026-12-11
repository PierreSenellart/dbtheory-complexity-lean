import Proof.Shape

/-!
# The state graph of the membership algorithm

A node is a word: a time code in thermometer form (`C` bits), followed by `2K + 3` blocks of `m`
bits, one bit per ground IDB atom: block `0` summarizes the past, blocks `1 … 2K+1` are the slices
at offsets `-K … K`, and block `2K + 2` summarizes the future.
-/

namespace Proof.Mem
open Problem

variable (q : Query)

/-- The largest number of operators in a body literal. -/
def K : ℕ := ((q.rules.flatMap (·.body)).map (·.ops.length)).foldr max 0

/-- The arity of a relation symbol in the program. -/
def arity (R : ℕ) : ℕ := ((q.atoms.find? (fun a => a.rel = R)).map (·.args.length)).getD 0

/-- The tuples of length `k` over `D`. -/
def tuples (D : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => D.flatMap fun d => (tuples D k).map (d :: ·)

/-- The objects of the database (with repetitions). -/
def dom (I : Instance) : List ℕ := I.slices.flatten.flatMap (·.args)

/-- The ground IDB atoms. -/
def GA (I : Instance) : List (ℕ × List ℕ) :=
  q.idb.dedup.flatMap fun R => (tuples (dom I) (arity q R)).map fun t => (R, t)

def m (I : Instance) : ℕ := (GA q I).length

/-- The number of middle time codes. -/
def L (I : Instance) : ℕ := I.slices.length + 2 * K q

/-- The width of the time code. -/
def C (I : Instance) : ℕ := L q I + 1

/-- The width of a node. -/
def width (I : Instance) : ℕ := C q I + (2 * K q + 3) * m q I

/-- The time code of a node. -/
def code (I : Instance) (u : List Bool) : ℕ := (u.take (C q I)).count true

/-- The raw bit of block `b`, position `x`. -/
def bit (I : Instance) (u : List Bool) (b x : ℕ) : Bool := u.getD (C q I + b * m q I + x) false

/-- The bit of block `b` for the atom `a`. -/
def atomBit (I : Instance) (u : List Bool) (b : ℕ) (a : ℕ × List ℕ) : Bool :=
  decide ((GA q I).idxOf a < m q I) && bit q I u b ((GA q I).idxOf a)

/-! ### Blocks -/

/-- The time `t'` lies in block `b` around `t`. -/
def inBlock (K : ℕ) (t : ℤ) (b : ℕ) (t' : ℤ) : Prop :=
  (b = 0 ∧ t' ≤ t - K - 1) ∨ (1 ≤ b ∧ b ≤ 2 * K + 1 ∧ t' = t + b - K - 1) ∨
    (2 * K + 2 ≤ b ∧ t + K + 1 ≤ t')

def Shape.lo (K : ℕ) : Shape → ℕ
  | .exact c => (c + K + 1).toNat
  | .ge c => (c + K + 1).toNat
  | .le _ => 0
  | .any => 0

def Shape.hi (K : ℕ) : Shape → ℕ
  | .exact c => (c + K + 1).toNat
  | .ge _ => 2 * K + 2
  | .le c => (c + K + 1).toNat
  | .any => 2 * K + 2

/-! ### Local evaluation -/

/-- The EDB atom `a` has a fact in the union of blocks `lo … hi` around the time of code `i`. -/
def edbEval (I : Instance) (i lo hi : ℕ) (a : ℕ × List ℕ) : Bool :=
  (List.range I.slices.length).any fun j =>
    (lo == 0 || decide (i + lo ≤ j + 2 * K q + 2)) &&
    (hi == 2 * K q + 2 || decide (j + 2 * K q + 2 ≤ i + hi)) &&
    (I.slices.getD j []).contains ⟨a.1, a.2⟩

/-- The IDB atom `a` has a bit set in one of the blocks `lo … hi`. -/
def idbEval (I : Instance) (u : List Bool) (lo hi : ℕ) (a : ℕ × List ℕ) : Bool :=
  (List.range (hi + 1 - lo)).any fun d => atomBit q I u (lo + d) a

/-- The value of a body literal under `ν` at the node `u` of code `i`. -/
def litEval (I : Instance) (u : List Bool) (i : ℕ) (lit : Literal) (ν : ℕ → ℕ) : Bool :=
  let a := (lit.atom.rel, lit.atom.args.map ν)
  let s := shape lit.ops
  if lit.atom.rel ∈ q.idb then idbEval q I u (Shape.lo (K q) s) (Shape.hi (K q) s) a
  else edbEval q I i (Shape.lo (K q) s) (Shape.hi (K q) s) a

/-- The assignment read from a tuple of values of the variables `vs`. -/
def asg (vs : List ℕ) (tup : List ℕ) (x : ℕ) : ℕ := tup.getD (vs.idxOf x) 0

def ruleOK (I : Instance) (u : List Bool) (i : ℕ) (r : Rule) : Bool :=
  (tuples (dom I) r.vars.dedup.length).all fun tup =>
    !(r.body.all fun lit => litEval q I u i lit (asg r.vars.dedup tup)) ||
      atomBit q I u (K q + 1) (r.head.rel, r.head.args.map (asg r.vars.dedup tup))

def rulesOK (I : Instance) (u : List Bool) (i : ℕ) : Bool :=
  q.rules.all fun r => ruleOK q I u i r

/-- The code of the time `ℓ` (when `ℓ ∈ tem(D)`). -/
def goalCode (I : Instance) : ℕ :=
  (List.range I.slices.length).findIdx (fun j : ℕ => decide (I.start + (j : ℤ) = I.time)) + K q + 1

def goalOK (I : Instance) (u : List Bool) (i : ℕ) : Bool :=
  !(i == goalCode q I) || !(atomBit q I u (K q + 1) (q.goal, I.tuple))

def codeOK (I : Instance) (i i' : ℕ) : Bool :=
  (i' == i + 1 && decide (i < L q I + 1)) || (i == 0 && i' == 0) ||
    (i == L q I + 1 && i' == L q I + 1)

def overlapOK (I : Instance) (u v : List Bool) : Bool :=
  (List.range (2 * K q * m q I)).all fun p =>
    v.getD (C q I + m q I + p) false == u.getD (C q I + 2 * m q I + p) false

def summaryOK (I : Instance) (u v : List Bool) : Bool :=
  (List.range (m q I)).all fun x =>
    (!(bit q I u 0 x || bit q I u 1 x) || bit q I v 0 x) &&
    (!(bit q I v (2 * K q + 1) x || bit q I v (2 * K q + 2) x) || bit q I u (2 * K q + 2) x)

/-- The edge relation of the state graph. -/
def edge (I : Instance) (u v : List Bool) : Bool :=
  codeOK q I (code q I u) (code q I v) && overlapOK q I u v && summaryOK q I u v &&
    rulesOK q I u (code q I u) && goalOK q I u (code q I u)

/-- The relation of the graph on words of the right width. -/
def Step (I : Instance) (u v : List Bool) : Prop :=
  u.length = width q I ∧ v.length = width q I ∧ edge q I u v = true

/-- Code `i` stands for time `t`. -/
def Aligned (I : Instance) (i : ℕ) (t : ℤ) : Prop :=
  (i = 0 ∧ t ≤ I.start - K q - 1) ∨
  (1 ≤ i ∧ i ≤ L q I ∧ t = I.start - K q - 1 + i) ∨
  (i = L q I + 1 ∧ I.start + I.slices.length + K q ≤ t)

/-- The lasso condition decided by the algorithm. -/
def Lasso (I : Instance) : Prop :=
  ∃ a b c e : List Bool, code q I a = 0 ∧ code q I b = L q I + 1 ∧
    Step q I a c ∧ Relation.ReflTransGen (Step q I) c a ∧
    Relation.ReflTransGen (Step q I) a b ∧
    Step q I b e ∧ Relation.ReflTransGen (Step q I) e b

end Proof.Mem
