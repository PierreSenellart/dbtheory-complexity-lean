import Proof.Read

/-!
# The Datalog query used for hardness

Following Lemma 4.4 of the paper, the query `Q⋆` combines

* a Datalog query whose evaluation is PTIME-hard: here the dual-rail evaluation of a Boolean
  circuit (`T`/`F`, one rule per gate rule of `DescriptiveComplexity.GateVal`), and
* a *chain* gadget that forces every proof tree of the answer to use every fact of the
  database. The paper chains the facts of `D` in an order; here the database carries, for each
  pair `(x, y)` of elements and each of the eight circuit relations `Rᵢ`, either the fact
  `Rᵢ(x, y)` or its complement `R̄ᵢ(x, y)`, together with the successor relation `Nx` of a
  linear order and its endpoints `Fst`, `Lst`; the rules `H`, `All`, `Row`, `Col` walk all
  pairs along the order, consuming every fact.

Unary circuit relations `U(x)` are represented by the binary `U(x, y)`, independent of `y`.

Relation indices: `0` isTrue, `1` isFalse, `2` isAnd, `3` isOr, `4` isNot, `5` out, `6` left,
`7` right.
-/

namespace WhyMin.Hard
open Problem

/-! ### Predicates -/

/-- The circuit relation `Rᵢ`, `i < 8`. -/
@[reducible] def posP (i : ℕ) : Pred := ⟨i, 2⟩
/-- The complement `R̄ᵢ` of the circuit relation `Rᵢ`. -/
@[reducible] def negP (i : ℕ) : Pred := ⟨8 + i, 2⟩
/-- The successor relation. -/
@[reducible] def nxP : Pred := ⟨16, 2⟩
/-- The least element. -/
@[reducible] def fstP : Pred := ⟨17, 1⟩
/-- The greatest element. -/
@[reducible] def lstP : Pred := ⟨18, 1⟩
/-- `Hᵢ(x, y)`: one of `Rᵢ(x, y)`, `R̄ᵢ(x, y)` is present. -/
@[reducible] def hP (i : ℕ) : Pred := ⟨20 + i, 2⟩
/-- `All(x, y)`: every `Hᵢ(x, y)` holds. -/
@[reducible] def allP : Pred := ⟨30, 2⟩
/-- `Row(x, y)`: `All(x, y')` for every `y' ≥ y`. -/
@[reducible] def rowP : Pred := ⟨31, 2⟩
/-- `Col(x)`: `Row(x', min)` for every `x' ≥ x`. -/
@[reducible] def colP : Pred := ⟨32, 1⟩
/-- True rail. -/
@[reducible] def tP : Pred := ⟨33, 1⟩
/-- False rail. -/
@[reducible] def fP : Pred := ⟨34, 1⟩
/-- The (nullary) answer predicate. -/
@[reducible] def goalP : Pred := ⟨35, 0⟩

/-- A binary atom. -/
def a2 (p : Pred) (x y : ℕ) : Atom := ⟨p, [x, y]⟩
/-- A unary atom. -/
def a1 (p : Pred) (x : ℕ) : Atom := ⟨p, [x]⟩

/-! ### Rules -/

def hPosRule (i : ℕ) : Rule := ⟨a2 (hP i) 0 1, [a2 (posP i) 0 1]⟩
def hNegRule (i : ℕ) : Rule := ⟨a2 (hP i) 0 1, [a2 (negP i) 0 1]⟩
def allRule : Rule := ⟨a2 allP 0 1, (List.range 8).map fun i => a2 (hP i) 0 1⟩
def row1 : Rule := ⟨a2 rowP 0 1, [a2 allP 0 1, a2 nxP 1 2, a2 rowP 0 2]⟩
def row2 : Rule := ⟨a2 rowP 0 1, [a2 allP 0 1, a1 lstP 1]⟩
def col1 : Rule := ⟨a1 colP 0, [a1 fstP 1, a2 rowP 0 1, a2 nxP 0 2, a1 colP 2]⟩
def col2 : Rule := ⟨a1 colP 0, [a1 fstP 1, a2 rowP 0 1, a1 lstP 0]⟩

/-- `Rᵢ(g, g)`: the gate `g` has kind `i`. -/
def kindA (i : ℕ) : Atom := a2 (posP i) 0 0
/-- `left(g, l)`. -/
def leftA : Atom := a2 (posP 6) 0 1
/-- `right(g, r)`. -/
def rightA : Atom := a2 (posP 7) 0 2

def gr1 : Rule := ⟨a1 tP 0, [kindA 0]⟩
def gr2 : Rule := ⟨a1 fP 0, [kindA 1]⟩
def gr3 : Rule := ⟨a1 tP 0, [kindA 2, leftA, rightA, a1 tP 1, a1 tP 2]⟩
def gr4 : Rule := ⟨a1 fP 0, [kindA 2, leftA, a1 fP 1]⟩
def gr5 : Rule := ⟨a1 fP 0, [kindA 2, rightA, a1 fP 2]⟩
def gr6 : Rule := ⟨a1 tP 0, [kindA 3, leftA, a1 tP 1]⟩
def gr7 : Rule := ⟨a1 tP 0, [kindA 3, rightA, a1 tP 2]⟩
def gr8 : Rule := ⟨a1 fP 0, [kindA 3, leftA, rightA, a1 fP 1, a1 fP 2]⟩
def gr9 : Rule := ⟨a1 tP 0, [kindA 4, leftA, a1 fP 1]⟩
def gr10 : Rule := ⟨a1 fP 0, [kindA 4, leftA, a1 tP 1]⟩
def goalRule : Rule := ⟨⟨goalP, []⟩, [kindA 5, a1 tP 0, a1 fstP 1, a1 colP 1]⟩

def chainRules : List Rule :=
  (List.range 8).flatMap (fun i => [hPosRule i, hNegRule i]) ++ [allRule, row1, row2, col1, col2]

def gateRules : List Rule := [gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10]

def rulesL : List Rule := chainRules ++ gateRules ++ [goalRule]

/-- The program `Σ⋆`. -/
def prog : Program := rulesL.toFinset

instance : DecidablePred Rule.WellFormed := fun r => by
  unfold Rule.WellFormed Atom.WellFormed; infer_instance

theorem rulesL_wf : ∀ r ∈ rulesL, r.WellFormed := by decide

theorem prog_wf : ∀ r ∈ prog, r.WellFormed := fun r hr => rulesL_wf r (List.mem_toFinset.mp hr)

theorem goal_idb : goalP ∈ idb prog := ⟨goalRule, List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_singleton_self _)), rfl⟩

/-- The fixed part of the hard problem, for the class `c`. -/
abbrev qStar (c : Case) : Param := ⟨c, prog, goalP, prog_wf, goal_idb⟩

theorem mem_prog {r : Rule} : r ∈ prog ↔ r ∈ rulesL := List.mem_toFinset

theorem head_name : ∀ r ∈ rulesL, 20 ≤ r.head.pred.name := by decide

theorem not_mem_idb {p : Pred} (hp : p.name < 20) : p ∉ idb prog := by
  rintro ⟨r, hr, rfl⟩
  have := head_name r (mem_prog.mp hr)
  omega

theorem mem_chain {r : Rule} (h : r ∈ chainRules) : r ∈ prog :=
  mem_prog.mpr (List.mem_append_left _ (List.mem_append_left _ h))

theorem hPos_mem {i : ℕ} (hi : i < 8) : hPosRule i ∈ prog :=
  mem_chain (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩))

theorem hNeg_mem {i : ℕ} (hi : i < 8) : hNegRule i ∈ prog :=
  mem_chain (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩))

theorem edb_of_body {p : Pred} (hp : p.name < 20) {r : Rule} (hr : r ∈ prog) {a : Atom}
    (ha : a ∈ r.body) (hap : a.pred = p) : p ∈ Spec.edbF prog :=
  Spec.mem_edbF.mpr ⟨⟨r, hr, Or.inr ⟨a, ha, hap⟩⟩, not_mem_idb hp⟩

theorem posP_mem {i : ℕ} (hi : i < 8) : posP i ∈ Spec.edbF prog :=
  edb_of_body (by simp; omega) (hPos_mem hi) (List.mem_singleton_self _) rfl

theorem negP_mem {i : ℕ} (hi : i < 8) : negP i ∈ Spec.edbF prog :=
  edb_of_body (by simp; omega) (hNeg_mem hi) (List.mem_singleton_self _) rfl

theorem nxP_mem : nxP ∈ Spec.edbF prog :=
  edb_of_body (by simp) (mem_chain (by simp [chainRules])) (r := row1)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl

theorem fstP_mem : fstP ∈ Spec.edbF prog :=
  edb_of_body (by simp) (mem_chain (by simp [chainRules])) (r := col1)
    (List.mem_cons_self ..) rfl

theorem lstP_mem : lstP ∈ Spec.edbF prog :=
  edb_of_body (by simp) (mem_chain (by simp [chainRules])) (r := row2)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl

end WhyMin.Hard
