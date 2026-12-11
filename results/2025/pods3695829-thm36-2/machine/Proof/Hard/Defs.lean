import Problem
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.Prenex

/-!
# The hardness reduction: definitions

A fixed Datalog query `Hard.query` and a reduction `Hard.red` from `TQBFCNF` (true quantified
Boolean formulas `∃ x₁ ∀ y₁ ⋯ ∃ xₙ ∀ yₙ ψ` with `ψ` in CNF) to `WhyMultiplicity_NR[Hard.query]`.

Quantifier positions `k = 0, …, 2n - 1` (even: existential, odd: universal), plus a dummy
existential position `2n`, are the constants `qc k = 2k + 2`. The check chain walks through the
literals of the clauses, each clause followed by an end marker, and finally a `fin` marker;
chain position `t` is the constant `cc t = 2t + 3`. The bits are the constants `0` and `1`.

Predicates: `Q = 0` (unary), `A = 1`, `K = 2` (binary), `ExV = 3`, `UnV = 4` (ternary),
`Next = 5`, `Last = 6` (4-ary), `Lit = 7` (7-ary), `End = 8` (4-ary), `Fin = 9` (ternary).
-/

namespace Hard

open Problem Cslib.Logic.PL

/-! ### The program -/

-- variables: y = 0, z = 1, o = 2, x = 3, p = 4, q = 5, t = 6, u = 7
def litAtom : RAtom := ⟨7, [4, 3, 5, 6, 7, 1, 2]⟩

def r1 : Rule := ⟨⟨0, [0]⟩, [⟨3, [0, 1, 2]⟩, ⟨1, [0, 1]⟩]⟩
def r2 : Rule := ⟨⟨0, [0]⟩, [⟨3, [0, 1, 2]⟩, ⟨1, [0, 2]⟩]⟩
def r3 : Rule := ⟨⟨0, [0]⟩, [⟨4, [0, 1, 2]⟩, ⟨1, [0, 1]⟩, ⟨1, [0, 2]⟩]⟩
def r4 : Rule := ⟨⟨1, [3, 1]⟩, [⟨5, [3, 0, 1, 2]⟩, ⟨0, [0]⟩]⟩
def r5 : Rule := ⟨⟨1, [3, 2]⟩, [⟨5, [3, 0, 1, 2]⟩, ⟨0, [0]⟩]⟩
def r6 : Rule := ⟨⟨1, [3, 1]⟩, [⟨6, [3, 4, 1, 2]⟩, ⟨2, [4, 1]⟩]⟩
def r7 : Rule := ⟨⟨1, [3, 2]⟩, [⟨6, [3, 4, 1, 2]⟩, ⟨2, [4, 1]⟩]⟩
def r8 : Rule := ⟨⟨1, [3, 6]⟩, [litAtom]⟩
def r9 : Rule := ⟨⟨1, [3, 7]⟩, [litAtom]⟩
def r10 : Rule := ⟨⟨2, [4, 1]⟩, [litAtom, ⟨1, [3, 6]⟩, ⟨2, [5, 2]⟩]⟩
def r11 : Rule := ⟨⟨2, [4, 2]⟩, [litAtom, ⟨1, [3, 6]⟩, ⟨2, [5, 2]⟩]⟩
def r12 : Rule := ⟨⟨2, [4, 1]⟩, [litAtom, ⟨1, [3, 7]⟩, ⟨2, [5, 1]⟩]⟩
def r13 : Rule := ⟨⟨2, [4, 2]⟩, [litAtom, ⟨1, [3, 7]⟩, ⟨2, [5, 2]⟩]⟩
def r14 : Rule := ⟨⟨2, [4, 2]⟩, [⟨8, [4, 5, 1, 2]⟩, ⟨2, [5, 1]⟩]⟩
def r15 : Rule := ⟨⟨2, [4, 1]⟩, [⟨9, [4, 1, 2]⟩]⟩

def rules : List Rule := [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15]

def prog : Finset Rule := rules.toFinset

theorem mem_prog {σ : Rule} : σ ∈ prog ↔ σ ∈ rules := List.mem_toFinset

def query : Param where
  program := prog
  answer := 0
  body_nonempty := by
    intro σ hσ; rw [mem_prog] at hσ
    simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [r1, r2,
      r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15]
  safe := by
    intro σ hσ; rw [mem_prog] at hσ
    simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  arity_consistent := by
    intro σ hσ τ hτ; rw [mem_prog] at hσ hτ
    revert σ τ
    decide
  answer_idb := ⟨r1, mem_prog.2 (by simp [rules]), rfl⟩

/-! ### Constants and facts -/

def qc (k : ℕ) : ℕ := 2 * k + 2
def cc (t : ℕ) : ℕ := 2 * t + 3
def bitc (b : Bool) : ℕ := if b then 1 else 0

def fQ (c : ℕ) : Fact := ⟨0, [c]⟩
def fA (c b : ℕ) : Fact := ⟨1, [c, b]⟩
def fK (c b : ℕ) : Fact := ⟨2, [c, b]⟩
def fEx (c : ℕ) : Fact := ⟨3, [c, 0, 1]⟩
def fUn (c : ℕ) : Fact := ⟨4, [c, 0, 1]⟩
def fNx (c d : ℕ) : Fact := ⟨5, [c, d, 0, 1]⟩
def fLs (c p : ℕ) : Fact := ⟨6, [c, p, 0, 1]⟩
def fLt (p x q t u : ℕ) : Fact := ⟨7, [p, x, q, t, u, 0, 1]⟩
def fEn (e q : ℕ) : Fact := ⟨8, [e, q, 0, 1]⟩
def fFn (f : ℕ) : Fact := ⟨9, [f, 0, 1]⟩

/-! ### The reduction -/

/-- The quantified variables, in order (`QBF.roundVars`). -/
def qs (ps : List (ℕ × ℕ)) : List ℕ := QBF.roundVars ps

/-- The last position of a list holding `v`. -/
def lastIdx : List ℕ → ℕ → Option ℕ
  | [], _ => none
  | w :: l, v =>
    match lastIdx l v with
    | some k => some (k + 1)
    | none => if w = v then some 0 else none

/-- The items of the check chain: each literal, and an end marker (`none`) after each clause. -/
def items (ψ : CNF ℕ) : List (Option (Literal ℕ)) := ψ.flatMap fun c => c.map some ++ [none]

/-- The pair of a chain item at position `t`. -/
def chainPair (ps : List (ℕ × ℕ)) (it : Option (Literal ℕ) × ℕ) : Option (Fact × ℕ) :=
  match it.1 with
  | some l => (lastIdx (qs ps) l.1).map fun k =>
      (fLt (cc it.2) (qc k) (cc (it.2 + 1)) (bitc !l.2) (bitc l.2), 2 ^ (ps.length + 1))
  | none => some (fEn (cc it.2) (cc (it.2 + 1)), 2 ^ ps.length)

def qPair (k : ℕ) : Fact × ℕ :=
  (if k % 2 = 0 then fEx (qc k) else fUn (qc k), 2 ^ (k / 2))

def nPair (k : ℕ) : Fact × ℕ := (fNx (qc k) (qc (k + 1)), 2 ^ ((k + 1) / 2))

/-- The facts of the database with their multiplicities. -/
def pairs (x : List (ℕ × ℕ) × CNF ℕ) : List (Fact × ℕ) :=
  (List.range (2 * x.1.length + 1)).map qPair ++ (List.range (2 * x.1.length)).map nPair ++
    [(fLs (qc (2 * x.1.length)) (cc 0), 2 ^ x.1.length)] ++
    (items x.2).zipIdx.filterMap (chainPair x.1) ++
    [(fFn (cc (items x.2).length), 2 ^ x.1.length)]

/-- **The reduction.** -/
def red (x : List (ℕ × ℕ) × CNF ℕ) : Instance :=
  ⟨((pairs x).map Prod.fst).toFinset, [qc 0], (pairs x).toFinset⟩

end Hard
