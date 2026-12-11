import Proof.Common
import DescriptiveComplexity.OrderWalk
import DescriptiveComplexity.Problems.CliqueFamily

/-!
# The reduction from Clique: the interpretation

From a marked graph `(V, Adj, K)` (with a linear order, used only to name single
elements), the interpretation builds the instance `(q₁, q₂, n)` with

* `q₂()` over the variables `V`: for every ordered pair `(u, v)` of distinct vertices,
  the atom `S(u, v)` and the atom `E(u, v)` if `u`, `v` are adjacent both ways, `N(u, v)`
  otherwise;
* `q₁()` over the variables `K`: for every ordered pair `(u, v)` of distinct marked
  vertices, the atoms `E(u, v)` and `S(u, v)`;
* `n` the number of `bound` elements: two for every ordered pair of distinct vertices
  that are not both marked, so that `n = |e_{q₂}| - |e_{q₁}|`.

This is the reduction of the paper (from subgraph isomorphism, overlaying the graphs
with a clique so that both queries are cores), specialized to cliques, with the
non-edges written explicitly so that the bound `|e_{q₂}| - |e_{q₁}|` is the size of a
first-order definable set.
-/

namespace Proof.Hard

open FirstOrder Language Structure DescriptiveComplexity Spec

/-- The input language: marked graphs with a linear order. -/
abbrev Lin : Language := Language.markedGraph.sum Language.order

/-- Adjacency, over the ordered expansion. -/
abbrev hAdj : Lin.Relations 2 := Sum.inl mgAdj
/-- Marks, over the ordered expansion. -/
abbrev hMarked : Lin.Relations 1 := Sum.inl mgMarked

/-- The tags of the interpretation. -/
inductive HT
  | pos0 | pos1 | var | rE | rN | rS | a1E | a1S | a2X | a2S | b1 | b2
  deriving DecidableEq

instance : Fintype HT :=
  ⟨{.pos0, .pos1, .var, .rE, .rN, .rS, .a1E, .a1S, .a2X, .a2S, .b1, .b2},
    fun t => by cases t <;> decide⟩

instance : Nonempty HT := ⟨.var⟩

/-- Atom tags. -/
def HT.isAtom : HT → Bool
  | .a1E | .a1S | .a2X | .a2S => true
  | _ => false

/-- Relation-symbol tags. -/
def HT.isRel : HT → Bool
  | .rE | .rN | .rS => true
  | _ => false

/-- Position tags. -/
def HT.isPos : HT → Bool
  | .pos0 | .pos1 => true
  | _ => false

section Formulas

variable {n : ℕ}

/-- Both coordinates of the `i`-th argument are the minimum. -/
noncomputable def canonF (i : Fin n) : Lin.Formula (Fin n × Fin 2) :=
  minF (i, 0) ⊓ minF (i, 1)

/-- The `i`-th argument is diagonal. -/
noncomputable def diagF (i : Fin n) : Lin.Formula (Fin n × Fin 2) :=
  Term.equal (Term.var (i, 0)) (Term.var (i, 1))

/-- Both coordinates of the `i`-th argument are marked. -/
noncomputable def kkF (i : Fin n) : Lin.Formula (Fin n × Fin 2) :=
  Relations.formula₁ hMarked (Term.var (i, 0)) ⊓ Relations.formula₁ hMarked (Term.var (i, 1))

/-- The two coordinates of the `i`-th argument are adjacent both ways. -/
noncomputable def adjF (i : Fin n) : Lin.Formula (Fin n × Fin 2) :=
  Relations.formula₂ hAdj (Term.var (i, 0)) (Term.var (i, 1)) ⊓
    Relations.formula₂ hAdj (Term.var (i, 1)) (Term.var (i, 0))

/-- Equality of two coordinates. -/
noncomputable def eqF (x y : Fin n × Fin 2) : Lin.Formula (Fin n × Fin 2) :=
  Term.equal (Term.var x) (Term.var y)

end Formulas

/-- The interpretation of `(q₁, q₂, n)` in a marked graph. -/
noncomputable def interp : FOInterpretation Lin L HT 2 where
  relFormula {n} R :=
    match n, R with
    | _, .isVar => fun t => if t 0 = .var then diagF 0 else ⊥
    | _, .isRel => fun t => if (t 0).isRel then canonF 0 else ⊥
    | _, .isPos => fun t => if (t 0).isPos then canonF 0 else ⊥
    | _, .lt => fun t => if t 0 = .pos0 ∧ t 1 = .pos1 then canonF 0 ⊓ canonF 1 else ⊥
    | _, .inQ1 => fun t => if t 0 = .a1E ∨ t 0 = .a1S then (diagF 0).not ⊓ kkF 0 else ⊥
    | _, .inQ2 => fun t => if t 0 = .a2X ∨ t 0 = .a2S then (diagF 0).not else ⊥
    | _, .relOf => fun t =>
        canonF 1 ⊓
          (if t 0 = .a2X then
            (if t 1 = .rE then adjF 0 else if t 1 = .rN then (adjF 0).not else ⊥)
          else if (t 0 = .a1E ∧ t 1 = .rE) ∨ ((t 0 = .a1S ∨ t 0 = .a2S) ∧ t 1 = .rS) then ⊤
          else ⊥)
    | _, .arg => fun t =>
        if (t 0).isAtom ∧ t 2 = .var then
          canonF 1 ⊓ diagF 2 ⊓
            (if t 1 = .pos0 then eqF (2, 0) (0, 0)
              else if t 1 = .pos1 then eqF (2, 0) (0, 1) else ⊥)
        else ⊥
    | _, .head1 => fun _ => ⊥
    | _, .head2 => fun _ => ⊥
    | _, .bound => fun t => if t 0 = .b1 ∨ t 0 = .b2 then (diagF 0).not ⊓ (kkF 0).not else ⊥

section Chars

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A]

/-- Both coordinates are minima. -/
def Canon (w : Fin 2 → A) : Prop := (∀ a, w 0 ≤ a) ∧ ∀ a, w 1 ≤ a

/-- Adjacent both ways. -/
def Adj2 (u v : A) : Prop := RelMap mgAdj ![u, v] ∧ RelMap mgAdj ![v, u]

/-- Marked. -/
def Mk (u : A) : Prop := RelMap mgMarked ![u]

local notation "𝕄" => interp.Map A

theorem isVar_iff (t : HT) (w : Fin 2 → A) :
    IsVar (A := 𝕄) (t, w) ↔ t = .var ∧ w 0 = w 1 := by
  change RelMap (M := 𝕄) cqpIsVar ![(t, w)] ↔ _
  rw [FOInterpretation.relMap_map]
  by_cases h : t = .var <;> simp [interp, h, diagF]

theorem isRel_iff (t : HT) (w : Fin 2 → A) :
    IsRel (A := 𝕄) (t, w) ↔ t.isRel ∧ Canon w := by
  change RelMap (M := 𝕄) cqpIsRel ![(t, w)] ↔ _
  rw [FOInterpretation.relMap_map]
  by_cases h : t.isRel <;> simp [interp, h, canonF, Canon]

theorem isPos_iff (t : HT) (w : Fin 2 → A) :
    IsPos (A := 𝕄) (t, w) ↔ t.isPos ∧ Canon w := by
  change RelMap (M := 𝕄) cqpIsPos ![(t, w)] ↔ _
  rw [FOInterpretation.relMap_map]
  by_cases h : t.isPos <;> simp [interp, h, canonF, Canon]

theorem lt_iff (t t' : HT) (w w' : Fin 2 → A) :
    Lt (A := 𝕄) (t, w) (t', w') ↔ t = .pos0 ∧ t' = .pos1 ∧ Canon w ∧ Canon w' := by
  change RelMap (M := 𝕄) cqpLt ![(t, w), (t', w')] ↔ _
  rw [FOInterpretation.relMap_map]
  by_cases h : t = .pos0 ∧ t' = .pos1
  · simp [interp, h, canonF, Canon]
  · simp [interp, h]; tauto

theorem inQ1_iff (t : HT) (w : Fin 2 → A) :
    InQ1 (A := 𝕄) (t, w) ↔ (t = .a1E ∨ t = .a1S) ∧ w 0 ≠ w 1 ∧ Mk (w 0) ∧ Mk (w 1) := by
  change RelMap (M := 𝕄) cqpInQ1 ![(t, w)] ↔ _
  rw [FOInterpretation.relMap_map]
  by_cases h : t = .a1E ∨ t = .a1S
  · simp [interp, h, diagF, kkF, Mk]
  · simp [interp, h]

theorem inQ2_iff (t : HT) (w : Fin 2 → A) :
    InQ2 (A := 𝕄) (t, w) ↔ (t = .a2X ∨ t = .a2S) ∧ w 0 ≠ w 1 := by
  change RelMap (M := 𝕄) cqpInQ2 ![(t, w)] ↔ _
  rw [FOInterpretation.relMap_map]
  by_cases h : t = .a2X ∨ t = .a2S
  · simp [interp, h, diagF]
  · simp [interp, h]

theorem bound_iff (t : HT) (w : Fin 2 → A) :
    Bound (A := 𝕄) (t, w) ↔ (t = .b1 ∨ t = .b2) ∧ w 0 ≠ w 1 ∧ ¬(Mk (w 0) ∧ Mk (w 1)) := by
  change RelMap (M := 𝕄) cqpBound ![(t, w)] ↔ _
  rw [FOInterpretation.relMap_map]
  by_cases h : t = .b1 ∨ t = .b2
  · simp [interp, h, diagF, kkF, Mk]
  · simp [interp, h]

theorem not_head1 (x y : 𝕄) : ¬Head1 x y := by
  change ¬RelMap (M := 𝕄) cqpHead1 ![x, y]
  rw [FOInterpretation.relMap_map]
  simp [interp]

theorem not_head2 (x y : 𝕄) : ¬Head2 x y := by
  change ¬RelMap (M := 𝕄) cqpHead2 ![x, y]
  rw [FOInterpretation.relMap_map]
  simp [interp]

theorem relOf_iff (t t' : HT) (w w' : Fin 2 → A) :
    RelOf (A := 𝕄) (t, w) (t', w') ↔ Canon w' ∧
      ((t = .a2X ∧ t' = .rE ∧ Adj2 (w 0) (w 1)) ∨ (t = .a2X ∧ t' = .rN ∧ ¬Adj2 (w 0) (w 1)) ∨
        (t = .a1E ∧ t' = .rE) ∨ ((t = .a1S ∨ t = .a2S) ∧ t' = .rS)) := by
  change RelMap (M := 𝕄) cqpRelOf ![(t, w), (t', w')] ↔ _
  rw [FOInterpretation.relMap_map]
  by_cases h0 : t = .a2X
  · subst h0
    by_cases h1 : t' = .rE
    · subst h1; simp [interp, adjF, Adj2, canonF, Canon]
    · by_cases h2 : t' = .rN
      · subst h2; simp [interp, adjF, Adj2, canonF, Canon]
      · simp [interp, h1, h2]
  · by_cases h3 : (t = .a1E ∧ t' = .rE) ∨ ((t = .a1S ∨ t = .a2S) ∧ t' = .rS)
    · simp [interp, h0, h3, canonF, Canon]
    · simp [interp, h0, h3]

theorem arg_iff (t0 t1 t2 : HT) (w0 w1 w2 : Fin 2 → A) :
    Arg (A := 𝕄) (t0, w0) (t1, w1) (t2, w2) ↔ t0.isAtom ∧ t2 = .var ∧ Canon w1 ∧
      w2 0 = w2 1 ∧ ((t1 = .pos0 ∧ w2 0 = w0 0) ∨ (t1 = .pos1 ∧ w2 0 = w0 1)) := by
  change RelMap (M := 𝕄) cqpArg ![(t0, w0), (t1, w1), (t2, w2)] ↔ _
  rw [FOInterpretation.relMap_map]
  by_cases h : t0.isAtom ∧ t2 = .var
  · by_cases h1 : t1 = .pos0
    · subst h1; simp [interp, canonF, diagF, eqF, Canon, h, and_assoc]
    · by_cases h2 : t1 = .pos1
      · subst h2; simp [interp, canonF, diagF, eqF, Canon, h, and_assoc]
      · simp [interp, h, h1, h2]
  · simp [interp, h]; tauto

end Chars

end Proof.Hard
