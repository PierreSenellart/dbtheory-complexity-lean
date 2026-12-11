import Proof.Iso
import DescriptiveComplexity.OrderWalk
import Mathlib.ModelTheory.Graph

/-!
# The interpretation drawing the word of the program of a graph

The word of the program is laid out in six families of blocks, in this order:
0. the digits of `q` (one block);
1. the two rules of each vertex `a` (one block per vertex);
2. the two rules of each edge `(a, b)` (one block per edge);
3. the head of the rule of `q` and its atom `z(t)` (one block);
4. the atom `s_a(t)` of the body of the rule of `q`, for each vertex `a`;
5. the atom `p_ab(t)` of the body of the rule of `q`, for each edge `(a, b)`.

A block has parameters `(a, b)` (`b = a` for a vertex, both the minimum for the single
blocks) and is described by a template, a list of segments: a segment is a fixed letter,
or a run of digits `1`, one per element `w < a` (or `w < b`). The positions of the word
are the triples `(a, b, w)` tagged by a family and a segment.
-/

namespace Red

open FirstOrder Language Structure DescriptiveComplexity
open Spec (Letter)

/-- The ordered vocabulary of graphs. -/
abbrev SL : Language := Language.graph.sum Language.order

/-- A segment of a template. -/
inductive Seg where
  /-- A fixed letter. -/
  | lit (ℓ : Letter)
  /-- One digit `1` per element below the first (`false`) or second (`true`) parameter. -/
  | run (c : Bool)
  deriving DecidableEq

/-- The letter of the positions of a segment. -/
def segLetter : Seg → Letter
  | .lit ℓ => ℓ
  | .run _ => .one

/-- The digits of `q = 1`. -/
def numQ : List Seg := [.lit .one]
/-- The digits of `z = 2`. -/
def numZ : List Seg := [.lit .one, .lit .zero]
/-- The digits of `x_a`. -/
def numX (c : Bool) : List Seg := [.lit .one, .lit .one, .lit .zero, .run c]
/-- The digits of `s_a`. -/
def numS : List Seg := [.lit .one, .lit .zero, .lit .zero, .run false]
/-- The digits of `p_ab`. -/
def numP : List Seg := [.lit .one, .lit .one, .lit .one, .run false, .lit .zero, .run true]

/-- The template of an atom `n(t)`. -/
def atomT (n : List Seg) : List Seg := .lit .atom :: (n ++ [.lit .var, .lit .zero])

/-- The template of a rule `h(t) ← b(t)`. -/
def ruleT (h b : List Seg) : List Seg := .lit .rule :: (atomT h ++ atomT b)

/-- The templates of the six families. -/
def tmpl : ℕ → List Seg
  | 0 => numQ
  | 1 => ruleT numS (numX false) ++ ruleT numS numZ
  | 2 => ruleT numP (numX false) ++ ruleT numP (numX true)
  | 3 => .lit .rule :: (atomT numQ ++ atomT numZ)
  | 4 => atomT numS
  | _ => atomT numP

theorem tmpl_length (m : ℕ) : (tmpl m).length ≤ 40 := by
  rcases m with _ | _ | _ | _ | _ | m
  all_goals first
    | decide
    | (show (atomT numP).length ≤ 40; decide)

/-- The tags: a family and a segment. -/
abbrev Tag := Fin 6 × Fin 40

variable {α : Type}

/-- `x = y`, as a formula. -/
noncomputable def eqF (x y : α) : SL.Formula α := Term.equal (Term.var x) (Term.var y)

/-- The adjacency symbol, in the ordered vocabulary. -/
abbrev adjS : SL.Relations 2 := Sum.inl Language.adj

/-- `x – y` is an edge, as a formula. -/
noncomputable def adjF (x y : α) : SL.Formula α :=
  Relations.formula₂ adjS (Term.var x) (Term.var y)

/-- The parameters of the blocks of a family. -/
noncomputable def phiF (m : ℕ) (x y : α) : SL.Formula α :=
  match m with
  | 0 | 3 => minF x ⊓ eqF y x
  | 1 | 4 => eqF y x
  | _ => ∼(eqF x y) ⊓ adjF x y

/-- The third coordinate of the positions of a segment. -/
noncomputable def segF (sg : Seg) (x0 x1 x2 : α) : SL.Formula α :=
  match sg with
  | .lit _ => eqF x2 x0
  | .run c => ltF x2 (if c then x1 else x0)

/-- The domain formula of a tag. -/
noncomputable def domF (t : Tag) : SL.Formula (Fin 3) :=
  match (tmpl t.1.1)[t.2.1]? with
  | none => ⊥
  | some sg => phiF t.1.1 0 1 ⊓ segF sg 0 1 2

/-- The lexicographic comparison of the parameters, the segments and the third
coordinates. -/
noncomputable def lexF (j j' : ℕ) : SL.Formula (Fin 2 × Fin 3) :=
  ltF (0, 0) (1, 0) ⊔ (eqF (0, 0) (1, 0) ⊓ (ltF (0, 1) (1, 1) ⊔ (eqF (0, 1) (1, 1) ⊓
    (if j < j' then ⊤ else if j = j' then ltF (0, 2) (1, 2) else ⊥))))

/-- The order of the positions. -/
noncomputable def ltTagF (t t' : Tag) : SL.Formula (Fin 2 × Fin 3) :=
  if t.1.1 < t'.1.1 then ⊤ else if t.1.1 = t'.1.1 then lexF t.2.1 t'.2.1 else ⊥

/-- The letters of the positions. -/
noncomputable def letF (ℓ : Letter) (t : Tag) : SL.Formula (Fin 1 × Fin 3) :=
  if ((tmpl t.1.1)[t.2.1]?).map segLetter = some ℓ then ⊤ else ⊥

/-- The interpretation. -/
noncomputable def interp : RelFOInterpretation SL Spec.L Tag 3 where
  relFormula {n} (R : Spec.Rel n) :=
    match n, R with
    | _, .lt => fun t => ltTagF (t 0) (t 1)
    | _, .letter ℓ => fun t => letF ℓ (t 0)
  domFormula := domF

section Semantics

variable {A : Type} [Language.graph.Structure A] [LinearOrder A]

/-- The parameters of the blocks of a family, semantically. -/
def Phi (m : ℕ) (a b : A) : Prop :=
  match m with
  | 0 | 3 => (∀ c, a ≤ c) ∧ b = a
  | 1 | 4 => b = a
  | _ => a ≠ b ∧ RelMap Language.adj ![a, b]

/-- The third coordinate of the positions of a segment, semantically. -/
def SegP (sg : Seg) (a b w : A) : Prop :=
  match sg with
  | .lit _ => w = a
  | .run c => w < (if c then b else a)

theorem realize_eqF (x y : α) (v : α → A) : (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF]

theorem realize_adjF (x y : α) (v : α → A) :
    (adjF x y).Realize v ↔ RelMap Language.adj ![v x, v y] := by
  unfold adjF
  rw [Formula.realize_rel₂]
  simp only [Term.realize_var]
  exact DescriptiveComplexity.relMap_sumInl (L := Language.graph) Language.adj _

theorem realize_phiF (m : ℕ) (x y : α) (v : α → A) :
    (phiF m x y).Realize v ↔ Phi m (v x) (v y) := by
  match m with
  | 0 | 3 => simp [phiF, Phi, realize_eqF]
  | 1 | 4 => simp [phiF, Phi, realize_eqF]
  | 2 | _ + 5 => simp [phiF, Phi, realize_eqF, realize_adjF]

theorem realize_segF (sg : Seg) (x0 x1 x2 : α) (v : α → A) :
    (segF sg x0 x1 x2).Realize v ↔ SegP sg (v x0) (v x1) (v x2) := by
  cases sg with
  | lit ℓ => simp [segF, SegP, realize_eqF]
  | run c => cases c <;> simp [segF, SegP]

theorem realize_domF (t : Tag) (w : Fin 3 → A) :
    (domF t).Realize w ↔ ∃ sg, (tmpl t.1.1)[t.2.1]? = some sg ∧ Phi t.1.1 (w 0) (w 1) ∧
      SegP sg (w 0) (w 1) (w 2) := by
  unfold domF
  split
  · next h => simp [h]
  · next sg h => simp [h, realize_phiF, realize_segF]

/-- The lexicographic order of the keys of positions. -/
def LexLt (m : ℕ) (a b : A) (j : ℕ) (w : A) (m' : ℕ) (a' b' : A) (j' : ℕ) (w' : A) : Prop :=
  m < m' ∨ m = m' ∧ (a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ (j < j' ∨ j = j' ∧ w < w')))

theorem realize_ltTagF (t t' : Tag) (v : Fin 2 × Fin 3 → A) :
    (ltTagF t t').Realize v ↔
      LexLt t.1.1 (v (0, 0)) (v (0, 1)) t.2.1 (v (0, 2)) t'.1.1 (v (1, 0)) (v (1, 1)) t'.2.1
        (v (1, 2)) := by
  unfold ltTagF LexLt
  by_cases h1 : t.1.1 < t'.1.1
  · simp [h1]
  · by_cases h2 : t.1.1 = t'.1.1
    · simp only [h2, lt_irrefl, ite_false, ite_true, false_or, true_and, lexF]
      by_cases h3 : t.2.1 < t'.2.1
      · simp [h3, realize_eqF]
      · by_cases h4 : t.2.1 = t'.2.1
        · simp [h4, realize_eqF]
        · simp [h3, h4, realize_eqF]
    · simp [h1, h2]

theorem realize_letF (ℓ : Letter) (t : Tag) (v : Fin 1 × Fin 3 → A) :
    (letF ℓ t).Realize v ↔ ((tmpl t.1.1)[t.2.1]?).map segLetter = some ℓ := by
  unfold letF
  split <;> simp_all

end Semantics

end Red
