import Proof.Words

/-!
# The layout of the word produced by the reduction

The word built from a digraph `A` (with a linear order) is described by a key
`(s, a₀, a₁, r, a₂) ∈ Fin 15 × A × A × Fin 8 × A`, ordered lexicographically: `s` is one of 15
segments of the word, `a₀ a₁` select a block inside the segment, `r` one of at most 8 cells of
the block and `a₂` a position inside the cell (a binary digit, or the minimum for one-letter
cells).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Proof

open Spec Problem

/-- How the block coordinates `a₀ a₁` of a segment range. -/
inductive Pin
  | arc
  | both
  | first

/-- A binary digit at position `a₂`, as a function of `a₀ a₁ a₂`. -/
inductive Dig
  | eq0
  | eq1
  | succ0
  | isMin
  | const (b : Bool)

/-- A cell of a block: a single letter, or a number written with one digit per element. -/
inductive Cell
  | pt (t : Tok)
  | dg (d : Dig)

open Tok Cell Dig Pin

/-- The cells of the threshold section. -/
def thCells : Case → List Cell
  | .elemW => [pt b0, pt e1, dg (const true), pt e1, pt b1, pt e1, pt e2, pt e3]
  | _ => [pt e3]

/-- The unary threshold, one block per element. -/
def uCells : Case → List Cell
  | .elem => [pt Tok.u]
  | .qd => [pt Tok.u, pt Tok.u]
  | .elemW => []

/-- The unary threshold, one more letter. -/
def uLast : Case → List Cell
  | .qd => [pt Tok.u]
  | _ => []

/-- The 15 segments of the word. -/
def layoutList (c : Case) : List (Pin × List Cell) :=
  [(arc, [pt b0, pt e1, dg eq0, pt e1, dg eq1, pt e1, pt e2]),
   (both, [pt b1, pt e1, dg isMin, pt e1, pt e2]),
   (first, [pt b1, pt b0, pt e1, dg eq0, pt e1, pt e2]),
   (both, [pt e3]),
   (first, [dg eq0, pt e1]),
   (both, [pt e2, pt e3]),
   (both, [pt b1, pt e1, dg isMin, pt e1, pt e2]),
   (first, [pt b0, pt e1, dg eq0, pt e1, dg succ0, pt e1, pt e2]),
   (both, [pt b1, pt e1, dg (const false), pt e1, pt e2]),
   (first, [pt b1, pt b0, pt e1, dg eq0, pt e1, pt e2]),
   (both, [pt e3]),
   (both, [pt e3]),
   (both, thCells c),
   (first, uCells c),
   (both, uLast c)]

theorem length_layoutList (c : Case) : (layoutList c).length = 15 := rfl

/-- The segment `s`. -/
def layout (c : Case) (s : Fin 15) : Pin × List Cell := (layoutList c)[s.1]

theorem length_cells_le (c : Case) (s : Fin 15) : (layout c s).2.length ≤ 8 := by
  cases c <;> fin_cases s <;> decide

section Semantics

variable {A : Type} [LinearOrder A] [Fintype A] [Nonempty A] (R : A → A → Prop)

/-- The least element. -/
noncomputable def bot (A : Type) [LinearOrder A] [Fintype A] [Nonempty A] : A :=
  (Finset.univ : Finset A).min' Finset.univ_nonempty

theorem bot_le (a : A) : bot A ≤ a := Finset.min'_le _ _ (Finset.mem_univ a)

/-- `b` is the successor of `a`. -/
def IsSucc (a b : A) : Prop := a < b ∧ ∀ z, ¬(a < z ∧ z < b)

variable {R}

/-- The value of a digit. -/
def DigHolds : Dig → A → A → A → Prop
  | eq0, a0, _, a2 => a2 = a0
  | eq1, _, a1, a2 => a2 = a1
  | succ0, a0, _, a2 => IsSucc a0 a2
  | isMin, _, _, a2 => a2 = bot A
  | const b, _, _, _ => b = true

variable (R)

/-- The blocks present in a segment. -/
def PinHolds : Pin → A → A → Prop
  | arc, a0, a1 => R a0 a1
  | both, a0, a1 => a0 = bot A ∧ a1 = bot A
  | first, _, a1 => a1 = bot A

open Classical in
/-- The letter at position `a₂` of a cell, if any. -/
noncomputable def cellOut (cl : Cell) (a0 a1 a2 : A) : Option Tok :=
  match cl with
  | pt t => if a2 = bot A then some t else none
  | dg d => some (if DigHolds d a0 a1 a2 then b1 else b0)

open Classical in
/-- The letter at a key, if the key is a position of the word. -/
noncomputable def Gc (c : Case) (s : Fin 15) (a0 a1 : A) (r : Fin 8) (a2 : A) : Option Tok :=
  if PinHolds R (layout c s).1 a0 a1 then
    ((layout c s).2[r.1]?).bind fun cl => cellOut cl a0 a1 a2
  else none

/-- The keys. -/
abbrev Key (A : Type) := Fin 15 ×ₗ A ×ₗ A ×ₗ Fin 8 ×ₗ A

/-- The key of its components. -/
def mkKey (s : Fin 15) (a0 a1 : A) (r : Fin 8) (a2 : A) : Key A :=
  toLex (s, toLex (a0, toLex (a1, toLex (r, a2))))

/-- The letter at a key. -/
noncomputable def G (c : Case) (x : Key A) : Option Tok :=
  Gc R c (ofLex x).1 (ofLex (ofLex x).2).1 (ofLex (ofLex (ofLex x).2).2).1
    (ofLex (ofLex (ofLex (ofLex x).2).2).2).1 (ofLex (ofLex (ofLex (ofLex x).2).2).2).2

theorem G_mkKey (c : Case) (s : Fin 15) (a0 a1 : A) (r : Fin 8) (a2 : A) :
    G R c (mkKey s a0 a1 r a2) = Gc R c s a0 a1 r a2 := rfl

/-- The increasing enumeration of `A`. -/
noncomputable def enum (A : Type) [LinearOrder A] [Fintype A] : Fin (Fintype.card A) ≃o A :=
  monoEquivOfFin A rfl

/-- The elements of `A`, in increasing order. -/
noncomputable def As (A : Type) [LinearOrder A] [Fintype A] : List A := List.ofFn (enum A)

theorem mem_As (a : A) : a ∈ As A := by
  rw [As, List.mem_ofFn]
  exact ⟨(enum A).symm a, by simp⟩

theorem pairwise_As : (As A).Pairwise (· < ·) := by
  rw [As, List.pairwise_ofFn]
  intro i j h
  exact (enum A).strictMono h

theorem nodup_As : (As A).Nodup := (pairwise_As (A := A)).imp ne_of_lt

/-- All the keys, in increasing order. -/
noncomputable def Lk (A : Type) [LinearOrder A] [Fintype A] : List (Key A) :=
  lexList (List.finRange 15) (lexList (As A) (lexList (As A) (lexList (List.finRange 8) (As A))))

theorem pairwise_finRange (k : ℕ) : (List.finRange k).Pairwise (· < ·) := by
  rw [List.finRange_eq_pmap_range, List.pairwise_pmap]
  exact (List.pairwise_lt_range).imp fun h _ _ => h

theorem pairwise_Lk : (Lk A).Pairwise (· < ·) :=
  pairwise_lexList (pairwise_finRange 15) (pairwise_lexList pairwise_As
    (pairwise_lexList pairwise_As (pairwise_lexList (pairwise_finRange 8) pairwise_As)))

theorem mem_Lk (x : Key A) : x ∈ Lk A :=
  mem_lexList (List.mem_finRange) (mem_lexList mem_As (mem_lexList mem_As
    (mem_lexList List.mem_finRange mem_As))) x

/-- The word. -/
noncomputable def W (c : Case) : List Tok := (Lk A).filterMap (G R c)

end Semantics

end Proof
