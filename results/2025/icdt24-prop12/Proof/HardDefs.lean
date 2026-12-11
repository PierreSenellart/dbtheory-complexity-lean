import Proof.Basic
import DescriptiveComplexity.OrderWalk
import DescriptiveComplexity.Problems.ThreeColorability
import DescriptiveComplexity.Relativized

/-!
# The reduction from 3-colorability: the interpretation

A graph `G` becomes the instance:

* the body `σ`: a root with one child per edge `(a, b)` (in lexicographic order), the
  gadget `g(a, b)`, whose children are `Z₁(a,b) x_a x_b Z₂(a,b)` (interval variables
  `Z₁(a,b)`, `Z₂(a,b)` used once, node variables `x_a`, `x_b`);
* the head `σ⋆`: a single node;
* the source `t`: a root with one child per edge, `e(a,b)`, whose children are seven leaves
  coloured `c₀ c₁ c₂ c₀ c₂ c₁ c₀` (every ordered pair of distinct colours occurs as two
  consecutive leaves);
* the target `t⋆`: a single node.

All other labels are `0`. Names and colours are written one-hot on bit positions.
-/

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

namespace PF.Hard

/-- Tags of the interpretation. -/
inductive HT
  | bR | bG | bZ1 | bX1 | bX2 | bZ2 | hR | sR | sE | sL (k : Fin 7) | tR | pC (k : Fin 3)
  | pV | pZ1 | pZ2
  deriving DecidableEq, Fintype

/-- Rank of a tag in the order. -/
def idx : HT → ℕ
  | .bR => 0 | .bG => 1 | .bZ1 => 2 | .bX1 => 3 | .bX2 => 4 | .bZ2 => 5 | .hR => 6 | .sR => 7
  | .sE => 8 | .sL k => 9 + k | .tR => 16 | .pC k => 17 + k | .pV => 20 | .pZ1 => 21 | .pZ2 => 22

/-- Sort of a tag. -/
def srtT : HT → Srt
  | .bR | .bG | .bZ1 | .bX1 | .bX2 | .bZ2 => .body
  | .hR => .head
  | .sR | .sE | .sL _ => .src
  | .tR => .tgt
  | .pC _ | .pV | .pZ1 | .pZ2 => .pos

/-- Label kind of a tag. -/
def kndT : HT → Option Knd
  | .bR | .bG | .hR => some .sym
  | .bX1 | .bX2 => some .nvar
  | .bZ1 | .bZ2 => some .ivar
  | _ => none

/-- Domain of a tag: `0` the pair (min, min), `1` the edges, `2` the diagonal. -/
def domT : HT → ℕ
  | .bR | .hR | .sR | .tR | .pC _ => 0
  | .pV => 2
  | _ => 1

/-- The colour sequence of the source gadget. -/
def col : Fin 7 → Fin 3 := ![0, 1, 2, 0, 2, 1, 0]

/-- Child relation between tags: `1` always, `2` on equal tuples. -/
def chK : HT → HT → ℕ
  | .bR, .bG => 1
  | .bG, .bZ1 | .bG, .bX1 | .bG, .bX2 | .bG, .bZ2 => 2
  | .sR, .sE => 1
  | .sE, .sL _ => 2
  | _, _ => 0

/-- Bit relation between tags: `1` first coordinates equal, `2` second coordinate of the
node equal to the first of the position, `3` equal tuples, `4` always. -/
def bitK : HT → HT → ℕ
  | .bX1, .pV => 1
  | .bX2, .pV => 2
  | .bZ1, .pZ1 => 3
  | .bZ2, .pZ2 => 3
  | .sL k, .pC j => if col k = j then 4 else 0
  | _, _ => 0

/-- The ordered graph language. -/
abbrev GO : Language := Language.graph.sum Language.order

/-- The adjacency symbol of the ordered graph language. -/
abbrev oAdj : GO.Relations 2 := Sum.inl adj

section Formulas

variable {α : Type}

/-- Equality of two variables. -/
noncomputable def eqF (a b : α) : GO.Formula α := (Term.var a).equal (Term.var b)

/-- Adjacency of two variables. -/
noncomputable def adjF (a b : α) : GO.Formula α :=
  Relations.formula₂ oAdj (Term.var a) (Term.var b)

/-- Equal tuples. -/
noncomputable def sameF : GO.Formula (Fin 2 × Fin 2) := eqF (0, 0) (1, 0) ⊓ eqF (0, 1) (1, 1)

/-- Lexicographic order of tuples. -/
noncomputable def lexF : GO.Formula (Fin 2 × Fin 2) :=
  ltF (0, 0) (1, 0) ⊔ (eqF (0, 0) (1, 0) ⊓ ltF (0, 1) (1, 1))

/-- The domain formula. -/
noncomputable def domF (t : HT) : GO.Formula (Fin 2) :=
  if domT t = 0 then minF 0 ⊓ minF 1 else if domT t = 1 then adjF 0 1 else eqF 0 1

/-- A unary relation decided by the tag. -/
noncomputable def tagF (b : Prop) [Decidable b] : GO.Formula (Fin 1 × Fin 2) := if b then ⊤ else ⊥

/-- The child formula. -/
noncomputable def childF (s t : HT) : GO.Formula (Fin 2 × Fin 2) :=
  if chK s t = 1 then ⊤ else if chK s t = 2 then sameF else ⊥

/-- The bit formula. -/
noncomputable def bitF (s t : HT) : GO.Formula (Fin 2 × Fin 2) :=
  if bitK s t = 1 then eqF (0, 0) (1, 0) else if bitK s t = 2 then eqF (0, 1) (1, 0)
  else if bitK s t = 3 then sameF else if bitK s t = 4 then ⊤ else ⊥

/-- The order formula. -/
noncomputable def ltTF (s t : HT) : GO.Formula (Fin 2 × Fin 2) :=
  if idx s < idx t then ⊤ else if s = t then lexF else ⊥

end Formulas

/-- The interpretation. -/
noncomputable def interp : RelFOInterpretation GO L HT 2 where
  relFormula {n} R :=
    match n, R with
    | _, .lt => fun ts => ltTF (ts 0) (ts 1)
    | _, .body => fun ts => tagF (srtT (ts 0) = .body)
    | _, .head => fun ts => tagF (srtT (ts 0) = .head)
    | _, .src => fun ts => tagF (srtT (ts 0) = .src)
    | _, .tgt => fun ts => tagF (srtT (ts 0) = .tgt)
    | _, .pos => fun ts => tagF (srtT (ts 0) = .pos)
    | _, .sym => fun ts => tagF (kndT (ts 0) = some .sym)
    | _, .nvar => fun ts => tagF (kndT (ts 0) = some .nvar)
    | _, .tvar => fun ts => tagF (kndT (ts 0) = some .tvar)
    | _, .ivar => fun ts => tagF (kndT (ts 0) = some .ivar)
    | _, .child => fun ts => childF (ts 0) (ts 1)
    | _, .bit => fun ts => bitF (ts 0) (ts 1)
  domFormula := domF

section Sem

variable {A : Type} [Language.graph.Structure A] [LinearOrder A]

/-- Adjacency. -/
def Adj (a b : A) : Prop := RelMap adj ![a, b]

/-- The domain, semantically. -/
def DomP (t : HT) (w : Fin 2 → A) : Prop :=
  if domT t = 0 then (∀ a, w 0 ≤ a) ∧ (∀ a, w 1 ≤ a) else if domT t = 1 then Adj (w 0) (w 1)
  else w 0 = w 1

/-- Lexicographic order on pairs. -/
def LexP (a b : Fin 2 → A) : Prop := a 0 < b 0 ∨ (a 0 = b 0 ∧ a 1 < b 1)

/-- The child relation, semantically. -/
def ChP (s t : HT) (a b : Fin 2 → A) : Prop :=
  if chK s t = 1 then True else if chK s t = 2 then a = b else False

/-- The bit relation, semantically. -/
def BitP (s t : HT) (a b : Fin 2 → A) : Prop :=
  if bitK s t = 1 then a 0 = b 0 else if bitK s t = 2 then a 1 = b 0
  else if bitK s t = 3 then a = b else if bitK s t = 4 then True else False

/-- The output universe. -/
abbrev O (A : Type) [Language.graph.Structure A] [LinearOrder A] : Type := interp.MapRel A

omit [Language.graph.Structure A] [LinearOrder A] in
theorem fin2_ext {a b : Fin 2 → A} : a = b ↔ a 0 = b 0 ∧ a 1 = b 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; funext j; fin_cases j <;> assumption

theorem dom_iff (t : HT) (w : Fin 2 → A) : (domF t).Realize w ↔ DomP t w := by
  unfold domF DomP
  split_ifs
  · simp
  · unfold adjF Adj; rw [Formula.realize_rel₂]; simp only [Term.realize_var]; rfl
  · simp [eqF]

theorem mem_O (x : O A) : DomP x.1.1 x.1.2 := (dom_iff _ _).mp x.2

theorem lt_O (x y : O A) : RelMap tpLt ![x, y] ↔
    idx x.1.1 < idx y.1.1 ∨ (x.1.1 = y.1.1 ∧ LexP x.1.2 y.1.2) := by
  rw [RelFOInterpretation.relMap_mapRel]
  change (ltTF x.1.1 y.1.1).Realize _ ↔ _
  unfold ltTF
  split_ifs with h1 h2
  · simp [h1]
  · simp only [lexF, Formula.realize_sup, Formula.realize_inf, realize_ltF, eqF,
      Formula.realize_equal, Term.realize_var, LexP]
    simp [h1, h2]
  · simp [h1, h2]

theorem tag_iff (b : Prop) [Decidable b] (v : Fin 1 × Fin 2 → A) :
    (tagF b).Realize v ↔ b := by
  unfold tagF; split_ifs with h <;> simp [h]

theorem rel1_O (r : L.Relations 1) (x : O A) :
    RelMap r ![x] ↔ (interp.relFormula r ![x.1.1]).Realize (fun p => x.1.2 p.2) := by
  rw [RelFOInterpretation.relMap_mapRel]
  have h1 : (fun i => (![x] i).1.1) = ![x.1.1] := by funext i; fin_cases i; rfl
  rw [h1]
  apply Iff.of_eq; congr 1; funext p; rcases p with ⟨i, j⟩; fin_cases i; rfl

theorem body_O (x : O A) : RelMap tpBody ![x] ↔ srtT x.1.1 = .body := by
  rw [rel1_O]; exact tag_iff _ _
theorem head_O (x : O A) : RelMap tpHead ![x] ↔ srtT x.1.1 = .head := by
  rw [rel1_O]; exact tag_iff _ _
theorem src_O (x : O A) : RelMap tpSrc ![x] ↔ srtT x.1.1 = .src := by
  rw [rel1_O]; exact tag_iff _ _
theorem tgt_O (x : O A) : RelMap tpTgt ![x] ↔ srtT x.1.1 = .tgt := by
  rw [rel1_O]; exact tag_iff _ _
theorem pos_O (x : O A) : RelMap tpPos ![x] ↔ srtT x.1.1 = .pos := by
  rw [rel1_O]; exact tag_iff _ _
theorem sym_O (x : O A) : RelMap tpSym ![x] ↔ kndT x.1.1 = some .sym := by
  rw [rel1_O]; exact tag_iff _ _
theorem nvar_O (x : O A) : RelMap tpNvar ![x] ↔ kndT x.1.1 = some .nvar := by
  rw [rel1_O]; exact tag_iff _ _
theorem tvar_O (x : O A) : RelMap tpTvar ![x] ↔ kndT x.1.1 = some .tvar := by
  rw [rel1_O]; exact tag_iff _ _
theorem ivar_O (x : O A) : RelMap tpIvar ![x] ↔ kndT x.1.1 = some .ivar := by
  rw [rel1_O]; exact tag_iff _ _

theorem child_O (x y : O A) : RelMap tpChild ![x, y] ↔ ChP x.1.1 y.1.1 x.1.2 y.1.2 := by
  rw [RelFOInterpretation.relMap_mapRel]
  change (childF x.1.1 y.1.1).Realize _ ↔ _
  unfold childF ChP
  split_ifs <;> simp [sameF, eqF, fin2_ext]

theorem bit_O (x y : O A) : RelMap tpBit ![x, y] ↔ BitP x.1.1 y.1.1 x.1.2 y.1.2 := by
  rw [RelFOInterpretation.relMap_mapRel]
  change (bitF x.1.1 y.1.1).Realize _ ↔ _
  unfold bitF BitP
  split_ifs <;> simp [sameF, eqF, fin2_ext]

end Sem

end PF.Hard
