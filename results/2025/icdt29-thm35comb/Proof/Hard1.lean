import Proof.Lay3
import DescriptiveComplexity.Problems.SuccinctReach

/-!
# Hardness, part 1: the FC-Datalog instance of a succinct transition system

For a transition system `A` with `N` elements (ranked along the order), the word is `[0]` and
the program has the relations `Ans` (name `0`, arity `0`), `Reach` (name `1`, arity `N`) and
`C_c` (one per element `c`, arity `N`). Element-indexed names are `ρ + 8 · 2^rank`.
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

attribute [local instance low] Classical.propDecidable

section Inst

variable (A : Type) [Language.transSys.Structure A] [LinearOrder A] [Fintype A]

/-- The elements in increasing order. -/
noncomputable abbrev els : List A := Lay.es A

variable {A}

noncomputable def rk (e : A) : ℕ := (els A).idxOf e

/-- The element-indexed name of role `ρ`. -/
noncomputable def nm (ρ : ℕ) (e : A) : ℕ := ρ + 8 * 2 ^ rk e

def SrcP (c : A) : Prop := RelMap tsSrcCl ![c]
def StepP (c : A) : Prop := RelMap tsStepCl ![c]
def TgtP (c : A) : Prop := RelMap tsTgtCl ![c]
def StateP (x : A) : Prop := RelMap tsStateVar ![x]
def NextP (x y : A) : Prop := RelMap tsNext ![x, y]
def PosP (c x : A) : Prop := RelMap tsPosIn ![c, x]
def NegP (c x : A) : Prop := RelMap tsNegIn ![c, x]

noncomputable def sV (e : A) : ℕ := nm 1 e
noncomputable def tV (e : A) : ℕ := nm 2 e
noncomputable def vV (e : A) : ℕ := nm 3 e
noncomputable def cR (c : A) : ℕ := nm 0 c

variable (A)

noncomputable def clAtoms (P : A → Prop) : List Atom :=
  ((els A).filter fun c => decide (P c)).map fun c => .rel (cR c) ((els A).map vV)

noncomputable def readAtoms : List Atom :=
  ((els A).filter fun x => decide (StateP x)).map fun x => .eq (vV x) [.var (sV x)]

noncomputable def writeAtoms : List Atom :=
  (els A).flatMap fun x =>
    ((els A).filter fun y => decide (StateP x ∧ NextP x y)).map fun y => .eq (vV y) [.var (tV x)]

noncomputable def selfAtoms (f : A → ℕ) : List Atom :=
  (els A).map fun e => .eq (f e) [.var (f e)]

noncomputable def rule1 : Rule :=
  ⟨1, (els A).map sV, clAtoms A SrcP ++ readAtoms A ++ selfAtoms A sV⟩

noncomputable def rule2 : Rule :=
  ⟨1, (els A).map tV, [.rel 1 ((els A).map sV)] ++ clAtoms A StepP ++ readAtoms A ++
    writeAtoms A ++ selfAtoms A tV⟩

noncomputable def rule3 : Rule :=
  ⟨0, [], [.rel 1 ((els A).map sV)] ++ clAtoms A TgtP ++ readAtoms A⟩

noncomputable def litRules (P : A → A → Prop) (α : Pattern) : List Rule :=
  (els A).flatMap fun c => ((els A).filter fun x => decide (P c x)).map fun x =>
    ⟨cR c, (els A).map vV, [.eq (vV x) α] ++ selfAtoms A vV⟩

/-- The program. -/
noncomputable def prog : Program where
  univ := 0
  relations := [(0, 0), (1, (els A).length)] ++ (els A).map fun c => (cR c, (els A).length)
  ans := 0
  rules := [rule1 A, rule2 A, rule3 A] ++ litRules A PosP [.term 0] ++ litRules A NegP []

/-- The instance. -/
noncomputable def inst : Instance := ⟨prog A, [0]⟩

end Inst

end FCD
