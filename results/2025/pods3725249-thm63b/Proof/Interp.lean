import Spec
import DescriptiveComplexity.Problems.Hamilton.CountingHardness
import DescriptiveComplexity.OrderWalk
import DescriptiveComplexity.Counting.Relativized

namespace ProofHam

open FirstOrder Language Structure DescriptiveComplexity

/-- Tags of the interpretation. -/
inductive T : Type
  | i0 | iv | at | fc | un
  deriving DecidableEq

instance : Finite T := by
  let enc : T → Fin 5 := fun t => match t with
    | .i0 => 0 | .iv => 1 | .at => 2 | .fc => 3 | .un => 4
  refine Finite.of_injective enc fun u v h => ?_
  cases u <;> cases v <;> simp_all [enc]

abbrev SL : Language := Language.digraph.sum Language.order

section F
variable {α : Type}
def eqF (x y : α) : SL.Formula α := Term.equal (Term.var x) (Term.var y)
abbrev arcSym : (Language.digraph.sum Language.order).Relations 2 := Sum.inl dgArc
def arcF (x y : α) : SL.Formula α :=
  Relations.formula₂ arcSym (Term.var x) (Term.var y)
end F

noncomputable def domF : T → SL.Formula (Fin 2)
  | .i0 => eqF 0 1 ⊓ minF 0
  | .iv => eqF 0 1
  | .at => eqF 0 1
  | .fc => arcF 0 1
  | .un => eqF 0 1

noncomputable def ltRel : T → T → SL.Formula (Fin 2 × Fin 2)
  | .i0, .iv => ⊤
  | .iv, .iv => ltF (0, 0) (1, 0)
  | _, _ => ⊥

noncomputable def argRel : T → T → SL.Formula (Fin 2 × Fin 2)
  | .at, .i0 => ⊤
  | .at, .iv => minF (1, 0)
  | .fc, .i0 => ⊤
  | .fc, .iv => minF (1, 0)
  | _, _ => ⊥

noncomputable def varRel : T → T → SL.Formula (Fin 2 × Fin 2)
  | .at, .i0 => ⊤
  | .at, .iv => minF (1, 0)
  | _, _ => ⊥

noncomputable def argBitRel : T → T → T → SL.Formula (Fin 3 × Fin 2)
  | .at, .i0, .i0 => minF (0, 0)
  | .at, .i0, .iv => succF (2, 0) (0, 0)
  | .at, .iv, .iv => minF (1, 0) ⊓ eqF (0, 0) (2, 0)
  | .fc, .i0, .iv => eqF (0, 0) (2, 0)
  | .fc, .iv, .iv => minF (1, 0) ⊓ eqF (0, 1) (2, 0)
  | _, _, _ => ⊥

def isIdx : T → Bool
  | .i0 => true
  | .iv => true
  | _ => false

def boolF {α : Type} (b : Bool) : SL.Formula α := if b then ⊤ else ⊥

noncomputable def interp : RelFOInterpretation SL Spec.L T 2 where
  relFormula {n} R :=
    match n, R with
    | _, .idx => fun t => boolF (isIdx (t 0))
    | _, .atom => fun t => boolF (t 0 == .at)
    | _, .fact => fun t => boolF (t 0 == .fc)
    | _, .unit => fun t => boolF (t 0 == .un)
    | _, .lt => fun t => ltRel (t 0) (t 1)
    | _, .relBit => fun _ => ⊥
    | _, .arg => fun t => argRel (t 0) (t 1)
    | _, .var => fun t => varRel (t 0) (t 1)
    | _, .argBit => fun t => argBitRel (t 0) (t 1) (t 2)
  domFormula := domF

end ProofHam
