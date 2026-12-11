import Proof.HForm
import Proof.HProgram
import DescriptiveComplexity.Relativized

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSectionVars false

namespace Hard

inductive HTag where
  | s | z | o | e | var | cl | ocP | ocN | posB | posU
  deriving DecidableEq

instance : Fintype HTag :=
  ⟨{.s, .z, .o, .e, .var, .cl, .ocP, .ocN, .posB, .posU}, by intro x; cases x <;> simp⟩

instance : Finite HTag := inferInstance

def ocTag (n : Bool) : HTag := if n then .ocN else .ocP
def bnTag (n : Bool) : HTag := if n then .o else .z

/-- An index into the arguments of predicate `p`. -/
def I (p i : ℕ) (h : i < arity qH p) : Fin (arity qH p) := ⟨i, h⟩

/-- The coordinate variable `j` of argument `i`. -/
abbrev cv {m : ℕ} (i : Fin m) (j : Fin 2) : Fin m × Fin 2 := (i, j)

/-- The start of the clause chain, given by the tag and coordinate of an argument. -/
noncomputable def clStartF {β : Type} (t : HTag) (x : β) : L0.Formula β :=
  if t = .cl then clminF x else if t = .e then noclF else ⊥

noncomputable def dbF : (p : ℕ) → (Fin (arity qH p) → HTag) → L0.Formula (Fin (arity qH p) × Fin 2)
  | 10 => fun t => if t (I 10 0 (by decide)) = .s ∧ t (I 10 1 (by decide)) = .var
      then qfirstF (cv (I 10 1 (by decide)) 0) else ⊥
  | 11 => fun t => if t (I 11 0 (by decide)) = .s
      then novarF ⊓ clStartF (t (I 11 1 (by decide))) (cv (I 11 1 (by decide)) 0) else ⊥
  | 12 => fun t => if t (I 12 0 (by decide)) = .var ∧ t (I 12 1 (by decide)) = .z ∧
        t (I 12 2 (by decide)) = .o
      then varF (cv (I 12 0 (by decide)) 0) ⊓ ∼(allF (cv (I 12 0 (by decide)) 0)) else ⊥
  | 13 => fun t => if t (I 13 0 (by decide)) = .var ∧ t (I 13 1 (by decide)) = .z ∧
        t (I 13 2 (by decide)) = .o
      then varF (cv (I 13 0 (by decide)) 0) ⊓ allF (cv (I 13 0 (by decide)) 0) else ⊥
  | 14 => fun t => if t (I 14 0 (by decide)) = .var ∧ t (I 14 1 (by decide)) = .z ∧
        t (I 14 2 (by decide)) = .o ∧ t (I 14 3 (by decide)) = .var
      then qsuccF (cv (I 14 0 (by decide)) 0) (cv (I 14 3 (by decide)) 0) else ⊥
  | 15 => fun t => if t (I 15 0 (by decide)) = .var ∧ t (I 15 1 (by decide)) = .z ∧
        t (I 15 2 (by decide)) = .o
      then qlastF (cv (I 15 0 (by decide)) 0) ⊓
        clStartF (t (I 15 3 (by decide))) (cv (I 15 3 (by decide)) 0) else ⊥
  | 16 => fun t => if t (I 16 0 (by decide)) = .cl then
        clF (cv (I 16 0 (by decide)) 0) ⊓
          (if t (I 16 1 (by decide)) = .cl then
            clsuccF (cv (I 16 0 (by decide)) 0) (cv (I 16 1 (by decide)) 0)
          else if t (I 16 1 (by decide)) = .e then clmaxF (cv (I 16 0 (by decide)) 0) else ⊥)
      else ⊥
  | 17 => fun t => if t (I 17 0 (by decide)) = .e then ⊤ else ⊥
  | 18 => fun t => if t (I 18 0 (by decide)) = .cl ∧
        (t (I 18 1 (by decide)) = .ocP ∨ t (I 18 1 (by decide)) = .ocN) then
        eqF0 (cv (I 18 0 (by decide)) 0) (cv (I 18 1 (by decide)) 0) ⊓
          ocfirstF (cv (I 18 1 (by decide)) 0) (cv (I 18 1 (by decide)) 1)
            (decide (t (I 18 1 (by decide)) = .ocN))
      else ⊥
  | 19 => fun t =>
      Formula.iSup fun n : Bool => if t (I 19 0 (by decide)) = ocTag n ∧
          t (I 19 1 (by decide)) = .var ∧ t (I 19 2 (by decide)) = bnTag n then
        occF (cv (I 19 0 (by decide)) 0) (cv (I 19 0 (by decide)) 1) n ⊓
          (eqF0 (cv (I 19 1 (by decide)) 0) (cv (I 19 0 (by decide)) 1) ⊓
          (if t (I 19 3 (by decide)) = .cl then
            eqF0 (cv (I 19 3 (by decide)) 0) (cv (I 19 0 (by decide)) 0) ⊓
              ocmaxF (cv (I 19 0 (by decide)) 0) (cv (I 19 0 (by decide)) 1) n
          else Formula.iSup fun n' : Bool => if t (I 19 3 (by decide)) = ocTag n' then
            eqF0 (cv (I 19 3 (by decide)) 0) (cv (I 19 0 (by decide)) 0) ⊓
              ocsuccF (cv (I 19 0 (by decide)) 0) (cv (I 19 0 (by decide)) 1) n
                (cv (I 19 3 (by decide)) 1) n'
            else ⊥))
        else ⊥
  | 20 => fun t =>
      Formula.iSup fun n : Bool => if t (I 20 0 (by decide)) = ocTag n ∧
          t (I 20 1 (by decide)) = .var ∧ t (I 20 2 (by decide)) = bnTag n then
        occF (cv (I 20 0 (by decide)) 0) (cv (I 20 0 (by decide)) 1) n ⊓
          eqF0 (cv (I 20 1 (by decide)) 0) (cv (I 20 0 (by decide)) 1)
        else ⊥
  | 21 => fun t => if t (I 21 0 (by decide)) = .cl then clF (cv (I 21 0 (by decide)) 0) else ⊥
  | _ => fun _ => ⊥

/-- The position carrying the single bit of the multiplicity of a fact of predicate `p`. -/
noncomputable def posTargetF (p : ℕ) {β : Type} (tl : HTag) (x : β) (u : β) : L0.Formula β :=
  if p = 10 ∨ p = 11 then (if tl = .posB then ⊤ else ⊥)
  else if p = 12 ∨ p = 13 then
    (if tl = .posB then noUnivBeforeF x else if tl = .posU then lastUnivBeforeF u x else ⊥)
  else if p = 14 ∨ p = 15 then
    (if tl = .posB then noUnivLeF x else if tl = .posU then lastUnivLeF u x else ⊥)
  else (if tl = .posB then noUnivF else if tl = .posU then lastUnivF u else ⊥)

noncomputable def bitF (p : ℕ) (t : Fin (arity qH p + 1) → HTag) :
    L0.Formula (Fin (arity qH p + 1) × Fin 2) :=
  (dbF p (fun i => t i.castSucc)).relabel (fun ij => (ij.1.castSucc, ij.2)) ⊓
    (if h : 0 < arity qH p then
      posTargetF p (t (Fin.last _)) ((⟨0, by omega⟩ : Fin (arity qH p + 1)), (0 : Fin 2))
        (Fin.last _, 0)
    else posTargetF p (t (Fin.last _)) (Fin.last _, 0) (Fin.last _, 0))

noncomputable def leRelF (t : Fin 2 → HTag) : L0.Formula (Fin 2 × Fin 2) :=
  if t 0 = .posB ∧ (t 1 = .posB ∨ t 1 = .posU) then ⊤
  else if t 0 = .posU ∧ t 1 = .posU then eqF0 (0, 0) (1, 0) ⊔ precF (0, 0) (1, 0)
  else ⊥

noncomputable def hRel : ∀ {n : ℕ}, (L qH).Relations n → (Fin n → HTag) →
    L0.Formula (Fin n × Fin 2)
  | _, .db p, t => dbF p.1 t
  | _, .bag p, t => dbF p.1 t
  | _, .bit p, t => bitF p.1 t
  | _, .ans, t => if t ⟨0, by decide⟩ = .s then ⊤ else ⊥
  | _, .pos, t => if t 0 = .posB ∨ t 0 = .posU then ⊤ else ⊥
  | _, .le, t => leRelF t
  | _, .junk, _ => ∼wfF

noncomputable def hDom : HTag → L0.Formula (Fin 2)
  | .s | .z | .o | .e | .posB => eqF0 0 1 ⊓ minF 0
  | .var | .cl => eqF0 0 1
  | .ocP | .ocN => ⊤
  | .posU => eqF0 0 1 ⊓ univF 0

noncomputable def hInterp : RelFOInterpretation L0 (L qH) HTag 2 where
  relFormula := hRel
  domFormula := hDom

end Hard
