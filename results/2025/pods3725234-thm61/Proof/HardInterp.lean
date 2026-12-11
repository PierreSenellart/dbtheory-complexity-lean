import Proof.HardMath
import DescriptiveComplexity.Problems.Knapsack
import DescriptiveComplexity.Problems.ZeroOneIP.Hardness
import DescriptiveComplexity.Padding
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Relativized

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# The interpretation of the hardness reduction

A binary-weighted instance (Knapsack) is mapped to a counterfactual instance by a
one-dimensional relativized interpretation. The tags are the points (`g`, `h`, `x` and the
extra points `p j`), the coordinates (`itC` and `prC` per item, two thresholds `c0a`, `c0b`,
the small coordinate `c1`) and the bit positions (`k + 2` constant positions `cP u`, two
blocks `b0`, `b1` of one position per input position, and `pad`, `top`). Singleton tags live
on the minimum of the order; the query point exists only when the input order is linear.
-/

namespace CF.Hard

open FirstOrder Language Structure DescriptiveComplexity DescriptiveComplexity.IPRed

/-- The tags of the hardness interpretation. -/
inductive HT (k : ℕ) : Type
  | g | h | x
  | p (j : Fin (k - 1))
  | itC | prC | c0a | c0b | c1
  | cP (u : Fin (k + 2))
  | b0 | b1 | pad | top
  deriving DecidableEq, Fintype

namespace HT

variable {k : ℕ}

/-- Points of `S⁺`. -/
def isPos : HT k → Bool
  | g => true
  | p j => decide (j.val + 1 < (k + 1) / 2)
  | _ => false

/-- Points of `S⁻`. -/
def isNeg : HT k → Bool
  | h => true
  | p j => !decide (j.val + 1 < (k + 1) / 2)
  | _ => false

/-- The query point. -/
def isQ : HT k → Bool
  | x => true
  | _ => false

/-- Points. -/
def isPt : HT k → Bool
  | g | h | x | p _ => true
  | _ => false

/-- Coordinates. -/
def isCoord : HT k → Bool
  | itC | prC | c0a | c0b | c1 => true
  | _ => false

/-- Bit positions. -/
def isBit : HT k → Bool
  | cP _ | b0 | b1 | pad | top => true
  | _ => false

/-- The rank of a bit tag. -/
def bitRk : HT k → ℕ
  | cP u => u.val
  | b0 => k + 2
  | b1 => k + 3
  | pad => k + 4
  | top => k + 5
  | _ => 0

/-- The two blocks. -/
def isBlock : HT k → Bool
  | b0 | b1 => true
  | _ => false

end HT

open HT

section Formulas

variable {k : ℕ} {α : Type}

/-- A Boolean as a formula. -/
def bt (b : Bool) : bwOrd.Formula α := if b then ⊤ else ⊥

/-- The input place-value order is linear, as a formula without free variables. -/
noncomputable def linSent : bwOrd.Formula α :=
  fo% (∀ a, leBwF⟨a, a⟩) ∧ (∀ a b c, leBwF⟨a, b⟩ ∧ leBwF⟨b, c⟩ → leBwF⟨a, c⟩) ∧
    (∀ a b, leBwF⟨a, b⟩ ∧ leBwF⟨b, a⟩ → a ≐ b) ∧ (∀ a b, leBwF⟨a, b⟩ ∨ leBwF⟨b, a⟩)

/-- Domain formulas. -/
noncomputable def domF (k : ℕ) : HT k → bwOrd.Formula (Fin 1)
  | x => minF 0 ⊓ linSent
  | itC | prC => itemF 0
  | b0 | b1 => posnF 0
  | _ => minF 0

/-- The order of the bit positions: by tag rank, then by the input order inside a block. -/
noncomputable def leF (t t' : HT k) : bwOrd.Formula (Fin 2 × Fin 1) :=
  bt (isBit t && isBit t') ⊓
    (if bitRk t < bitRk t' then ⊤
    else if bitRk t' < bitRk t then ⊥
    else if isBlock t then leBwF (0, 0) (1, 0) else ⊤)

/-- The sign relation: only `h` at the paired coordinates is negative. -/
def sgnF : HT k → HT k → bwOrd.Formula (Fin 2 × Fin 1)
  | h, prC => ⊤
  | _, _ => ⊥

/-- The numerator bits of `g`. -/
noncomputable def numG : HT k → HT k → bwOrd.Formula (Fin 3 × Fin 1)
  | itC, b0 => bitF (1, 0) (2, 0)
  | itC, b1 => bitF (1, 0) (2, 0)
  | c0a, b0 => tgtF (2, 0)
  | c0b, b0 => tgtF (2, 0)
  | c0a, top => ⊤
  | c0b, top => ⊤
  | c1, cP u => bt (decide (u.val = k + 1))
  | _, _ => ⊥

/-- The numerator bits of `h`. -/
noncomputable def numH : HT k → HT k → bwOrd.Formula (Fin 3 × Fin 1)
  | itC, b1 => bitF (1, 0) (2, 0)
  | prC, b0 => bitF (1, 0) (2, 0)
  | c0a, top => ⊤
  | c0b, top => ⊤
  | _, _ => ⊥

/-- The numerator bits of `p j`. -/
def numP (j : Fin (k - 1)) : HT k → HT k → bwOrd.Formula (Fin 3 × Fin 1)
  | c1, cP u => bt ((j.val + 1).testBit u.val)
  | _, _ => ⊥

/-- The numerator bits. -/
noncomputable def numF : HT k → HT k → HT k → bwOrd.Formula (Fin 3 × Fin 1)
  | g => numG
  | h => numH
  | p j => numP j
  | _ => fun _ _ => ⊥

/-- The denominator bits: every denominator is `1`. -/
def denF (t₀ t₁ t₂ : HT k) : bwOrd.Formula (Fin 3 × Fin 1) :=
  bt (isPt t₀ && isCoord t₁ && decide (t₂ = cP 0))

/-- The numerator bits of `ℓ`. -/
noncomputable def ellNumF : HT k → bwOrd.Formula (Fin 1 × Fin 1)
  | b0 => tgtF (0, 0)
  | b1 => tgtF (0, 0)
  | cP u => bt (decide (u.val = k))
  | _ => ⊥

/-- The denominator bits of `ℓ`. -/
def ellDenF : HT k → bwOrd.Formula (Fin 1 × Fin 1)
  | cP u => bt (decide (u.val = 0))
  | _ => ⊥

end Formulas

/-- **The interpretation.** -/
noncomputable def hInterp (k : ℕ) : RelFOInterpretation bwOrd Spec.cfLang (HT k) 1 where
  relFormula {n} R :=
    match n, R with
    | _, .pos => fun ts => bt (isPos (ts 0))
    | _, .neg => fun ts => bt (isNeg (ts 0))
    | _, .query => fun ts => bt (isQ (ts 0))
    | _, .coord => fun ts => bt (isCoord (ts 0))
    | _, .bitpos => fun ts => bt (isBit (ts 0))
    | _, .le => fun ts => leF (ts 0) (ts 1)
    | _, .entry => fun ts => bt (isPt (ts 0) && isCoord (ts 1))
    | _, .sgn => fun ts => sgnF (ts 0) (ts 1)
    | _, .numBit => fun ts => numF (ts 0) (ts 1) (ts 2)
    | _, .denBit => fun ts => denF (ts 0) (ts 1) (ts 2)
    | _, .ellSgn => fun _ => ⊥
    | _, .ellNum => fun ts => ellNumF (ts 0)
    | _, .ellDen => fun ts => ellDenF (ts 0)
  domFormula := domF k

/-! ### Reading the interpreted structure -/

section Read

variable {k : ℕ} {A : Type} [Language.binWeights.Structure A] [LinearOrder A]

/-- The interpreted universe. -/
abbrev Out (k : ℕ) (A : Type) [Language.binWeights.Structure A] [LinearOrder A] : Type :=
  (hInterp k).MapRel A

@[simp]
theorem realize_bt {β : Type} {v : β → A} (b : Bool) : (bt b : bwOrd.Formula β).Realize v ↔ b = true := by
  cases b <;> simp [bt]

theorem realize_linSent {β : Type} {v : β → A} :
    (linSent : bwOrd.Formula β).Realize v ↔ IsLinOrd (BWLe (A := A)) := by
  simp [linSent, IsLinOrd, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
  exact fun _ _ _ => ⟨fun h a b c => h a b c, fun h a b c => h a b c⟩

/-- The tag of an element. -/
def tg (o : Out k A) : HT k := o.1.1

/-- The input element carried by an element. -/
def el (o : Out k A) : A := o.1.2 0

theorem dom_iff (o : Out k A) : (domF k (tg o)).Realize (fun _ => el o) := by
  have h := o.2
  have : o.1.2 = fun _ => el o := funext fun j => by rw [Subsingleton.elim j 0]; rfl
  rw [this] at h
  exact h

theorem out_ext {o o' : Out k A} (ht : tg o = tg o') (he : el o = el o') : o = o' := by
  apply Subtype.ext
  apply Prod.ext ht
  funext j
  rw [Subsingleton.elim j 0]
  exact he

theorem cfPos_iff (o : Out k A) : Spec.CFPos o ↔ isPos (tg o) = true := by
  show (bt (isPos (tg o)) : bwOrd.Formula (Fin 1 × Fin 1)).Realize _ ↔ _
  simp

theorem cfNeg_iff (o : Out k A) : Spec.CFNeg o ↔ isNeg (tg o) = true := by
  show (bt (isNeg (tg o)) : bwOrd.Formula (Fin 1 × Fin 1)).Realize _ ↔ _
  simp

theorem cfQuery_iff (o : Out k A) : Spec.CFQuery o ↔ isQ (tg o) = true := by
  show (bt (isQ (tg o)) : bwOrd.Formula (Fin 1 × Fin 1)).Realize _ ↔ _
  simp

theorem cfCoord_iff (o : Out k A) : Spec.CFCoord o ↔ isCoord (tg o) = true := by
  show (bt (isCoord (tg o)) : bwOrd.Formula (Fin 1 × Fin 1)).Realize _ ↔ _
  simp

theorem cfBitpos_iff (o : Out k A) : Spec.CFBitpos o ↔ isBit (tg o) = true := by
  show (bt (isBit (tg o)) : bwOrd.Formula (Fin 1 × Fin 1)).Realize _ ↔ _
  simp

theorem cfEntry_iff (o o' : Out k A) :
    Spec.CFEntry o o' ↔ isPt (tg o) = true ∧ isCoord (tg o') = true := by
  show (bt (isPt (tg o) && isCoord (tg o')) : bwOrd.Formula (Fin 2 × Fin 1)).Realize _ ↔ _
  simp

theorem cfLe_iff (o o' : Out k A) : Spec.CFLe o o' ↔
    (isBit (tg o) = true ∧ isBit (tg o') = true) ∧
      (bitRk (tg o) < bitRk (tg o') ∨
        (¬ bitRk (tg o') < bitRk (tg o) ∧ ¬ bitRk (tg o) < bitRk (tg o') ∧
          (isBlock (tg o) = true → BWLe (el o) (el o')))) := by
  show (leF (tg o) (tg o')).Realize _ ↔ _
  simp only [leF, Formula.realize_inf, realize_bt, Bool.and_eq_true]
  refine and_congr_right fun _ => ?_
  split_ifs with h1 h2 h3
  · simp [h1]
  · simp [h1, h2]
  · simp only [realize_leBwF]
    simp [h1, h2, h3]
    rfl
  · simp [h1, h2, h3]

theorem cfSgn_iff (o o' : Out k A) : Spec.CFSgn o o' ↔ tg o = HT.h ∧ tg o' = HT.prC := by
  show (sgnF (tg o) (tg o')).Realize _ ↔ _
  rcases tg o with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    rcases tg o' with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [sgnF]

theorem cfDenBit_iff (o o' o'' : Out k A) : Spec.CFDenBit o o' o'' ↔
    isPt (tg o) = true ∧ isCoord (tg o') = true ∧ tg o'' = HT.cP 0 := by
  show (denF (tg o) (tg o') (tg o'')).Realize _ ↔ _
  simp [denF, and_assoc]

theorem cfEllDen_iff (o : Out k A) : Spec.CFEllDen o ↔ tg o = HT.cP 0 := by
  show (ellDenF (tg o)).Realize _ ↔ _
  rcases hto : tg o with _ | _ | _ | _ | _ | _ | _ | _ | _ | u | _ | _ | _ | _ <;>
    simp [ellDenF]

theorem cfEllSgn_iff : ¬ Spec.CFEllSgn (Out k A) := by
  intro h
  exact h

end Read

end CF.Hard
