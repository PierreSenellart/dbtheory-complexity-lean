import Proof.Mem.Ker3
import Proof.Mem.Conc
import DescriptiveComplexity.SecondOrderMerge

/-!
# The three second-order blocks
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Mem

open FirstOrder Language Structure DescriptiveComplexity Spec

/-! ### Relation builders -/

section RelB

variable {L : FirstOrder.Language.{0, 0}}

def rf1 (r : L.Relations 1) : Fm1 L := fun a => r.formula ![var a]
def rf2 (r : L.Relations 2) : Fm2 L := fun a b => r.formula ![var a, var b]
def rf3 (r : L.Relations 3) : Fm3 L := fun a b c => r.formula ![var a, var b, var c]
def rf4 (r : L.Relations 4) : Fm4 L := fun a b c d => r.formula ![var a, var b, var c, var d]
def rf5 (r : L.Relations 5) : Fm5 L := fun a b c d e => r.formula ![var a, var b, var c, var d, var e]
def rf6 (r : L.Relations 6) : Fm6 L :=
  fun a b c d e g => r.formula ![var a, var b, var c, var d, var e, var g]

variable {A : Type} [L.Structure A]

theorem re_rf1 (r : L.Relations 1) : Re1 (A := A) (@rf1 L r) fun a => RelMap r ![a] := by
  intro γ v a
  simp only [rf1, Formula.realize_rel]
  exact Iff.of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))

theorem re_rf2 (r : L.Relations 2) : Re2 (A := A) (@rf2 L r) fun a b => RelMap r ![a, b] := by
  intro γ v a b
  simp only [rf2, Formula.realize_rel]
  exact Iff.of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))

theorem re_rf3 (r : L.Relations 3) : Re3 (A := A) (@rf3 L r) fun a b c => RelMap r ![a, b, c] := by
  intro γ v a b c
  simp only [rf3, Formula.realize_rel]
  exact Iff.of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))

theorem re_rf4 (r : L.Relations 4) : Re4 (A := A) (@rf4 L r) fun a b c d => RelMap r ![a, b, c, d] := by
  intro γ v a b c d
  simp only [rf4, Formula.realize_rel]
  exact Iff.of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))

theorem re_rf5 (r : L.Relations 5) : Re5 (A := A) (@rf5 L r) fun a b c d e => RelMap r ![a, b, c, d, e] := by
  intro γ v a b c d e
  simp only [rf5, Formula.realize_rel]
  exact Iff.of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))

theorem re_rf6 (r : L.Relations 6) :
    Re6 (A := A) (@rf6 L r) fun a b c d e g => RelMap r ![a, b, c, d, e, g] := by
  intro γ v a b c d e g
  simp only [rf6, Formula.realize_rel]
  exact Iff.of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))

end RelB

/-! ### The blocks -/

inductive I1 | M | TM | AM | c1 | c2 | rs | hp | hcq | h1 | h2
  deriving DecidableEq

instance : Fintype I1 := ⟨[.M, .TM, .AM, .c1, .c2, .rs, .hp, .hcq, .h1, .h2].toFinset, fun x => by cases x <;> simp⟩

def I1.ar : I1 → ℕ
  | .c1 => 1
  | .c2 => 1
  | .hp => 3
  | _ => 2

inductive I2 | e1 | e2 | hn | At | Tm | VE | Ans | Rho | Hp | Hc
  deriving DecidableEq

instance : Fintype I2 := ⟨[.e1, .e2, .hn, .At, .Tm, .VE, .Ans, .Rho, .Hp, .Hc].toFinset, fun x => by cases x <;> simp⟩

def I2.ar : I2 → ℕ
  | .hn => 3
  | .Tm => 3
  | .VE => 6
  | .Ans => 4
  | .Rho => 4
  | .Hp => 5
  | .Hc => 4
  | _ => 2

inductive I3 | Hn | N | f00 | f01 | f10 | f11
  deriving DecidableEq

instance : Fintype I3 := ⟨[.Hn, .N, .f00, .f01, .f10, .f11].toFinset, fun x => by cases x <;> simp⟩

def I3.ar : I3 → ℕ
  | .Hn => 5
  | .N => 6
  | .f01 => 3
  | .f11 => 3
  | _ => 2

def B1 : SOBlock := { ι := I1, arity := I1.ar }
def B2 : SOBlock := { ι := I2, arity := I2.ar }
def B3 : SOBlock := { ι := I3, arity := I3.ar }

def Bs : List SOBlock := [B1, B2, B3]

/-- The language of the kernel. -/
abbrev Lk : FirstOrder.Language.{0, 0} := Spec.L.sum (mergeBlocks Bs).lang

def sy1 (i : I1) : Lk.Relations (I1.ar i) := Sum.inr ⟨Sum.inl i, rfl⟩
def sy2 (i : I2) : Lk.Relations (I2.ar i) := Sum.inr ⟨Sum.inr (Sum.inl i), rfl⟩
def sy3 (i : I3) : Lk.Relations (I3.ar i) := Sum.inr ⟨Sum.inr (Sum.inr (Sum.inl i)), rfl⟩

/-! ### The builders of the relation variables -/

noncomputable def r1B : R1B Lk where
  c1 := rf1 (sy1 .c1)
  c2 := rf1 (sy1 .c2)
  rs := rf2 (sy1 .rs)
  hp := rf3 (sy1 .hp)
  hcq := rf2 (sy1 .hcq)
  h1 := rf2 (sy1 .h1)
  h2 := rf2 (sy1 .h2)

noncomputable def r2B : R2B Lk where
  e1 := rf2 (sy2 .e1)
  e2 := rf2 (sy2 .e2)
  hn := rf3 (sy2 .hn)
  rep := ⟨rf2 (sy2 .At), rf3 (sy2 .Tm), rf6 (sy2 .VE), rf4 (sy2 .Ans)⟩
  Rho := rf4 (sy2 .Rho)
  Hp := rf5 (sy2 .Hp)
  Hc := rf4 (sy2 .Hc)

noncomputable def r3B : R3B Lk where
  Hn := rf5 (sy3 .Hn)
  N := rf6 (sy3 .N)
  f00 := rf2 (sy3 .f00)
  f01 := rf3 (sy3 .f01)
  f10 := rf2 (sy3 .f10)
  f11 := rf3 (sy3 .f11)

/-! ### The records read off a structure -/

section Records

variable (A : Type) [Lk.Structure A]

def r1Of : R1 A where
  c1 a := RelMap (sy1 .c1 : Lk.Relations 1) ![a]
  c2 a := RelMap (sy1 .c2 : Lk.Relations 1) ![a]
  rs a b := RelMap (sy1 .rs : Lk.Relations 2) ![a, b]
  hp a b c := RelMap (sy1 .hp : Lk.Relations 3) ![a, b, c]
  hcq a b := RelMap (sy1 .hcq : Lk.Relations 2) ![a, b]
  h1 a b := RelMap (sy1 .h1 : Lk.Relations 2) ![a, b]
  h2 a b := RelMap (sy1 .h2 : Lk.Relations 2) ![a, b]

def certOf : Cert A where
  M a b := RelMap (sy1 .M : Lk.Relations 2) ![a, b]
  TM a b := RelMap (sy1 .TM : Lk.Relations 2) ![a, b]
  AM a b := RelMap (sy1 .AM : Lk.Relations 2) ![a, b]

def r2Of : R2 A where
  e1 a b := RelMap (sy2 .e1 : Lk.Relations 2) ![a, b]
  e2 a b := RelMap (sy2 .e2 : Lk.Relations 2) ![a, b]
  hn a b c := RelMap (sy2 .hn : Lk.Relations 3) ![a, b, c]
  rep := ⟨fun a b => RelMap (sy2 .At : Lk.Relations 2) ![a, b],
    fun a b c => RelMap (sy2 .Tm : Lk.Relations 3) ![a, b, c],
    fun o o' => RelMap (sy2 .VE : Lk.Relations 6) ![o.1, o.2.1, o.2.2, o'.1, o'.2.1, o'.2.2],
    fun t o => RelMap (sy2 .Ans : Lk.Relations 4) ![t, o.1, o.2.1, o.2.2]⟩
  Rho o w := RelMap (sy2 .Rho : Lk.Relations 4) ![o.1, o.2.1, o.2.2, w]
  Hp e o w := RelMap (sy2 .Hp : Lk.Relations 5) ![e, o.1, o.2.1, o.2.2, w]
  Hc o w := RelMap (sy2 .Hc : Lk.Relations 4) ![o.1, o.2.1, o.2.2, w]

def r3Of : Intf.R3' A where
  Hn e o w := RelMap (sy3 .Hn : Lk.Relations 5) ![e, o.1, o.2.1, o.2.2, w]
  N o o' := RelMap (sy3 .N : Lk.Relations 6) ![o.1, o.2.1, o.2.2, o'.1, o'.2.1, o'.2.2]
  F := ⟨fun a b => RelMap (sy3 .f00 : Lk.Relations 2) ![a, b],
    fun a b c => RelMap (sy3 .f01 : Lk.Relations 3) ![a, b, c],
    fun a b => RelMap (sy3 .f10 : Lk.Relations 2) ![a, b],
    fun a b c => RelMap (sy3 .f11 : Lk.Relations 3) ![a, b, c]⟩

theorem r1B_real : r1B.Realizes (r1Of A) :=
  ⟨re_rf1 _, re_rf1 _, re_rf2 _, re_rf3 _, re_rf2 _, re_rf2 _, re_rf2 _⟩

theorem r2B_real : r2B.Realizes (r2Of A) :=
  ⟨re_rf2 _, re_rf2 _, re_rf3 _, ⟨re_rf2 _, re_rf3 _, re_rf6 _, re_rf4 _⟩, re_rf4 _, re_rf5 _,
    re_rf4 _⟩

theorem r3B_real : r3B.Realizes (r3Of A) :=
  ⟨re_rf5 _, re_rf6 _, re_rf2 _, re_rf3 _, re_rf2 _, re_rf3 _⟩

end Records

/-! ### Assignments -/

section Assign

variable {A : Type}

def asg (ρ1 : B1.Assignment A) (ρ2 : B2.Assignment A) (ρ3 : B3.Assignment A) :
    (mergeBlocks Bs).Assignment A :=
  consAssign (M := mergeBlocks [B2, B3]) ρ1
    (consAssign (M := mergeBlocks [B3]) ρ2 (consAssign (M := mergeBlocks []) ρ3 (nilAssign A)))

/-- The structure of the kernel, for assignments of the blocks. -/
@[reducible] def strK [inst : Spec.L.Structure A] (μ : (mergeBlocks Bs).Assignment A) :
    Lk.Structure A :=
  @sumStructure _ _ A inst ((mergeBlocks Bs).structure μ)

def r1A (ρ : B1.Assignment A) : R1 A where
  c1 a := ρ .c1 ![a]
  c2 a := ρ .c2 ![a]
  rs a b := ρ .rs ![a, b]
  hp a b c := ρ .hp ![a, b, c]
  hcq a b := ρ .hcq ![a, b]
  h1 a b := ρ .h1 ![a, b]
  h2 a b := ρ .h2 ![a, b]

def certA (ρ : B1.Assignment A) : Cert A where
  M a b := ρ .M ![a, b]
  TM a b := ρ .TM ![a, b]
  AM a b := ρ .AM ![a, b]

def r2A (ρ : B2.Assignment A) : R2 A where
  e1 a b := ρ .e1 ![a, b]
  e2 a b := ρ .e2 ![a, b]
  hn a b c := ρ .hn ![a, b, c]
  rep := ⟨fun a b => ρ .At ![a, b], fun a b c => ρ .Tm ![a, b, c],
    fun o o' => ρ .VE ![o.1, o.2.1, o.2.2, o'.1, o'.2.1, o'.2.2],
    fun t o => ρ .Ans ![t, o.1, o.2.1, o.2.2]⟩
  Rho o w := ρ .Rho ![o.1, o.2.1, o.2.2, w]
  Hp e o w := ρ .Hp ![e, o.1, o.2.1, o.2.2, w]
  Hc o w := ρ .Hc ![o.1, o.2.1, o.2.2, w]

def r3A (ρ : B3.Assignment A) : Intf.R3' A where
  Hn e o w := ρ .Hn ![e, o.1, o.2.1, o.2.2, w]
  N o o' := ρ .N ![o.1, o.2.1, o.2.2, o'.1, o'.2.1, o'.2.2]
  F := ⟨fun a b => ρ .f00 ![a, b], fun a b c => ρ .f01 ![a, b, c], fun a b => ρ .f10 ![a, b],
    fun a b c => ρ .f11 ![a, b, c]⟩

variable [Spec.L.Structure A] (ρ1 : B1.Assignment A) (ρ2 : B2.Assignment A)
  (ρ3 : B3.Assignment A)

theorem r1Of_asg : @r1Of A (strK (asg ρ1 ρ2 ρ3)) = r1A ρ1 := rfl
theorem certOf_asg : @certOf A (strK (asg ρ1 ρ2 ρ3)) = certA ρ1 := rfl
theorem r2Of_asg : @r2Of A (strK (asg ρ1 ρ2 ρ3)) = r2A ρ2 := rfl
theorem r3Of_asg : @r3Of A (strK (asg ρ1 ρ2 ρ3)) = r3A ρ3 := rfl

end Assign

/-! ### Encoding records as assignments -/

section Enc

variable {A : Type}

def enc1 (r : R1 A) (C : Cert A) : B1.Assignment A
  | .M => fun (v : Fin 2 → A) => C.M (v 0) (v 1)
  | .TM => fun (v : Fin 2 → A) => C.TM (v 0) (v 1)
  | .AM => fun (v : Fin 2 → A) => C.AM (v 0) (v 1)
  | .c1 => fun (v : Fin 1 → A) => r.c1 (v 0)
  | .c2 => fun (v : Fin 1 → A) => r.c2 (v 0)
  | .rs => fun (v : Fin 2 → A) => r.rs (v 0) (v 1)
  | .hp => fun (v : Fin 3 → A) => r.hp (v 0) (v 1) (v 2)
  | .hcq => fun (v : Fin 2 → A) => r.hcq (v 0) (v 1)
  | .h1 => fun (v : Fin 2 → A) => r.h1 (v 0) (v 1)
  | .h2 => fun (v : Fin 2 → A) => r.h2 (v 0) (v 1)

def enc2 (r : R2 A) : B2.Assignment A
  | .e1 => fun (v : Fin 2 → A) => r.e1 (v 0) (v 1)
  | .e2 => fun (v : Fin 2 → A) => r.e2 (v 0) (v 1)
  | .hn => fun (v : Fin 3 → A) => r.hn (v 0) (v 1) (v 2)
  | .At => fun (v : Fin 2 → A) => r.rep.At (v 0) (v 1)
  | .Tm => fun (v : Fin 3 → A) => r.rep.Tm (v 0) (v 1) (v 2)
  | .VE => fun (v : Fin 6 → A) => r.rep.VE (v 0, v 1, v 2) (v 3, v 4, v 5)
  | .Ans => fun (v : Fin 4 → A) => r.rep.Ans (v 0) (v 1, v 2, v 3)
  | .Rho => fun (v : Fin 4 → A) => r.Rho (v 0, v 1, v 2) (v 3)
  | .Hp => fun (v : Fin 5 → A) => r.Hp (v 0) (v 1, v 2, v 3) (v 4)
  | .Hc => fun (v : Fin 4 → A) => r.Hc (v 0, v 1, v 2) (v 3)

def enc3 (r : Intf.R3' A) : B3.Assignment A
  | .Hn => fun (v : Fin 5 → A) => r.Hn (v 0) (v 1, v 2, v 3) (v 4)
  | .N => fun (v : Fin 6 → A) => r.N (v 0, v 1, v 2) (v 3, v 4, v 5)
  | .f00 => fun (v : Fin 2 → A) => r.F.f00 (v 0) (v 1)
  | .f01 => fun (v : Fin 3 → A) => r.F.f01 (v 0) (v 1) (v 2)
  | .f10 => fun (v : Fin 2 → A) => r.F.f10 (v 0) (v 1)
  | .f11 => fun (v : Fin 3 → A) => r.F.f11 (v 0) (v 1) (v 2)

theorem r1A_enc1 (r : R1 A) (C : Cert A) : r1A (enc1 r C) = r := by cases r; rfl
theorem certA_enc1 (r : R1 A) (C : Cert A) : certA (enc1 r C) = C := by cases C; rfl
theorem r2A_enc2 (r : R2 A) : r2A (enc2 r) = r := by
  obtain ⟨e1, e2, hn, ⟨At, Tm, VE, Ans⟩, Rho, Hp, Hc⟩ := r; rfl
theorem r3A_enc3 (r : Intf.R3' A) : r3A (enc3 r) = r := by
  obtain ⟨Hn, N, ⟨f00, f01, f10, f11⟩⟩ := r; rfl

end Enc

end Mem
