import Proof.Hard.Instance

/-! # The intended model -/

namespace Proof.Hard
open Problem Cslib Cslib.Logic.PL

variable (ps : List (ℕ × ℕ)) (ψ : CNF ℕ)

def σ0 : ℕ → Bool := fun _ => false

/-- The value of the formula on a complete word of the counter. -/
def leaf (w : List Bool) : Bool := CNF.eval (QBF.updates σ0 (vs ps) w.reverse) ψ

def Vf (d : ℕ) (u : List Bool) : Bool := V (qlist ps) (leaf ps ψ) d u

def ww (t : ℤ) : List Bool := wd (NN ps) t

/-- The levels `k … N` of the block of time `t` all end at `t`. -/
def BEp (t : ℤ) (k : ℕ) : Prop := ∀ i < NN ps - k, (ww ps t).getD i false = true

def asgt (t : ℤ) : ℕ → Bool := QBF.updates σ0 (vs ps) (ww ps t).reverse

def MOne (t : ℤ) (args : List ℕ) : Prop :=
  1 ≤ t ∧ ∃ k, 1 ≤ k ∧ k ≤ NN ps ∧ args = [3 * k] ∧ (ww ps t).getD (NN ps - k) false = true
def MZero (t : ℤ) (args : List ℕ) : Prop :=
  1 ≤ t ∧ ∃ k, 1 ≤ k ∧ k ≤ NN ps ∧ args = [3 * k] ∧ (ww ps t).getD (NN ps - k) false = false
def MBE (t : ℤ) (args : List ℕ) : Prop :=
  1 ≤ t ∧ ∃ k, k ≤ NN ps ∧ args = [3 * k] ∧ BEp ps t k
def MNBE (t : ℤ) (args : List ℕ) : Prop :=
  1 ≤ t ∧ ∃ k, k ≤ NN ps ∧ args = [3 * k] ∧ ¬ BEp ps t k
def MSat (t : ℤ) (args : List ℕ) : Prop :=
  1 ≤ t ∧ ∃ i < ψ.length, args = [3 * (i + 1) + 1] ∧ Clause.eval (asgt ps t) (ψ.getD i []) = true
def MSatUpTo (t : ℤ) (args : List ℕ) : Prop :=
  1 ≤ t ∧ ∃ i ≤ ψ.length, args = [3 * i + 1] ∧
    ∀ i' < i, Clause.eval (asgt ps t) (ψ.getD i' []) = true
def MFin (t : ℤ) (args : List ℕ) : Prop :=
  1 ≤ t ∧ ∃ k, k ≤ NN ps ∧ args = [3 * k] ∧ BEp ps t k ∧
    Vf ps ψ (NN ps - k) ((ww ps t).drop (NN ps - k)) = true
def MAcc (t : ℤ) (args : List ℕ) : Prop :=
  1 ≤ t ∧ ∃ k, k < NN ps ∧ args = [3 * k] ∧ (ww ps t).getD (NN ps - k - 1) false = true ∧
    Vf ps ψ (NN ps - k - 1) (false :: (ww ps t).drop (NN ps - k)) = true
def MDone (t : ℤ) (args : List ℕ) : Prop := args = [] ∧ MFin ps ψ t [0]
def MG (t : ℤ) (args : List ℕ) : Prop := args = [] ∧ ∃ t', t < t' ∧ MFin ps ψ t' [0]

/-- The intended model. -/
def Mstar (t : ℤ) (R : ℕ) (args : List ℕ) : Prop :=
  if R = rOne then MOne ps t args else if R = rZero then MZero ps t args
  else if R = rBE then MBE ps t args else if R = rNBE then MNBE ps t args
  else if R = rSat then MSat ps ψ t args else if R = rSatUpTo then MSatUpTo ps ψ t args
  else if R = rFin then MFin ps ψ t args else if R = rAcc then MAcc ps ψ t args
  else if R = rDone then MDone ps ψ t args else if R = rG then MG ps ψ t args else False

section Simp
variable {ps ψ}
variable (t : ℤ) (args : List ℕ)
@[simp] theorem mstar_one : Mstar ps ψ t rOne args ↔ MOne ps t args := by simp [Mstar]
@[simp] theorem mstar_zero : Mstar ps ψ t rZero args ↔ MZero ps t args := by simp [Mstar]
@[simp] theorem mstar_be : Mstar ps ψ t rBE args ↔ MBE ps t args := by simp [Mstar]
@[simp] theorem mstar_nbe : Mstar ps ψ t rNBE args ↔ MNBE ps t args := by simp [Mstar]
@[simp] theorem mstar_sat : Mstar ps ψ t rSat args ↔ MSat ps ψ t args := by simp [Mstar]
@[simp] theorem mstar_satUpTo : Mstar ps ψ t rSatUpTo args ↔ MSatUpTo ps ψ t args := by
  simp [Mstar]
@[simp] theorem mstar_fin : Mstar ps ψ t rFin args ↔ MFin ps ψ t args := by simp [Mstar]
@[simp] theorem mstar_acc : Mstar ps ψ t rAcc args ↔ MAcc ps ψ t args := by simp [Mstar]
@[simp] theorem mstar_done : Mstar ps ψ t rDone args ↔ MDone ps ψ t args := by simp [Mstar]
@[simp] theorem mstar_g : Mstar ps ψ t rG args ↔ MG ps ψ t args := by simp [Mstar]
end Simp

/-! ### Membership in `IDB(π)` -/

theorem idb_one : rOne ∈ prog.idb := by decide
theorem idb_zero : rZero ∈ prog.idb := by decide
theorem idb_be : rBE ∈ prog.idb := by decide
theorem idb_nbe : rNBE ∈ prog.idb := by decide
theorem idb_sat : rSat ∈ prog.idb := by decide
theorem idb_satUpTo : rSatUpTo ∈ prog.idb := by decide
theorem idb_fin : rFin ∈ prog.idb := by decide
theorem idb_acc : rAcc ∈ prog.idb := by decide
theorem idb_done : rDone ∈ prog.idb := by decide
theorem idb_g : rG ∈ prog.idb := by decide
theorem edb_bit : rBit ∉ prog.idb := by decide
theorem edb_succ : rSucc ∉ prog.idb := by decide
theorem edb_last : rLast ∉ prog.idb := by decide
theorem edb_root : rRoot ∉ prog.idb := by decide
theorem edb_qex : rQEx ∉ prog.idb := by decide
theorem edb_qall : rQAll ∉ prog.idb := by decide
theorem edb_cstart : rCStart ∉ prog.idb := by decide
theorem edb_cnext : rCNext ∉ prog.idb := by decide
theorem edb_clast : rCLast ∉ prog.idb := by decide
theorem edb_pos : rPos ∉ prog.idb := by decide
theorem edb_neg : rNeg ∉ prog.idb := by decide
theorem edb_var : rVar ∉ prog.idb := by decide

theorem idb_of_lt {R : ℕ} (h : R ∈ prog.idb) : 20 ≤ R := by
  have : ∀ R ∈ prog.idb, 20 ≤ R := by decide
  exact this R h

section Holds
variable {I : Instance} {E : ℤ → ℕ → List ℕ → Prop} {t : ℤ} {R : ℕ} {args : List ℕ}

theorem holds_idb (h : R ∈ prog.idb) : Holds prog I E t R args ↔ E t R args := by
  simp [Holds, h]

theorem holds_edb (h : R ∉ prog.idb) : Holds prog I E t R args ↔ I.Fact t R args := by
  simp [Holds, h]

end Holds

theorem evalOps_nil (Q : ℤ → Prop) (t : ℤ) : evalOps Q [] t ↔ Q t := Iff.rfl
theorem evalOps_Y (Q : ℤ → Prop) (t : ℤ) : evalOps Q Y t ↔ Q (t - 1) := Iff.rfl
theorem evalOps_P (Q : ℤ → Prop) (t : ℤ) : evalOps Q P t ↔ ∃ t', t' < t ∧ Q t' := Iff.rfl
theorem evalOps_F (Q : ℤ → Prop) (t : ℤ) : evalOps Q [Op.future] t ↔ ∃ t', t < t' ∧ Q t' :=
  Iff.rfl

end Proof.Hard
