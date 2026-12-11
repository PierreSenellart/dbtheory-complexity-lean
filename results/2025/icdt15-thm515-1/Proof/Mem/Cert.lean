import Proof.Mem.Sys

/-!
# The certificate of the `Σ₂` definition

The existential block guesses a core `C₁` of the query (`C1`, with the homomorphism `H` from
the query), the core `Q`: its atoms shared with `C₁` (`M`) and its new atoms, hosted at bound
elements (`New`, with symbol `NSym` and arguments `NAr`), the injection `I1` counting the
atoms of `C₁` outside `Q`, and the homomorphisms `P` from `Q` to the positive examples. The
variables of `Q` are triples of elements: the variable `w` of the query is `(w, w, w)`.
The universal block ranges over candidate homomorphisms `G` from `Q` to the negative examples
and candidate endomorphisms `K` of `C₁` and `KQ` of `Q`.
-/

namespace EDF.Mem
open Problem Spec FirstOrder Language

variable {A : Type} [L.Structure A]

/-- Triples of elements, the variables of `Q`. -/
abbrev T3 (A : Type) := A × A × A

/-- The variable `w` of the query. -/
def diag (w : A) : T3 A := (w, w, w)

/-- `a` is a fact of the query example. -/
def QF (a : A) : Prop := ∃ e, EFEx e ∧ EFQuery e ∧ EFFactOf a e
/-- The tuple of the query example has `w` at position `m`. -/
def QT (m w : A) : Prop := ∃ e, EFEx e ∧ EFQuery e ∧ EFTup e m w
/-- `w` is a variable of the query. -/
def QV (w : A) : Prop := (∃ a m, QF a ∧ EFArg a m w) ∨ ∃ m, QT m w
/-- Two facts have the same relation symbol. -/
def SameSym (a a' : A) : Prop := ∃ s, EFSym a s ∧ EFSym a' s

/-- The description of `Q`. -/
structure QData (A : Type) where
  M : A → Prop
  New : A → Prop
  NSym : A → A → Prop
  NAr : A → A → T3 A → Prop

namespace QData
variable (D : QData A)

/-- The variables of `Q`. -/
def VarQ (t : T3 A) : Prop :=
  (∃ a m w, D.M a ∧ EFArg a m w ∧ t = diag w) ∨ ∃ b m, D.New b ∧ D.NAr b m t

/-- `g` is (the graph of) a homomorphism from `Q` to the example `e`. -/
def HomE (g : T3 A → A → Prop) (e : A) : Prop :=
  (∀ t w w', g t w → g t w' → w = w') ∧ (∀ t, D.VarQ t → ∃ w, g t w) ∧
  (∀ a, D.M a → ∃ a', EFFactOf a' e ∧ SameSym a a' ∧
    ∀ m w w', EFArg a m w → g (diag w) w' → EFArg a' m w') ∧
  (∀ b, D.New b → ∃ a', EFFactOf a' e ∧ (∃ s, D.NSym b s ∧ EFSym a' s) ∧
    ∀ m t w', D.NAr b m t → g t w' → EFArg a' m w') ∧
  (∀ m w w', QT m w → g (diag w) w' → EFTup e m w')

/-- The structural conditions on `Q`. -/
def Struct (C1 : A → Prop) : Prop :=
  (∀ a, C1 a → QF a) ∧ (∀ a, D.M a → C1 a) ∧ (∀ b, D.New b → EFBnd b) ∧
  (∀ b, D.New b → ∃ s, D.NSym b s ∧ ∃ e a, EFEx e ∧ EFFactOf a e ∧ EFSym a s ∧
    ∀ m, (∃ t, D.NAr b m t) ↔ (∃ w, EFArg a m w)) ∧
  (∀ b s s', D.NSym b s → D.NSym b s' → s = s') ∧
  (∀ b m t t', D.NAr b m t → D.NAr b m t' → t = t')

/-- Safety of `Q`. -/
def SafeOK : Prop := ∀ m w, QT m w → D.VarQ (diag w)

/-- The counting of the symmetric difference. -/
def CountOK (C1 : A → Prop) (I1 : A → A → Prop) : Prop :=
  (∀ a, C1 a → ¬ D.M a → ∃ b, I1 a b) ∧ (∀ a b, I1 a b → EFBnd b ∧ ¬ D.New b) ∧
  (∀ a a' b, I1 a b → I1 a' b → a = a')

/-- `Q` maps to every positive example. -/
def PosOK (P : A → T3 A → A → Prop) : Prop := ∀ e, IsPosB e → D.HomE (P e) e

/-- `G` is no homomorphism from `Q` to a negative example. -/
def NegOK (G : A → T3 A → A → Prop) : Prop := ∀ e, IsNegB e → ¬ D.HomE (G e) e

/-- An endomorphism `KQ` of `Q` is onto. -/
def QCoreOK (KQ : T3 A → T3 A → Prop) : Prop :=
  ((∀ t t1 t2, KQ t t1 → KQ t t2 → t1 = t2) ∧ (∀ t, D.VarQ t → ∃ t', KQ t t') ∧
    (∀ a, D.M a →
      (∃ a', D.M a' ∧ SameSym a a' ∧
        ∀ m w t', EFArg a m w → KQ (diag w) t' → ∃ w', EFArg a' m w' ∧ t' = diag w') ∨
      (∃ b', D.New b' ∧ (∃ s, EFSym a s ∧ D.NSym b' s) ∧
        ∀ m w t', EFArg a m w → KQ (diag w) t' → D.NAr b' m t')) ∧
    (∀ b, D.New b →
      (∃ a', D.M a' ∧ (∃ s, D.NSym b s ∧ EFSym a' s) ∧
        ∀ m t t', D.NAr b m t → KQ t t' → ∃ w', EFArg a' m w' ∧ t' = diag w') ∨
      (∃ b', D.New b' ∧ (∃ s, D.NSym b s ∧ D.NSym b' s) ∧
        ∀ m t t', D.NAr b m t → KQ t t' → D.NAr b' m t')) ∧
    (∀ m w, QT m w → KQ (diag w) (diag w))) →
  ∀ t, D.VarQ t → ∃ u, D.VarQ u ∧ KQ u t

end QData

/-- The homomorphism from the query to `C₁`. -/
def HOK (C1 : A → Prop) (H : A → A → Prop) : Prop :=
  (∀ w w1 w2, H w w1 → H w w2 → w1 = w2) ∧ (∀ w, QV w → ∃ w', H w w') ∧
  (∀ a, QF a → ∃ a', C1 a' ∧ SameSym a a' ∧ ∀ m w w', EFArg a m w → H w w' → EFArg a' m w') ∧
  (∀ m w, QT m w → H w w)

/-- An endomorphism `K` of `C₁` is onto. -/
def C1CoreOK (C1 : A → Prop) (K : A → A → Prop) : Prop :=
  ((∀ w w1 w2, K w w1 → K w w2 → w1 = w2) ∧
    (∀ w, ((∃ a m, C1 a ∧ EFArg a m w) ∨ ∃ m, QT m w) → ∃ w', K w w') ∧
    (∀ a, C1 a → ∃ a', C1 a' ∧ SameSym a a' ∧ ∀ m w w', EFArg a m w → K w w' → EFArg a' m w') ∧
    (∀ m w, QT m w → K w w)) →
  ∀ w, (∃ a m, C1 a ∧ EFArg a m w) → ∃ u, (∃ a m, C1 a ∧ EFArg a m u) ∧ K u w

variable (A) in
/-- **The certificate**, in Lean. -/
def AbsYes' : Prop :=
  ∃ (C1 : A → Prop) (H : A → A → Prop) (D : QData A) (I1 : A → A → Prop)
    (P : A → T3 A → A → Prop),
    D.Struct C1 ∧ HOK C1 H ∧ D.SafeOK ∧ D.CountOK C1 I1 ∧ D.PosOK P ∧
    ∀ (G : A → T3 A → A → Prop) (K : A → A → Prop) (KQ : T3 A → T3 A → Prop),
      D.NegOK G ∧ C1CoreOK C1 K ∧ D.QCoreOK KQ

end EDF.Mem
