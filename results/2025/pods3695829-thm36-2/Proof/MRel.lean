import Proof.MAbs4
import Proof.MBits
import DescriptiveComplexity.PSpace

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Mem

variable {q : Param}

/-- The relation variables of the walk: frames, ancestor pairs, counters. -/
abbrev MI (q : Param) : Type :=
  (Σ σ : Prog q, Fin (σ.1.body.length + 1)) ⊕ ((Prog q × Prog q) ⊕ Edb q)

def mAr : MI q → ℕ
  | .inl _ => NN q
  | .inr (.inl _) => NN q + NN q
  | .inr (.inr p) => arity q p + 1

def mBlock (q : Param) : SOBlock where
  ι := MI q
  arity := mAr

variable {A : Type} [(L q).Structure A] [Inhabited A]

abbrev MSt (q : Param) (A : Type) : Type := (mBlock q).Assignment A

def FrR (ρ : MSt q A) (σ : Prog q) (j : Fin (σ.1.body.length + 1)) (y : Fin (NN q) → A) : Prop :=
  ρ (.inl ⟨σ, j⟩) y
def AncR (ρ : MSt q A) (σ1 σ2 : Prog q) (y1 y2 : Fin (NN q) → A) : Prop :=
  ρ (.inr (.inl (σ1, σ2))) (Fin.append y1 y2)
def CntR (ρ : MSt q A) (p : Edb q) (c : Fin (arity q p) → A) (x : A) : Prop :=
  ρ (.inr (.inr p)) (Fin.snoc c x)

/-- The bit `x` of the counter of the fact `β`. -/
def CntF (ρ : MSt q A) (β : GFact A) (x : A) : Prop :=
  ∃ (hp : β.pred ∈ edbPreds q) (c : Fin (arity q β.pred) → A), List.ofFn c = β.args ∧
    CntR ρ ⟨β.pred, hp⟩ c x

def factN (σ : Prog q) (y : Fin (NN q) → A) : GFact A := ginst (hOfN σ y) σ.1.head
def instN (σ : Prog q) (y : Fin (NN q) → A) (a : RAtom) : GFact A := ginst (hOfN σ y) a

local notation "X" => sInst q A

def PopR (ρ ρ' : MSt q A) (σ : Prog q) (y : Fin (NN q) → A) : Prop :=
  (∀ σ2 j2 z, FrR ρ' σ2 j2 z ↔ FrR ρ σ2 j2 z ∧ ¬(σ2 = σ ∧ z = y)) ∧
  (∀ σ1 σ2 z1 z2, AncR ρ' σ1 σ2 z1 z2 ↔ AncR ρ σ1 σ2 z1 z2 ∧ ¬(σ2 = σ ∧ z2 = y)) ∧
  (∀ p c x, CntR ρ' p c x ↔ CntR ρ p c x)

def PushR (ρ ρ' : MSt q A) (σ : Prog q) (j : ℕ) (y : Fin (NN q) → A) (a : RAtom) : Prop :=
  ∃ σ' y', factN σ' y' = instN σ y a ∧ (X).InBase q (instN σ y a) ∧
    (∀ σ2 j2 z, FrR ρ σ2 j2 z → factN σ2 z ≠ instN σ y a) ∧
    (∀ σ2 j2 z, FrR ρ' σ2 j2 z ↔ (FrR ρ σ2 j2 z ∧ ¬(σ2 = σ ∧ z = y)) ∨
      (σ2 = σ ∧ j2.val = j + 1 ∧ z = y) ∨ (σ2 = σ' ∧ j2.val = 0 ∧ z = y')) ∧
    (∀ σ1 σ2 z1 z2, AncR ρ' σ1 σ2 z1 z2 ↔ AncR ρ σ1 σ2 z1 z2 ∨
      (σ2 = σ' ∧ z2 = y' ∧ ∃ j1, FrR ρ σ1 j1 z1)) ∧
    (∀ p c x, CntR ρ' p c x ↔ CntR ρ p c x)

def LeafR (ρ ρ' : MSt q A) (σ : Prog q) (j : ℕ) (y : Fin (NN q) → A) (a : RAtom) : Prop :=
  (X).db (instN σ y a) ∧ (X).inBag (instN σ y a) ∧ (X).InBase q (instN σ y a) ∧
    (∃ x, IsPos q x ∧ CntF ρ (instN σ y a) x) ∧
    (∀ σ2 j2 z, FrR ρ' σ2 j2 z ↔ (FrR ρ σ2 j2 z ∧ ¬(σ2 = σ ∧ z = y)) ∨
      (σ2 = σ ∧ j2.val = j + 1 ∧ z = y)) ∧
    (∀ σ1 σ2 z1 z2, AncR ρ' σ1 σ2 z1 z2 ↔ AncR ρ σ1 σ2 z1 z2) ∧
    (∀ p c x, CntR ρ' p c x ↔
      ((p.1 = (instN σ y a).pred ∧ List.ofFn c = (instN σ y a).args) ∧
          Dec (LeRel q) (IsPos q) (CntF ρ (instN σ y a)) x) ∨
        (¬(p.1 = (instN σ y a).pred ∧ List.ofFn c = (instN σ y a).args) ∧ CntR ρ p c x))

/-- **The relational step.** -/
def RStep (ρ ρ' : MSt q A) : Prop :=
  ∃ σ j y, FrR ρ σ j y ∧ (∀ σ2 y2, ¬ AncR ρ σ σ2 y y2) ∧
    ((j.val = σ.1.body.length ∧ PopR ρ ρ' σ y) ∨
     (∃ hj : j.val < σ.1.body.length,
       (IsIdb q (σ.1.body[j.val]).pred ∧ PushR ρ ρ' σ j.val y (σ.1.body[j.val])) ∨
       (¬ IsIdb q (σ.1.body[j.val]).pred ∧ LeafR ρ ρ' σ j.val y (σ.1.body[j.val]))))

def SrcR (ρ : MSt q A) : Prop :=
  ∃ σ y, (factN σ y).pred = q.answer ∧ (X).ans (factN σ y).args ∧ (X).InBase q (factN σ y) ∧
    (∀ σ2 j2 z, FrR ρ σ2 j2 z ↔ σ2 = σ ∧ j2.val = 0 ∧ z = y) ∧
    (∀ σ1 σ2 z1 z2, ¬ AncR ρ σ1 σ2 z1 z2) ∧
    (∀ p c x, CntR ρ p c x ↔ RelMap (rBit p) (Fin.snoc c x))

def TgtR (ρ : MSt q A) : Prop :=
  (∀ σ j z, ¬ FrR ρ σ j z) ∧ (∀ p c x, ¬ CntR ρ p c x)

/-- **The encoding of an abstract state.** -/
structure Enc (ρ : MSt q A) (s : State q A) : Prop where
  bound : ∀ F ∈ s.1, F.j ≤ F.σ.1.body.length
  nodup : (s.1.map Frame.fact).Nodup
  fr : ∀ σ j z, FrR ρ σ j z ↔ ∃ F ∈ s.1, F.σ = σ ∧ F.j = j.val ∧ F.y = z
  anc : ∀ σ1 σ2 z1 z2, AncR ρ σ1 σ2 z1 z2 ↔ ∃ (k1 k2 : ℕ) (h1 : k1 < s.1.length)
    (h2 : k2 < s.1.length), k1 < k2 ∧ s.1[k1].σ = σ1 ∧ s.1[k1].y = z1 ∧
      s.1[k2].σ = σ2 ∧ s.1[k2].y = z2
  cpos : ∀ p c x, CntR ρ p c x → IsPos q x
  cval : ∀ p c, binNum (LeRel q) (IsPos q) (CntR ρ p c) = s.2 ⟨p.1, List.ofFn c⟩
  csupp : ∀ γ, s.2 γ ≠ 0 → ∃ hp : γ.pred ∈ edbPreds q, γ.args.length = arity q γ.pred

end Mem
