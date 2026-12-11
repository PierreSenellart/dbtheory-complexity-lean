import Proof.Auto
import Proof.CRPQ

/-!
# The first-order interpretation

A wide tile system `A` (with an ambient linear order) is mapped to the Boolean CRPQ
`x₀ —K→ y₀ ∧ x₀ —Σ*→ x ∧ ⋀ⱼ x —Lⱼ→ y ∧ y —Σ*→ y₀`, written as a structure of
`Spec.L 10`. Elements are a tag together with a pair of elements of `A`:

* four variables (pinned to the least element by the domain formula);
* atoms: `aK` (the `K`-atom), `aS b` (the two `Σ*`-atoms), `aL k` (the `Lⱼ`-atoms; for
  `k = dg` one per digit `j`, the first coordinate);
* states of the automata of `Proof.Auto`.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

/-- The tags of the interpretation. -/
inductive Tag
  | var (i : Fin 4)
  | aK
  | aS (b : Bool)
  | aL (k : LK)
  | kq (i : Fin 3)
  | sq
  | e (q : EQ)
  | g (q : GQ)
  deriving DecidableEq

instance : Finite Tag := by
  refine Finite.of_injective (β := Fin 4 ⊕ Unit ⊕ Bool ⊕ LK ⊕ Fin 3 ⊕ Unit ⊕ EQ ⊕ GQ)
    (fun t => match t with
      | .var i => Sum.inl i
      | .aK => Sum.inr (Sum.inl ())
      | .aS b => Sum.inr (Sum.inr (Sum.inl b))
      | .aL k => Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))
      | .kq i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
      | .sq => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
      | .e q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))))
      | .g q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q))))))) ?_
  intro x y h
  cases x <;> cases y <;> simp_all

open Gd

/-- The source relation. -/
def srcG : Tag → Tag → Gd V2
  | .aK, .var 0 => tt
  | .aS false, .var 0 => tt
  | .aS true, .var 2 => tt
  | .aL .dg, .var 1 => r1 wtDig (0, 0)
  | .aL _, .var 1 => tt
  | _, _ => ff

/-- The target relation. -/
def tgtG : Tag → Tag → Gd V2
  | .aK, .var 3 => tt
  | .aS false, .var 1 => tt
  | .aS true, .var 3 => tt
  | .aL _, .var 2 => tt
  | _, _ => ff

/-- The initial states. -/
def initB : Tag → Tag → Bool
  | .aK, .kq 0 => true
  | .aS _, .sq => true
  | .aL _, .e .a0 => true
  | .aL _, .g .g0 => true
  | _, _ => false

/-- The final states. -/
def finalB : Tag → Tag → Bool
  | .aK, .kq 2 => true
  | .aS _, .sq => true
  | .aL _, .e q => eFinal q
  | .aL k, .g q => gFinal k q
  | _, _ => false

/-- Transitions on a letter. -/
def transL (ℓ : Lt) : Tag → Tag → Tag → Gd V3
  | .aK, .kq i, .kq j => ofBool (kNext i ℓ j)
  | .aS _, .sq, .sq => tt
  | .aL _, .e q, .e q' => eNext q ℓ q'
  | .aL k, .g q, .g q' => gNext k q ℓ q'
  | _, _, _ => ff

/-- Transitions on a letter number `c ≤ 10`; the number `10` stands for the letters
outside the alphabet, which never occur. -/
def transG (c : Fin 11) (ta ts tt : Tag) : Gd V3 :=
  if h : c.val < 10 then transL (Lt.ofFin ⟨c.val, h⟩) ta ts tt else ff

/-- The domain formula: variables sit at the least element. -/
def domG : Tag → Gd (Fin 2)
  | .var _ => and (amin 0) (amin 1)
  | _ => tt

/-- The formulas of the interpretation. -/
noncomputable def relF : ∀ {n : ℕ}, (Spec.L 10).Relations n → (Fin n → Tag) →
    LS.Formula (Fin n × Fin 2)
  | _, .src, ts => (srcG (ts 0) (ts 1)).toF
  | _, .tgt, ts => (tgtG (ts 0) (ts 1)).toF
  | _, .init, ts => (ofBool (initB (ts 0) (ts 1)) : Gd V2).toF
  | _, .final, ts => (ofBool (finalB (ts 0) (ts 1)) : Gd V2).toF
  | _, .trans c, ts => (transG c (ts 0) (ts 1) (ts 2)).toF

/-- **The interpretation.** -/
noncomputable def interp : RelFOInterpretation LS (Spec.L 10) Tag 2 where
  relFormula := fun R ts => relF R ts
  domFormula := fun t => (domG t).toF

section Structure

variable (A : Type) [Language.wtile.Structure A] [LinearOrder A]

/-- The interpreted structure. -/
abbrev B := interp.MapRel A

variable {A}

theorem asg_two (xs : Fin 2 → B A) :
    (fun p : Fin 2 × Fin 2 => (xs p.1).1.2 p.2) = asg2 (xs 0).1.2 (xs 1).1.2 := by
  funext ⟨i, j⟩
  fin_cases i <;> rfl

theorem asg_three (xs : Fin 3 → B A) :
    (fun p : Fin 3 × Fin 2 => (xs p.1).1.2 p.2) = asg3 (xs 0).1.2 (xs 1).1.2 (xs 2).1.2 := by
  funext ⟨i, j⟩
  fin_cases i <;> rfl

theorem src_iff (x v : B A) : Spec.Src 10 x v ↔ (srcG x.1.1 v.1.1).sem (asg2 x.1.2 v.1.2) := by
  unfold Spec.Src
  change (relF (n := 2) Spec.Rel.src (fun i => (![x, v] i).1.1)).Realize
    (fun p => (![x, v] p.1).1.2 p.2) ↔ _
  simp only [relF, realize_toF]
  rw [asg_two]
  rfl

theorem tgt_iff (x v : B A) : Spec.Tgt 10 x v ↔ (tgtG x.1.1 v.1.1).sem (asg2 x.1.2 v.1.2) := by
  unfold Spec.Tgt
  change (relF (n := 2) Spec.Rel.tgt (fun i => (![x, v] i).1.1)).Realize
    (fun p => (![x, v] p.1).1.2 p.2) ↔ _
  simp only [relF, realize_toF]
  rw [asg_two]
  rfl

theorem init_iff (x v : B A) : Spec.Init 10 x v ↔ initB x.1.1 v.1.1 = true := by
  unfold Spec.Init
  change (relF (n := 2) Spec.Rel.init (fun i => (![x, v] i).1.1)).Realize
    (fun p => (![x, v] p.1).1.2 p.2) ↔ _
  simp only [relF, realize_toF, sem_ofBool]
  rfl

theorem final_iff (x v : B A) : Spec.Final 10 x v ↔ finalB x.1.1 v.1.1 = true := by
  unfold Spec.Final
  change (relF (n := 2) Spec.Rel.final (fun i => (![x, v] i).1.1)).Realize
    (fun p => (![x, v] p.1).1.2 p.2) ↔ _
  simp only [relF, realize_toF, sem_ofBool]
  rfl

theorem trans_iff (c : Fin 11) (x s t : B A) :
    Spec.Trans 10 c x s t ↔ (transG c x.1.1 s.1.1 t.1.1).sem (asg3 x.1.2 s.1.2 t.1.2) := by
  unfold Spec.Trans
  change (relF (n := 3) (Spec.Rel.trans c) (fun i => (![x, s, t] i).1.1)).Realize
    (fun p => (![x, s, t] p.1).1.2 p.2) ↔ _
  simp only [relF, realize_toF]
  rw [asg_three]
  rfl

theorem dom_iff (t : Tag) (v : Fin 2 → A) :
    (interp.domFormula t).Realize v ↔ (domG t).sem v := realize_toF _ _

end Structure

end Proof
