import Proof.Out

/-!
# The output structure
-/

namespace Proof

open Problem DescriptiveComplexity FinSat FirstOrder Language

section Str

variable (A : Type) [Language.finsat.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

/-- The least element. -/
noncomputable def amin : A := Classical.choose (Finite.exists_min (id : A → A))

theorem amin_le (a : A) : amin A ≤ a := Classical.choose_spec (Finite.exists_min (id : A → A)) a

/-- The output universe. -/
abbrev Out : Type := {x : OT × Tup A // OutDom (amin A) x}

instance : Finite (Out A) := by unfold Out; infer_instance

/-- The relations of the output. -/
noncomputable def outRel : ∀ {n}, Spec.L.Relations n → (Fin n → Out A) → Prop
  | _, .small, x => ∃ t, (x 0).1.1 = .cq t
  | _, .big, x => (x 0).1.1 = .big
  | _, .atom, x => (x 0).1.1.isAtom ∧ (x 1).1 = owner (amin A) (x 0).1
  | _, .pos, x => (x 0).1.1.isPos
  | _, .lt, x => PosLt (x 0).1 (x 1).1
  | _, .relBit, x => (x 0).1.1.isAtom ∧ (x 1).1 = relPos (amin A) (x 0).1
  | _, .var, x => (x 0).1.1.isAtom ∧ ∃ o, argOf (amin A) (x 0).1 (x 1).1 = some o ∧
      ∃ b, argT (amin A) (x 0).1 o = .var b
  | _, .cnst, _ => False
  | _, .mars, x => (x 0).1.1.isAtom ∧ ∃ o, argOf (amin A) (x 0).1 (x 1).1 = some o ∧
      argT (amin A) (x 0).1 o = .mars
  | _, .venus, x => (x 0).1.1.isAtom ∧ ∃ o, argOf (amin A) (x 0).1 (x 1).1 = some o ∧
      argT (amin A) (x 0).1 o = .venus
  | _, .argBit, x => (x 0).1.1.isAtom ∧ ∃ o, argOf (amin A) (x 0).1 (x 1).1 = some o ∧
      argT (amin A) (x 0).1 o = .var (x 2).1

noncomputable instance outStr : Spec.L.Structure (Out A) where
  funMap f := isEmptyElim f
  RelMap R x := outRel A R x

variable {A}

theorem small_iff (x : Out A) : Spec.Small x ↔ ∃ t, x.1.1 = .cq t := Iff.rfl
theorem big_iff (x : Out A) : Spec.Big x ↔ x.1.1 = .big := Iff.rfl
theorem atomIn_iff (a q : Out A) : Spec.AtomIn a q ↔ a.1.1.isAtom ∧ q.1 = owner (amin A) a.1 :=
  Iff.rfl
theorem pos_iff (x : Out A) : Spec.Pos x ↔ x.1.1.isPos := Iff.rfl
theorem lt_iff (x y : Out A) : Spec.Lt x y ↔ PosLt x.1 y.1 := Iff.rfl
theorem relBit_iff (a p : Out A) : Spec.RelBit a p ↔ a.1.1.isAtom ∧ p.1 = relPos (amin A) a.1 :=
  Iff.rfl
theorem argVar_iff (a p : Out A) : Spec.ArgVar a p ↔ a.1.1.isAtom ∧
    ∃ o, argOf (amin A) a.1 p.1 = some o ∧ ∃ b, argT (amin A) a.1 o = .var b := Iff.rfl
theorem argCnst_iff (a p : Out A) : Spec.ArgCnst a p ↔ False := Iff.rfl
theorem argMars_iff (a p : Out A) : Spec.ArgMars a p ↔ a.1.1.isAtom ∧
    ∃ o, argOf (amin A) a.1 p.1 = some o ∧ argT (amin A) a.1 o = .mars := Iff.rfl
theorem argVenus_iff (a p : Out A) : Spec.ArgVenus a p ↔ a.1.1.isAtom ∧
    ∃ o, argOf (amin A) a.1 p.1 = some o ∧ argT (amin A) a.1 o = .venus := Iff.rfl
theorem argBit_iff (a p b : Out A) : Spec.ArgBit a p b ↔ a.1.1.isAtom ∧
    ∃ o, argOf (amin A) a.1 p.1 = some o ∧ argT (amin A) a.1 o = .var b.1 := Iff.rfl

end Str

end Proof
