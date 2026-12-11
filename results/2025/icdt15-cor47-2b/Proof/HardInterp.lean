import Proof.HardDefs
import Proof.Read

/-!
# The reduction from SAT-UNSAT: the interpretation and its output structure
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Hard

/-- The argument `i` of a defining formula, as a triple of variables. -/
def av {n : ℕ} (i : Fin n) : Fin 3 → Fin n × Fin 3 := fun j => (i, j)

/-- The interpretation. -/
noncomputable def interp : RelFOInterpretation IL (Spec.L 1) HT 3 where
  relFormula {n} R ts := match n, R with
    | _, .lt => ltF (ts 0) (ts 1)
    | _, .headLen _ => ⊥
    | _, .headBit _ => ⊥
    | _, .bodyLen _ => ⊤
    | _, .atomName s => realAF s (ts 0) (av 0) ⊓ nameAF (ts 0) (av 0) (ts 1) (av 1)
    | _, .atomArity s => propF (ts 1 = .p0) ⊔
        (propF (ts 1 = .p1) ⊓ realAF s (ts 0) (av 0) ⊓ propF (BinA (ts 0)))
    | _, .atomArg s => realAF s (ts 0) (av 0) ⊓
        ((propF (ts 1 = .p0) ⊓ arg0AF (ts 0) (av 0) (ts 2) (av 2)) ⊔
          (propF (ts 1 = .p1) ⊓ propF (BinA (ts 0)) ⊓ arg1AF (ts 0) (av 0) (ts 2) (av 2)))
    | _, .ex p => propF (p = false) ⊓ propF (ts 0 = .p0)
    | _, .fact p => propF (p = false) ⊓ propF (ts 0 = .p0)
    | _, .factName p => propF (p = false) ⊓ propF (ts 0 = .p0) ⊓ realFF (ts 1) (av 1) ⊓
        nameFF (ts 1) (av 1) (ts 2) (av 2)
    | _, .factArity p => propF (p = false) ⊓ propF (ts 0 = .p0) ⊓
        (propF (ts 2 = .p0) ⊔ (propF (ts 2 = .p1) ⊓ realFF (ts 1) (av 1) ⊓ propF (BinF (ts 1))))
    | _, .factArg p => propF (p = false) ⊓ propF (ts 0 = .p0) ⊓
        ((propF (ts 2 = .p0) ⊓ ((realFF (ts 1) (av 1) ⊓ arg0FF (ts 1) (av 1) (ts 3) (av 3)) ⊔
            (∼(realFF (ts 1) (av 1)) ⊓ propF (ts 3 = ts 1) ⊓ eq3F (av 3) (av 1)))) ⊔
          (propF (ts 2 = .p1) ⊓ realFF (ts 1) (av 1) ⊓ propF (BinF (ts 1)) ⊓
            arg1FF (ts 1) (av 1) (ts 3) (av 3)))
    | _, .tupLen _ => ⊥
    | _, .tupBit _ => ⊥
  domFormula t := domF t id

section Output

variable (A : Type) [Language.satPair.Structure A] [LinearOrder A]

/-- The output structure. -/
abbrev Out : Type := interp.MapRel A

variable {A}

/-- The tag of a position. -/
abbrev tg (p : Out A) : HT := p.1.1

/-- The coordinates of a position. -/
abbrev cr (p : Out A) : Fin 3 → A := p.1.2

theorem dom_out (p : Out A) : Dom (tg p) (cr p) := by
  have := p.2
  rw [show interp.domFormula p.1.1 = domF p.1.1 id from rfl, realize_domF] at this
  exact this

theorem comp_av {n : ℕ} (xs : Fin n → Out A) (i : Fin n) :
    (fun q : Fin n × Fin 3 => (xs q.1).1.2 q.2) ∘ av i = cr (xs i) := rfl

/-- The relations of the output, by name. -/
abbrev ORel {n : ℕ} (R : Spec.Rel n) (xs : Fin n → Out A) : Prop :=
  RelMap (L := Spec.L 1) R xs

theorem o_lt (x y : Out A) :
    RelMap (L := Spec.L 1) Spec.Rel.lt ![x, y] ↔ tagTupleLe x.1 y.1 ∧ x.1 ≠ y.1 := by
  simp only [RelFOInterpretation.relMap_mapRel, interp, ltF, Formula.realize_inf,
    Formula.realize_not, realize_propF, realize_eq3F, realize_lexLeF]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h => h2 ⟨?_, ?_⟩⟩
    · simp [h]
    · funext j
      simp [h]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun ⟨h3, h4⟩ => h2 ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h3
    have h4' := congrFun h4
    exact Prod.ext h3 (funext fun j => h4' j)

theorem o_headLen (s : Bool) (x : Out A) : ¬ RelMap (L := Spec.L 1) (Spec.Rel.headLen s) ![x] := by
  simp [RelFOInterpretation.relMap_mapRel, interp]

theorem o_headBit (s : Bool) (x y : Out A) : ¬ RelMap (L := Spec.L 1) (Spec.Rel.headBit s) ![x, y] := by
  simp [RelFOInterpretation.relMap_mapRel, interp]

theorem o_bodyLen (s : Bool) (x : Out A) : RelMap (L := Spec.L 1) (Spec.Rel.bodyLen s) ![x] := by
  simp [RelFOInterpretation.relMap_mapRel, interp]

theorem o_atomName (s : Bool) (x y : Out A) :
    RelMap (L := Spec.L 1) (Spec.Rel.atomName s) ![x, y] ↔
      RealA s (tg x) (cr x) ∧ NameA (tg x) (cr x) (tg y) (cr y) := by
  simp only [RelFOInterpretation.relMap_mapRel, interp, Formula.realize_inf,
    realize_realAF, realize_nameAF, comp_av]
  rfl

theorem o_atomArity (s : Bool) (x k : Out A) :
    RelMap (L := Spec.L 1) (Spec.Rel.atomArity s) ![x, k] ↔
      tg k = .p0 ∨ (tg k = .p1 ∧ RealA s (tg x) (cr x) ∧ BinA (tg x)) := by
  simp only [RelFOInterpretation.relMap_mapRel, interp, Formula.realize_inf,
    Formula.realize_sup, realize_propF, realize_realAF, comp_av, and_assoc]
  rfl

theorem o_atomArg (s : Bool) (x k y : Out A) :
    RelMap (L := Spec.L 1) (Spec.Rel.atomArg s) ![x, k, y] ↔
      RealA s (tg x) (cr x) ∧ ((tg k = .p0 ∧ Arg0A (tg x) (cr x) (tg y) (cr y)) ∨
        (tg k = .p1 ∧ BinA (tg x) ∧ Arg1A (tg x) (cr x) (tg y) (cr y))) := by
  simp only [RelFOInterpretation.relMap_mapRel, interp, Formula.realize_inf,
    Formula.realize_sup, realize_propF, realize_realAF, realize_arg0AF, realize_arg1AF,
    comp_av, and_assoc]
  rfl

theorem o_ex (p : Bool) (x : Out A) :
    RelMap (L := Spec.L 1) (Spec.Rel.ex p) ![x] ↔ p = false ∧ tg x = .p0 := by
  simp only [RelFOInterpretation.relMap_mapRel, interp, Formula.realize_inf,
    realize_propF]
  rfl

theorem o_fact (p : Bool) (x f : Out A) :
    RelMap (L := Spec.L 1) (Spec.Rel.fact p) ![x, f] ↔ p = false ∧ tg x = .p0 := by
  simp only [RelFOInterpretation.relMap_mapRel, interp, Formula.realize_inf,
    realize_propF]
  rfl

theorem o_factName (p : Bool) (x f y : Out A) :
    RelMap (L := Spec.L 1) (Spec.Rel.factName p) ![x, f, y] ↔
      p = false ∧ tg x = .p0 ∧ RealF (tg f) (cr f) ∧ NameF (tg f) (cr f) (tg y) (cr y) := by
  simp only [RelFOInterpretation.relMap_mapRel, interp, Formula.realize_inf,
    realize_propF, realize_realFF, realize_nameFF, comp_av, and_assoc]
  rfl

theorem o_factArity (p : Bool) (x f k : Out A) :
    RelMap (L := Spec.L 1) (Spec.Rel.factArity p) ![x, f, k] ↔
      p = false ∧ tg x = .p0 ∧
        (tg k = .p0 ∨ (tg k = .p1 ∧ RealF (tg f) (cr f) ∧ BinF (tg f))) := by
  simp only [RelFOInterpretation.relMap_mapRel, interp, Formula.realize_inf,
    Formula.realize_sup, realize_propF, realize_realFF, comp_av, and_assoc]
  rfl

theorem o_factArg (p : Bool) (x f k y : Out A) :
    RelMap (L := Spec.L 1) (Spec.Rel.factArg p) ![x, f, k, y] ↔
      p = false ∧ tg x = .p0 ∧
        ((tg k = .p0 ∧ ((RealF (tg f) (cr f) ∧ Arg0F (tg f) (cr f) (tg y) (cr y)) ∨
            (¬ RealF (tg f) (cr f) ∧ y = f))) ∨
          (tg k = .p1 ∧ RealF (tg f) (cr f) ∧ BinF (tg f) ∧
            Arg1F (tg f) (cr f) (tg y) (cr y))) := by
  simp only [RelFOInterpretation.relMap_mapRel, interp, Formula.realize_inf,
    Formula.realize_sup, Formula.realize_not, realize_propF, realize_realFF, realize_arg0FF,
    realize_arg1FF, realize_eq3F, comp_av, and_assoc]
  have hyf : (tg y = tg f ∧ cr y = cr f) ↔ y = f := by
    constructor
    · rintro ⟨h1, h2⟩
      exact Subtype.ext (Prod.ext h1 h2)
    · rintro rfl
      exact ⟨rfl, rfl⟩
  change _ ↔ _ ∧ _ ∧ ((_ ∧ ((_ ∧ _) ∨ (_ ∧ _))) ∨ _)
  rw [← hyf]
  rfl

theorem o_tupLen (p : Bool) (x k : Out A) : ¬ RelMap (L := Spec.L 1) (Spec.Rel.tupLen p) ![x, k] := by
  simp [RelFOInterpretation.relMap_mapRel, interp]

theorem o_tupBit (p : Bool) (x k y : Out A) : ¬ RelMap (L := Spec.L 1) (Spec.Rel.tupBit p) ![x, k, y] := by
  simp [RelFOInterpretation.relMap_mapRel, interp]

end Output

end Hard
