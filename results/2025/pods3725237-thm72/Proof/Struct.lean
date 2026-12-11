import Proof.Interp

/-!
# The interpretation and the structure it defines

`interp` is the first-order interpretation of `Language.crpqVM` in ordered wide-tile instances.
Every relation is defined by a condition (`relCond`), so the interpreted relations are the
meanings of these conditions (`relMap_interp`).
-/

namespace VM

open DescriptiveComplexity FirstOrder Language Structure

/-- The rank of a letter tag, ordering the letters. -/
def rkL : LTg → ℕ
  | .start => 0 | .sep => 1 | .fin => 2 | .ma => 3 | .mb => 4 | .mc => 5
  | .bit false => 6 | .bit true => 7 | .tile => 8

/-- The parameter condition of an atom element. -/
def atomP {n : ℕ} (a : ATg) (i : Fin n) : Cond n :=
  match a with
  | .Ld => .r1 wtDig i
  | _ => .isMin i

def srcV : ATg → VTg
  | .K => .x | .A => .x | .B => .y | .L0 => .u | .Ld => .u

def tgtV : ATg → VTg
  | .K => .y | .A => .x | .B => .y | .L0 => .v | .Ld => .v

def isInit : ATg → STg → Bool
  | .K, .k0 => true
  | .A, .o false => true
  | .B, .o false => true
  | .L0, .w0 | .L0, .i0 | .L0, .h0 | .L0, .f0 | .L0, .l0 | .L0, .s0 | .L0, .a0 | .L0, .b0
  | .L0, .m0 => true
  | .Ld, .w0 | .Ld, .i0 | .Ld, .h0 | .Ld, .f0 | .Ld, .l0 | .Ld, .s0 | .Ld, .a0 | .Ld, .b0
  | .Ld, .m0 => true
  | _, _ => false

def isFinal : ATg → STg → Bool
  | .K, .kF => true
  | .A, .o true => true
  | .B, .o true => true
  | .L0, .wF | .L0, .iF | .L0, .hF | .L0, .fF | .L0, .lF | .L0, .sF | .L0, .aF | .L0, .bF
  | .L0, .mF => true
  | .Ld, .wF | .Ld, .iF | .Ld, .hF | .Ld, .fF | .Ld, .lF | .Ld, .sF | .Ld, .aF | .Ld, .bF
  | .Ld, .mF => true
  | _, _ => false

/-- The defining conditions of the relations. -/
def relCond : ∀ {n : ℕ}, crpqVMRel n → (Fin n → Tag) → Cond n
  | _, .letter => fun t => match t 0 with
    | .lt (.bit _) => .r1 wtDig 0
    | .lt .tile => .r1 wtTile 0
    | .lt _ => .isMin 0
    | _ => .ff
  | _, .bnd => fun t => match t 0 with
    | .bnd _ => .isMin 0
    | _ => .ff
  | _, .ar => fun _ => .ff
  | _, .disj => fun t => match t 0 with
    | .disj => .isMin 0
    | _ => .ff
  | _, .before => fun t => match t 0, t 1 with
    | .lt l1, .lt l2 => if rkL l1 < rkL l2 then .tt else if l1 = l2 then .lt 0 1 else .ff
    | _, _ => .ff
  | _, .posOf => fun _ => .ff
  | _, .outVar => fun _ => .ff
  | _, .atomOf => fun t => match t 0, t 1 with
    | .at a, .disj => .and (atomP a 0) (.isMin 1)
    | _, _ => .ff
  | _, .src => fun t => match t 0, t 1 with
    | .at a, .var x => if x = srcV a then .and (atomP a 0) (.isMin 1) else .ff
    | _, _ => .ff
  | _, .tgt => fun t => match t 0, t 1 with
    | .at a, .var x => if x = tgtV a then .and (atomP a 0) (.isMin 1) else .ff
    | _, _ => .ff
  | _, .init => fun t => match t 0, t 1 with
    | .at a, .st s => if isInit a s then .and (atomP a 0) (.isMin 1) else .ff
    | _, _ => .ff
  | _, .final => fun t => match t 0, t 1 with
    | .at a, .st s => if isFinal a s then
        .and (atomP a 0) (.and (.isMin 1) (if a = .K then .lin else .tt)) else .ff
    | _, _ => .ff
  | _, .trans => fun t => match t 0, t 1, t 2, t 3 with
    | .at a, .st s, .lt l, .st s' => transCond a s l s'
    | _, _, _, _ => .ff

/-- **The interpretation.** -/
noncomputable def interp : FOInterpretation WL Language.crpqVM Tag 1 where
  relFormula R t := (relCond R t).toF

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]

/-- The output structure. -/
abbrev Out (A : Type) := interp.Map A

theorem relMap_interp {n : ℕ} (R : Language.crpqVM.Relations n) (xs : Fin n → Out A) :
    RelMap R xs ↔ (relCond (n := n) R fun i => (xs i).1).eval fun i => (xs i).2 0 := by
  rw [FOInterpretation.relMap_map]
  exact Cond.realize_toF _ _

omit [Language.wtile.Structure A] [LinearOrder A]

/-- The element of a point. -/
def mk (p : Pt A) : Out A := (p.1, fun _ => p.2)

theorem mk_pp (x : Out A) : mk (x.1, x.2 0) = x := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp [mk, Fin.fin_one_eq_zero i]

theorem eq_mk_iff {x : Out A} {p : Pt A} : x = mk p ↔ x.1 = p.1 ∧ x.2 0 = p.2 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    rw [← mk_pp x, h1, h2]

theorem mk_inj {p q : Pt A} (h : (mk p : Out A) = mk q) : p = q := by
  have := eq_mk_iff.mp h
  exact Prod.ext this.1 this.2

end VM
