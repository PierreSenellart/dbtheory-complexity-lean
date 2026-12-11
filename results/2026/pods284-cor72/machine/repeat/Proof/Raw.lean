import Proof.BoundInst
import Spec

/-!
# The queried instances as raw data

The instances `qInst` are rebuilt from plain tuples (`rawInst`), with each atom of `Q` replaced by
a constant template (`tmpl`): this is the form whose polynomial-time computability is certified.
-/

namespace Problem

open Finset Cslib.Logic.PL Turing.MultiTapeTM

/-- A fact as a pair. -/
def toFact (p : ℕ × List ℚ) : Fact := ⟨p.1, p.2⟩

/-- An instance as nested pairs. -/
def toInst (ri : List (ℕ × List ℚ) × (List (ℕ × List ℚ) × (ℕ × List ℚ))) : Instance :=
  ⟨ri.1.map toFact, ri.2.1.map toFact, toFact ri.2.2⟩

/-- The encoding of raw facts. -/
abbrev encRawFact : ℕ × List ℚ ↪ List Bool := encPair encNat (encList encRat)

/-- The encoding of raw instances. -/
abbrev encRawInst : List (ℕ × List ℚ) × (List (ℕ × List ℚ) × (ℕ × List ℚ)) ↪ List Bool :=
  encPair (encList encRawFact) (encPair (encList encRawFact) encRawFact)

theorem encList_encFact_map (l : List (ℕ × List ℚ)) :
    encList Spec.encFact (l.map toFact) = encList encRawFact l := by
  change (l.map toFact).flatMap _ = l.flatMap _
  rw [List.flatMap_map]
  rfl

theorem enc_toInst (ri : List (ℕ × List ℚ) × (List (ℕ × List ℚ) × (ℕ × List ℚ))) :
    Spec.enc (toInst ri) = encRawInst ri := by
  change encPair (encList Spec.encFact) (encPair (encList Spec.encFact) Spec.encFact)
    (ri.1.map toFact, (ri.2.1.map toFact, toFact ri.2.2)) = _
  simp only [encPair_apply, encList_encFact_map]
  rfl

/-! ### Templates of atoms -/

/-- The code of a term: `(kind, constant, shift)`, where the kind is `0` for a constant, `1`
for `x`, `2` for `y` and `3` for another variable, and the shift is `1` at `x_i`. -/
def tcode (x y xi : ℕ) : Term → ℕ × ℚ × ℚ
  | .var v => (if v = x then 1 else if v = y then 2 else 3, 0, if v = xi then 1 else 0)
  | .const c => (0, c, 0)

/-- The value of a coded term under `x ↦ u`, `y ↦ w`, shifted by `sh` at `x_i`. -/
def val (e : ℕ × ℚ × ℚ) (u w sh : ℚ) : ℚ :=
  (if e.1 = 0 then e.2.1 else if e.1 = 1 then u else if e.1 = 2 then w else 0) + e.2.2 * sh

section

variable {P : Param} (pt : Pattern P.query)

/-- The template of an atom. -/
def tmpl (a : Atom) : List (ℕ × ℚ × ℚ) := a.args.map (tcode pt.x pt.y P.xi)

/-- A grounded atom, as a raw fact. -/
def rawGround (a : Atom) (u w sh : ℚ) : ℕ × List ℚ :=
  (a.rel, (tmpl pt a).map fun e => val e u w sh)

theorem val_tcode (t : Term) (u w sh : ℚ) :
    val (tcode pt.x pt.y P.xi t) u w sh =
      t.eval (fun v => pt.g u w v + if v = P.xi then sh else 0) := by
  cases t with
  | var v =>
    simp only [tcode, val, Term.eval, Pattern.g]
    split_ifs <;> simp_all
  | const c => simp [tcode, val, Term.eval]

theorem toFact_rawGround_zero (a : Atom) (u w : ℚ) :
    toFact (rawGround pt a u w 0) = a.ground (pt.g u w) := by
  simp only [toFact, rawGround, tmpl, List.map_map, Atom.ground, Fact.mk.injEq, true_and]
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, val_tcode]
  congr 1
  funext v; split_ifs <;> simp

theorem toFact_rawGround_one {a : Atom} (ha : a ∈ P.query.body) (u w : ℚ) :
    toFact (rawGround pt a u w 1) = P.shiftFact (a.ground (pt.g u w)) := by
  rw [P.shiftFact_ground ha]
  simp only [toFact, rawGround, tmpl, List.map_map, Atom.ground, Fact.mk.injEq, true_and]
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, val_tcode]
  congr 1
  funext v; simp only [bump]; split_ifs <;> simp

/-- The other atoms, as relation names and templates. -/
def othersT : List (ℕ × List (ℕ × ℚ × ℚ)) := pt.others.map fun β => (β.rel, tmpl pt β)

/-- **The queried instance, as raw data.** -/
def rawInst (φ : CNF ℕ) (r : ℕ) (s : Bool) :
    List (ℕ × List ℚ) × (List (ℕ × List ℚ) × (ℕ × List ℚ)) :=
  let sh : ℚ := if s then 1 else 0
  ((xsOf φ).map (fun u => rawGround pt pt.ax u 0 sh) ++
      (0 :: (ybOf φ ++ fbOf r)).map (fun w => rawGround pt pt.ay 0 w sh),
    (rawGround pt pt.ax 0 0 sh ::
      (othersT pt).flatMap (fun bt => (edgesOf φ r).map fun e =>
        (bt.1, bt.2.map fun c => val c e.1 e.2 sh)),
      rawGround pt pt.ay 0 0 sh))

theorem toInst_rawInst (φ : CNF ℕ) (r : ℕ) (s : Bool) :
    toInst (rawInst pt φ r s) = qInst pt φ r s := by
  have hedges : ∀ sh : ℚ, ((othersT pt).flatMap (fun bt => (edgesOf φ r).map fun e =>
      (bt.1, bt.2.map fun c => val c e.1 e.2 sh))) =
      pt.others.flatMap (fun β => (edgesOf φ r).map fun e => rawGround pt β e.1 e.2 sh) := by
    intro sh
    simp only [othersT, List.flatMap_map, rawGround]
  cases s
  · simp only [rawInst, Bool.false_eq_true, if_false, toInst, qInst, BInput.inst, cnfInput,
      hedges, List.map_append, List.map_map, List.map_cons, List.map_flatMap]
    simp only [Function.comp_def, toFact_rawGround_zero]
    rfl
  · simp only [rawInst, if_true, toInst, qInst, shiftInst, BInput.inst, cnfInput,
      hedges, List.map_append, List.map_map, List.map_cons, List.map_flatMap]
    simp only [Function.comp_def, toFact_rawGround_one pt pt.ax_mem,
      toFact_rawGround_one pt pt.ay_mem]
    simp only [Instance.mk.injEq, Pattern.Rf, Pattern.Tf, Pattern.edgeFacts, List.map_flatMap,
      List.map_map, List.cons.injEq, true_and, and_true]
    refine List.flatMap_congr fun β hβ => ?_
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp_apply]
    exact toFact_rawGround_one pt (pt.mem_others.1 hβ).1 _ _

end

end Problem
