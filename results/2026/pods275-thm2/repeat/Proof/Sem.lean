import Proof.Mono

/-!
# Explicit semantics of each monomial tag
-/

namespace Proof

open Problem DescriptiveComplexity FinSat

section Sem

variable {A : Type} [FirstOrder.Language.finsat.Structure A] (a0 : A) (els : List A)
  (rn : Sym A → ℕ) (D : Str)

/-- The environment read on the `X` variables. -/
def xv (f : RK × A → D.Dom) : A → D.Dom := fun a => f (.X, a)

omit [FirstOrder.Language.finsat.Structure A] in
theorem forall_imp_eq_param (P : A → Prop) (c : Prop) : (∀ b, c → b = a0 → P b) ↔ (c → P a0) :=
  ⟨fun h hc => h a0 hc rfl, fun h b hc hb => hb ▸ h hc⟩

theorem main_iff (t : MT) (ii : Fin 5 → A) (f : RK × A → D.Dom) :
    (∀ ak, isMain ak → ∀ b, aex a0 t ak ii b → (mkAtom a0 els rn t ak ii b).HoldsF D f) ↔
      (kinds t .mT = true → D.rel (rn (asym t .mT ii))
        (els.map (fun p => f (aarg a0 t .mT ii a0 p)))) ∧
      (kinds t .mTc = true → D.rel (rn (asym t .mTc ii))
        (els.map (fun p => f (aarg a0 t .mTc ii a0 p)))) ∧
      (kinds t .mSel = true → D.rel (rn (asym t .mSel ii))
        (els.map (fun p => f (aarg a0 t .mSel ii a0 p)) ++ [f (.Y, a0)])) ∧
      (kinds t .mSel2 = true → D.rel (rn (asym t .mSel2 ii))
        (els.map (fun p => f (aarg a0 t .mSel2 ii a0 p)) ++ [f (.Y2, a0)])) ∧
      (kinds t .mR = true → D.rel (rn (asym t .mR ii))
        (els.map (fun p => f (aarg a0 t .mR ii a0 p)))) := by
  simp only [forall_AK, isMain, true_implies, IsEmpty.forall_iff, true_and, aex, and_imp,
    holdsF_mkAtom, aext, Option.map_none, Option.toList_none, List.append_nil,
    Option.map_some, Option.toList_some, forall_imp_eq_param]

theorem forall_RK (P : RK → Prop) :
    (∀ r, P r) ↔ P .X ∧ P .Y ∧ P .Y2 ∧ P .Z ∧ P .Z0 ∧ P .W :=
  ⟨fun h => ⟨h _, h _, h _, h _, h _, h _⟩, fun h r => by cases r <;> tauto⟩

/-- All `X` variables are in `U`. -/
def Ux (f : RK × A → D.Dom) : Prop := ∀ a, uD els rn D (f (.X, a))

macro "sem_tac" : tactic => `(tactic| (
  rw [holds_mono0, main_iff]
  simp only [Prod.forall, forall_RK, GV, aex, kinds, asym, aarg, selKind, Ux, uD, tD, sD, rD, xv]
  simp
  try tauto))

variable (ii : Fin 5 → A) (f : RK × A → D.Dom)

open Classical in
theorem sem_sAll : (∀ α ∈ mono0 a0 els rn .sAll ii, α.HoldsF D f) ↔
    Ux els rn D f ∧ uD els rn D (f (.Y, a0)) ∧ uD els rn D (f (.Z, a0)) ∧
      sD els rn D .all (ii 0) (ii 0) (ii 0) (fun a => f (.X, a)) (f (.Y, a0)) ∧
      tD els rn D (ii 2) (fun p => f (if p = ii 1 then (.Z, a0) else (.X, p))) := by
  sem_tac

open Classical in
theorem sem_sEq : (∀ α ∈ mono0 a0 els rn .sEq ii, α.HoldsF D f) ↔
    (∀ a, (a ≠ ii 2 ∨ ii 1 = ii 2) → uD els rn D (f (.X, a))) ∧ uD els rn D (f (.Y, a0)) ∧
      sD els rn D .eq (ii 0) (ii 1) (ii 2) (fun p => f (aarg a0 .sEq .mSel ii a0 p))
        (f (.Y, a0)) := by
  sem_tac

open Classical in
theorem sem_bNeg : (∀ α ∈ mono0 a0 els rn .bNeg ii, α.HoldsF D f) ↔
    Ux els rn D f ∧ (∀ a, ¬ HasArgAt (ii 0) a → uD els rn D (f (.W, a))) ∧
      uD els rn D (f (.Y, a0)) ∧
      sD els rn D .neg (ii 0) (ii 1) (ii 0) (fun a => f (.X, a)) (f (.Y, a0)) ∧
      rD els rn D (ii 1) (fun p => f (if HasArgAt (ii 0) p then (.X, argSel (ii 0) p)
        else (.W, p))) := by
  sem_tac

theorem sem_one : (∀ α ∈ mono0 a0 els rn .one ii, α.HoldsF D f) ↔
    True := by
  sem_tac

theorem sem_wfA : (∀ α ∈ mono0 a0 els rn .wfA ii, α.HoldsF D f) ↔
    True := by
  sem_tac

theorem sem_sRoot : (∀ α ∈ mono0 a0 els rn .sRoot ii, α.HoldsF D f) ↔
    Ux els rn D f ∧ tD els rn D (ii 0) (fun a => f (.X, a)) := by
  sem_tac

theorem sem_bRoot : (∀ α ∈ mono0 a0 els rn .bRoot ii, α.HoldsF D f) ↔
    Ux els rn D f := by
  sem_tac

theorem sem_bNode1 : (∀ α ∈ mono0 a0 els rn .bNode1 ii, α.HoldsF D f) ↔
    Ux els rn D f ∧ tD els rn D (ii 0) (fun a => f (.X, a)) := by
  sem_tac

theorem sem_bAnd : (∀ α ∈ mono0 a0 els rn .bAnd ii, α.HoldsF D f) ↔
    Ux els rn D f ∧ uD els rn D (f (.Y, a0)) ∧ sD els rn D .and (ii 0) (ii 0) (ii 0) (fun a => f (.X, a)) (f (.Y, a0)) := by
  sem_tac

theorem sem_sAnd : (∀ α ∈ mono0 a0 els rn .sAnd ii, α.HoldsF D f) ↔
    Ux els rn D f ∧ uD els rn D (f (.Y, a0)) ∧ sD els rn D .and (ii 0) (ii 0) (ii 0) (fun a => f (.X, a)) (f (.Y, a0)) ∧ tD els rn D (ii 1) (fun a => f (.X, a)) := by
  sem_tac

theorem sem_bOr : (∀ α ∈ mono0 a0 els rn .bOr ii, α.HoldsF D f) ↔
    Ux els rn D f ∧ uD els rn D (f (.Y, a0)) ∧ sD els rn D .or (ii 0) (ii 1) (ii 0) (fun a => f (.X, a)) (f (.Y, a0)) := by
  sem_tac

theorem sem_sOr : (∀ α ∈ mono0 a0 els rn .sOr ii, α.HoldsF D f) ↔
    Ux els rn D f ∧ uD els rn D (f (.Y, a0)) ∧ sD els rn D .or (ii 0) (ii 1) (ii 0) (fun a => f (.X, a)) (f (.Y, a0)) ∧ tD els rn D (ii 1) (fun a => f (.X, a)) := by
  sem_tac

theorem sem_bAll : (∀ α ∈ mono0 a0 els rn .bAll ii, α.HoldsF D f) ↔
    Ux els rn D f ∧ uD els rn D (f (.Y, a0)) ∧ uD els rn D (f (.Z, a0)) ∧ sD els rn D .all (ii 0) (ii 0) (ii 0) (fun a => f (.X, a)) (f (.Y, a0)) := by
  sem_tac

theorem sem_bEx : (∀ α ∈ mono0 a0 els rn .bEx ii, α.HoldsF D f) ↔
    Ux els rn D f ∧ uD els rn D (f (.Y, a0)) ∧ sD els rn D .ex (ii 0) (ii 1) (ii 2) (fun a => f (.X, a)) (f (.Y, a0)) := by
  sem_tac

open Classical in
theorem sem_sEx : (∀ α ∈ mono0 a0 els rn .sEx ii, α.HoldsF D f) ↔
    Ux els rn D f ∧ uD els rn D (f (.Y, a0)) ∧ sD els rn D .ex (ii 0) (ii 1) (ii 2) (fun a => f (.X, a)) (f (.Y, a0)) ∧
      tD els rn D (ii 2) (fun p => f (if p = ii 1 then (.Y, a0) else (.X, p))) := by
  sem_tac

theorem sem_bEq : (∀ α ∈ mono0 a0 els rn .bEq ii, α.HoldsF D f) ↔
    Ux els rn D f ∧ uD els rn D (f (.Y, a0)) ∧ sD els rn D .eq (ii 0) (ii 1) (ii 2) (fun a => f (.X, a)) (f (.Y, a0)) := by
  sem_tac

theorem sem_bPos : (∀ α ∈ mono0 a0 els rn .bPos ii, α.HoldsF D f) ↔
    Ux els rn D f ∧ uD els rn D (f (.Y, a0)) ∧ sD els rn D .pos (ii 0) (ii 1) (ii 0) (fun a => f (.X, a)) (f (.Y, a0)) := by
  sem_tac

theorem sem_sPos : (∀ α ∈ mono0 a0 els rn .sPos ii, α.HoldsF D f) ↔
    Ux els rn D f ∧ uD els rn D (f (.Y, a0)) ∧ sD els rn D .pos (ii 0) (ii 1) (ii 0) (fun a => f (.X, a)) (f (.Y, a0)) ∧
      rD els rn D (ii 1) (fun p => f (.X, argSel (ii 0) p)) := by
  sem_tac

open Classical in
theorem sem_bNeq : (∀ α ∈ mono0 a0 els rn .bNeq ii, α.HoldsF D f) ↔
    (∀ a, (a ≠ ii 2 ∨ ii 1 = ii 2) → uD els rn D (f (.X, a))) ∧ uD els rn D (f (.Y, a0)) ∧
      sD els rn D .neq (ii 0) (ii 1) (ii 2) (fun p => f (aarg a0 .bNeq .mSel ii a0 p))
        (f (.Y, a0)) := by
  sem_tac

theorem sem_sNode (k : Kind) (c : Bool) : (∀ α ∈ mono0 a0 els rn (.sNode k c) ii, α.HoldsF D f) ↔
    Ux els rn D f ∧ uD els rn D (f (.Y, a0)) ∧ tD els rn D (ii 0) (fun a => f (.X, a)) ∧
      sD els rn D k (ii 0) (ii 1) (ii 2) (fun a => f (.X, a)) (f (.Y, a0)) := by
  sem_tac

theorem sem_bNode2 (k k' : Kind) :
    (∀ α ∈ mono0 a0 els rn (.bNode2 k k') ii, α.HoldsF D f) ↔
    Ux els rn D f ∧ uD els rn D (f (.Y, a0)) ∧ uD els rn D (f (.Y2, a0)) ∧ tD els rn D (ii 0) (fun a => f (.X, a)) ∧
      sD els rn D k (ii 0) (ii 1) (ii 2) (fun a => f (.X, a)) (f (.Y, a0)) ∧
      sD els rn D k' (ii 0) (ii 3) (ii 4) (fun a => f (.X, a)) (f (.Y2, a0)) := by
  sem_tac

theorem gv_one (v : RK × A) : GV a0 .one ii v ↔ False := by
  obtain ⟨r, b⟩ := v
  cases r <;> simp [GV, aex, kinds]

theorem gv_wfA (v : RK × A) : GV a0 .wfA ii v ↔ False := by
  obtain ⟨r, b⟩ := v
  cases r <;> simp [GV, aex, kinds]

theorem gv_sRoot (v : RK × A) : GV a0 .sRoot ii v ↔ v.1 = .X := by
  obtain ⟨r, b⟩ := v
  cases r <;> simp [GV, aex, kinds]

theorem gv_bRoot (v : RK × A) : GV a0 .bRoot ii v ↔ v.1 = .X := by
  obtain ⟨r, b⟩ := v
  cases r <;> simp [GV, aex, kinds]

theorem gv_bNode1 (v : RK × A) : GV a0 .bNode1 ii v ↔ v.1 = .X := by
  obtain ⟨r, b⟩ := v
  cases r <;> simp [GV, aex, kinds]

theorem gv_sAnd (v : RK × A) : GV a0 .sAnd ii v ↔ v.1 = .X ∨ v = (.Y, a0) := by
  obtain ⟨r, b⟩ := v
  cases r <;> simp [GV, aex, kinds]

theorem gv_bAnd (v : RK × A) : GV a0 .bAnd ii v ↔ v.1 = .X ∨ v = (.Y, a0) := by
  obtain ⟨r, b⟩ := v
  cases r <;> simp [GV, aex, kinds]

theorem gv_sOr (v : RK × A) : GV a0 .sOr ii v ↔ v.1 = .X ∨ v = (.Y, a0) := by
  obtain ⟨r, b⟩ := v
  cases r <;> simp [GV, aex, kinds]

theorem gv_bOr (v : RK × A) : GV a0 .bOr ii v ↔ v.1 = .X ∨ v = (.Y, a0) := by
  obtain ⟨r, b⟩ := v
  cases r <;> simp [GV, aex, kinds]

theorem gv_sEx (v : RK × A) : GV a0 .sEx ii v ↔ v.1 = .X ∨ v = (.Y, a0) := by
  obtain ⟨r, b⟩ := v
  cases r <;> simp [GV, aex, kinds]

theorem gv_bEx (v : RK × A) : GV a0 .bEx ii v ↔ v.1 = .X ∨ v = (.Y, a0) := by
  obtain ⟨r, b⟩ := v
  cases r <;> simp [GV, aex, kinds]

theorem gv_bEq (v : RK × A) : GV a0 .bEq ii v ↔ v.1 = .X ∨ v = (.Y, a0) := by
  obtain ⟨r, b⟩ := v
  cases r <;> simp [GV, aex, kinds]

theorem gv_sPos (v : RK × A) : GV a0 .sPos ii v ↔ v.1 = .X ∨ v = (.Y, a0) := by
  obtain ⟨r, b⟩ := v
  cases r <;> simp [GV, aex, kinds]

theorem gv_bPos (v : RK × A) : GV a0 .bPos ii v ↔ v.1 = .X ∨ v = (.Y, a0) := by
  obtain ⟨r, b⟩ := v
  cases r <;> simp [GV, aex, kinds]

theorem gv_sAll (v : RK × A) : GV a0 .sAll ii v ↔ v.1 = .X ∨ v = (.Y, a0) ∨ v = (.Z, a0) := by
  obtain ⟨r, b⟩ := v
  cases r <;> simp [GV, aex, kinds]

theorem gv_bAll (v : RK × A) : GV a0 .bAll ii v ↔ v.1 = .X ∨ v = (.Y, a0) ∨ v = (.Z, a0) := by
  obtain ⟨r, b⟩ := v
  cases r <;> simp [GV, aex, kinds]

theorem gv_sEq (v : RK × A) : GV a0 .sEq ii v ↔ (v.1 = .X ∧ (v.2 ≠ ii 2 ∨ ii 1 = ii 2)) ∨ v = (.Y, a0) := by
  obtain ⟨r, b⟩ := v
  cases r <;> simp [GV, aex, kinds]

theorem gv_bNeq (v : RK × A) : GV a0 .bNeq ii v ↔ (v.1 = .X ∧ (v.2 ≠ ii 2 ∨ ii 1 = ii 2)) ∨ v = (.Y, a0) := by
  obtain ⟨r, b⟩ := v
  cases r <;> simp [GV, aex, kinds]

theorem gv_bNeg (v : RK × A) : GV a0 .bNeg ii v ↔ v.1 = .X ∨ (v.1 = .W ∧ ¬ HasArgAt (ii 0) v.2) ∨ v = (.Y, a0) := by
  obtain ⟨r, b⟩ := v
  cases r <;> simp [GV, aex, kinds]

theorem gv_sNode (k : Kind) (c : Bool) (v : RK × A) :
    GV a0 (.sNode k c) ii v ↔ v.1 = .X ∨ v = (.Y, a0) := by
  obtain ⟨r, b⟩ := v
  cases r <;> simp [GV, aex, kinds]

theorem gv_bNode2 (k k' : Kind) (v : RK × A) :
    GV a0 (.bNode2 k k') ii v ↔ v.1 = .X ∨ v = (.Y, a0) ∨ v = (.Y2, a0) := by
  obtain ⟨r, b⟩ := v
  cases r <;> simp [GV, aex, kinds]

end Sem

end Proof
