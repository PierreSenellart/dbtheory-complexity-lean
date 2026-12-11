import Proof.Data
import Proof.Ded

/-!
# Semantics of the built instance: basic computations

Unfolding of the atoms (`atomOf_*`, by `rfl`), the values of constants, the ground
`W`-atoms, the ground facts `Dfacts`, the decomposition of `LhsHolds` into the facts and
the body conditions (`BodyHolds`), and the rows of each table.
-/

namespace Proof

open DescriptiveComplexity Problem

set_option linter.unusedSectionVars false

section Unfold

variable {A : Type} [LinearOrder A] [Fintype A]

/-- The canonical tuple with one coordinate. -/
def c1 (m0 : A) (a : A) : Fin 4 → A := ![a, m0, m0, m0]
/-- The canonical tuple with three coordinates. -/
def c3 (m0 : A) (x y z : A) : Fin 4 → A := ![x, y, z, m0]
/-- The tuple with four coordinates. -/
def c4 (x y z w : A) : Fin 4 → A := ![x, y, z, w]

@[simp] theorem mkName_s0 (m0 : A) (c : Fin 4 → A) : mkName m0 s0 c = zc m0 := rfl
@[simp] theorem mkName_s1 (m0 : A) (d : Fin 4) (c : Fin 4 → A) :
    mkName m0 (s1 d) c = c1 m0 (c d) := by
  funext i; fin_cases i <;> rfl
@[simp] theorem mkName_s3 (m0 : A) (c : Fin 4 → A) :
    mkName m0 s3 c = c3 m0 (c 0) (c 1) (c 2) := by
  funext i; fin_cases i <;> rfl
@[simp] theorem mkName_s4 (m0 : A) (c : Fin 4 → A) : mkName m0 s4 c = c := by
  funext i; fin_cases i <;> rfl

@[simp] theorem mkT_tv (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (v : VN) (s : Fin 4 → CS)
    (c : Fin 4 → A) : mkT m0 N (tv v s) c = .var (N (.var v) (mkName m0 s c)) := rfl
@[simp] theorem mkT_tel (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (s : Fin 4 → CS)
    (c : Fin 4 → A) : mkT m0 N (tel s) c = .const (N .el (mkName m0 s c)) := rfl
@[simp] theorem mkT_tsp (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (x : Spc)
    (c : Fin 4 → A) : mkT m0 N (tsp x) c = .const (N (.sp x) (zc m0)) := rfl
@[simp] theorem mkT_tb (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (b : Bool)
    (c : Fin 4 → A) : mkT m0 N (tb b) c = .const (N (.sp (.bit b)) (zc m0)) := rfl

@[simp] theorem c1_apply_zero (m0 a : A) : c1 m0 a 0 = a := rfl
@[simp] theorem c3_apply_zero (m0 x y z : A) : c3 m0 x y z 0 = x := rfl
@[simp] theorem c3_apply_one (m0 x y z : A) : c3 m0 x y z 1 = y := rfl
@[simp] theorem c3_apply_two (m0 x y z : A) : c3 m0 x y z 2 = z := rfl
@[simp] theorem c4_apply_zero (x y z w : A) : c4 x y z w 0 = x := rfl
@[simp] theorem c4_apply_one (x y z w : A) : c4 x y z w 1 = y := rfl
@[simp] theorem c4_apply_two (x y z w : A) : c4 x y z w 2 = z := rfl
@[simp] theorem c4_apply_three (x y z w : A) : c4 x y z w 3 = w := rfl

@[simp] theorem update_zc (m0 a : A) : Function.update (zc m0) 0 a = c1 m0 a := by
  funext i; fin_cases i <;> rfl
@[simp] theorem update_c1 (m0 a b : A) : Function.update (c1 m0 a) 0 b = c1 m0 b := by
  funext i; fin_cases i <;> rfl
@[simp] theorem update_c3 (m0 x y z w : A) : Function.update (c3 m0 x y z) 3 w = c4 x y z w := by
  funext i; fin_cases i <;> rfl

theorem c1_injective (m0 : A) : Function.Injective (c1 m0) := fun a b h => congrFun h 0

@[simp] theorem c1_inj (m0 a b : A) : c1 m0 a = c1 m0 b ↔ a = b := (c1_injective m0).eq_iff

@[simp] theorem c3_inj (m0 x y z x' y' z' : A) :
    c3 m0 x y z = c3 m0 x' y' z' ↔ x = x' ∧ y = y' ∧ z = z' := by
  constructor
  · intro h; exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

@[simp] theorem c4_inj (x y z w x' y' z' w' : A) :
    c4 x y z w = c4 x' y' z' w' ↔ x = x' ∧ y = y' ∧ z = z' ∧ w = w' := by
  constructor
  · intro h; exact ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

theorem zc_eq (m0 : A) : (fun _ : Fin 4 => m0) = zc m0 := rfl

theorem atomOf_fW (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.fW) c = ⟨N (.pred (.W)) (zc m0),
      [mkT m0 N (tsp (.mode .top)) c, mkT m0 N (tel s0) c, mkT m0 N (tel s0) c] ++
      List.ofFn (fun k : Fin (Fintype.card A) =>
        mkT m0 N (tel s0) (Function.update c 0 (ordE A k)))⟩ := rfl

theorem atomOf_fCase (k : Kase) (m : Mode) (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.fCase k m) c = ⟨N (.pred (.caseT)) (zc m0),
      [mkT m0 N (tsp (.kase k)) c, mkT m0 N (tsp (.mode m)) c, mkT m0 N (tel (s1 0)) c]⟩ := rfl

theorem atomOf_fKF (k : Kase) (m : Mode) (g : Bool) (gu : Bool) (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.fKF k m g gu) c = ⟨N (.pred (.kf)) (zc m0),
      [mkT m0 N (tsp (.kase k)) c, mkT m0 N (tsp (.mode m)) c, mkT m0 N (tb g) c, mkT m0 N (tb gu) c]⟩ := rfl

theorem atomOf_fEq (e : Bool) (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.fEq e) c = ⟨N (.pred (.eq)) (zc m0),
      [mkT m0 N (tel (s1 0)) c, mkT m0 N (tel (s1 1)) c, mkT m0 N (tb e) c]⟩ := rfl

theorem atomOf_fUpd (f : Bool) (e : Bool) (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.fUpd f e) c = ⟨N (.pred (.upd)) (zc m0),
      [mkT m0 N (tb f) c, mkT m0 N (tb e) c, mkT m0 N (tel (s1 0)) c, mkT m0 N (tel (s1 1)) c, mkT m0 N (tel (s1 2)) c]⟩ := rfl

theorem atomOf_fSV (s : Sel3) (k : Kase) (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.fSV s k) c = ⟨N (.pred (.sv s)) (zc m0),
      [mkT m0 N (tsp (.kase k)) c, mkT m0 N (tel (s1 0)) c, mkT m0 N (tel (s1 1)) c, mkT m0 N (tel (s1 2)) c]⟩ := rfl

theorem atomOf_fAI (g : Bool) (b : Bool) (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.fAI g b) c = ⟨N (.pred (.ai)) (zc m0),
      [mkT m0 N (tb g) c, mkT m0 N (tel (s1 0)) c, mkT m0 N (tel (s1 1)) c, mkT m0 N (tel (s1 2)) c, mkT m0 N (tb b) c]⟩ := rfl

theorem atomOf_fStOK (g : Bool) (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.fStOK g) c = ⟨N (.pred (.stok)) (zc m0),
      [mkT m0 N (tb g) c, mkT m0 N (tel (s1 0)) c, mkT m0 N (tel (s1 1)) c, mkT m0 N (tel (s1 2)) c]⟩ := rfl

theorem atomOf_fMB (b : Bool) (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.fMB b) c = ⟨N (.pred (.mb)) (zc m0),
      [mkT m0 N (tel (s1 0)) c, mkT m0 N (tel (s1 1)) c, mkT m0 N (tel (s1 2)) c, mkT m0 N (tb b) c]⟩ := rfl

theorem atomOf_fA2 (x : Bool) (y : Bool) (z : Bool) (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.fA2 x y z) c = ⟨N (.pred (.a2)) (zc m0),
      [mkT m0 N (tb x) c, mkT m0 N (tb y) c, mkT m0 N (tb z) c]⟩ := rfl

theorem atomOf_fMI (f : Bool) (m : Mode) (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.fMI f m) c = ⟨N (.pred (.mi)) (zc m0),
      [mkT m0 N (tb f) c, mkT m0 N (tsp (.mode m)) c]⟩ := rfl

theorem atomOf_bS (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.bS) c = ⟨N (.pred (.W)) (zc m0),
      [mkT m0 N (tv .sM s0) c, mkT m0 N (tv .sQ s0) c, mkT m0 N (tv .sH s0) c] ++
      List.ofFn (fun k : Fin (Fintype.card A) =>
        mkT m0 N (tv .sC (s1 0)) (Function.update c 0 (ordE A k)))⟩ := rfl

theorem atomOf_bWi (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.bWi) c = ⟨N (.pred (.W)) (zc m0),
      [mkT m0 N (tv .wM s3) c, mkT m0 N (tv .wQ s3) c, mkT m0 N (tv .wH s3) c] ++
      List.ofFn (fun k : Fin (Fintype.card A) =>
        mkT m0 N (tv .wC s4) (Function.update c 3 (ordE A k)))⟩ := rfl

theorem atomOf_bCase (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.bCase) c = ⟨N (.pred (.caseT)) (zc m0),
      [mkT m0 N (tv .kK s0) c, mkT m0 N (tv .uM s0) c, mkT m0 N (tv .uQ s0) c]⟩ := rfl

theorem atomOf_bKF (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.bKF) c = ⟨N (.pred (.kf)) (zc m0),
      [mkT m0 N (tv .kK s0) c, mkT m0 N (tv .sM s0) c, mkT m0 N (tv .gX s0) c, mkT m0 N (tv .gU s0) c]⟩ := rfl

theorem atomOf_bEq (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.bEq) c = ⟨N (.pred (.eq)) (zc m0),
      [mkT m0 N (tv .uH s0) c, mkT m0 N (tel (s1 0)) c, mkT m0 N (tv .E (s1 0)) c]⟩ := rfl

theorem atomOf_bRd (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.bRd) c = ⟨N (.pred (.upd)) (zc m0),
      [mkT m0 N (tb true) c, mkT m0 N (tv .E (s1 0)) c, mkT m0 N (tv .Sr s0) c, mkT m0 N (tv .uC (s1 0)) c, mkT m0 N (tv .Sr s0) c]⟩ := rfl

theorem atomOf_bNx (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.bNx) c = ⟨N (.pred (.upd)) (zc m0),
      [mkT m0 N (tb true) c, mkT m0 N (tv .E (s1 0)) c, mkT m0 N (tv .uC (s1 0)) c, mkT m0 N (tv .Sw s0) c, mkT m0 N (tv .Nx (s1 0)) c]⟩ := rfl

theorem atomOf_bSVq (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.bSVq) c = ⟨N (.pred (.sv .q)) (zc m0),
      [mkT m0 N (tv .kK s0) c, mkT m0 N (tel s0) c, mkT m0 N (tv .Qd s0) c, mkT m0 N (tv .sQ s0) c]⟩ := rfl

theorem atomOf_bSVh (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.bSVh) c = ⟨N (.pred (.sv .h)) (zc m0),
      [mkT m0 N (tv .kK s0) c, mkT m0 N (tel s0) c, mkT m0 N (tv .Hd s0) c, mkT m0 N (tv .sH s0) c]⟩ := rfl

theorem atomOf_bSVc (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.bSVc) c = ⟨N (.pred (.sv .c)) (zc m0),
      [mkT m0 N (tv .kK s0) c, mkT m0 N (tel (s1 0)) c, mkT m0 N (tv .Nx (s1 0)) c, mkT m0 N (tv .sC (s1 0)) c]⟩ := rfl

theorem atomOf_bAIx (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.bAIx) c = ⟨N (.pred (.ai)) (zc m0),
      [mkT m0 N (tv .gX s0) c, mkT m0 N (tv .T s0) c, mkT m0 N (tv .uQ s0) c, mkT m0 N (tv .Sr s0) c, mkT m0 N (tv .gX s0) c]⟩ := rfl

theorem atomOf_bStOK (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.bStOK) c = ⟨N (.pred (.stok)) (zc m0),
      [mkT m0 N (tv .gX s0) c, mkT m0 N (tv .T s0) c, mkT m0 N (tv .Qd s0) c, mkT m0 N (tv .Sw s0) c]⟩ := rfl

theorem atomOf_bMBx (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.bMBx) c = ⟨N (.pred (.mb)) (zc m0),
      [mkT m0 N (tv .T s0) c, mkT m0 N (tv .uH s0) c, mkT m0 N (tv .Hd s0) c, mkT m0 N (tv .bX s0) c]⟩ := rfl

theorem atomOf_bA2x (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.bA2x) c = ⟨N (.pred (.a2)) (zc m0),
      [mkT m0 N (tv .gX s0) c, mkT m0 N (tv .bX s0) c, mkT m0 N (tv .gX s0) c]⟩ := rfl

theorem atomOf_bAIi (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.bAIi) c = ⟨N (.pred (.ai)) (zc m0),
      [mkT m0 N (tv .gU s0) c, mkT m0 N (tel (s1 0)) c, mkT m0 N (tv .uQ s0) c, mkT m0 N (tv .Sr s0) c, mkT m0 N (tv .ai s3) c]⟩ := rfl

theorem atomOf_bMBi (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.bMBi) c = ⟨N (.pred (.mb)) (zc m0),
      [mkT m0 N (tel (s1 0)) c, mkT m0 N (tv .uH s0) c, mkT m0 N (tv .Hi s3) c, mkT m0 N (tv .bm s3) c]⟩ := rfl

theorem atomOf_bA2i (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.bA2i) c = ⟨N (.pred (.a2)) (zc m0),
      [mkT m0 N (tv .ai s3) c, mkT m0 N (tv .bm s3) c, mkT m0 N (tv .fi s3) c]⟩ := rfl

theorem atomOf_bMIi (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.bMIi) c = ⟨N (.pred (.mi)) (zc m0),
      [mkT m0 N (tv .fi s3) c, mkT m0 N (tv .wM s3) c]⟩ := rfl

theorem atomOf_bUQi (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.bUQi) c = ⟨N (.pred (.upd)) (zc m0),
      [mkT m0 N (tv .fi s3) c, mkT m0 N (tb false) c, mkT m0 N (tel (s1 1)) c, mkT m0 N (tel (s1 1)) c, mkT m0 N (tv .wQ s3) c]⟩ := rfl

theorem atomOf_bUHi (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.bUHi) c = ⟨N (.pred (.upd)) (zc m0),
      [mkT m0 N (tv .fi s3) c, mkT m0 N (tb false) c, mkT m0 N (tv .Hi s3) c, mkT m0 N (tv .Hi s3) c, mkT m0 N (tv .wH s3) c]⟩ := rfl

theorem atomOf_bUCi (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.bUCi) c = ⟨N (.pred (.upd)) (zc m0),
      [mkT m0 N (tv .fi s3) c, mkT m0 N (tv .E (s1 3)) c, mkT m0 N (tv .uC (s1 3)) c, mkT m0 N (tel (s1 2)) c, mkT m0 N (tv .wC s4) c]⟩ := rfl

theorem atomOf_hU (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.hU) c = ⟨N (.pred (.W)) (zc m0),
      [mkT m0 N (tv .uM s0) c, mkT m0 N (tv .uQ s0) c, mkT m0 N (tv .uH s0) c] ++
      List.ofFn (fun k : Fin (Fintype.card A) =>
        mkT m0 N (tv .uC (s1 0)) (Function.update c 0 (ordE A k)))⟩ := rfl

theorem atomOf_hG (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (c : Fin 4 → A) :
    atomOf m0 N (.hG) c = ⟨N (.pred (.W)) (zc m0),
      [mkT m0 N (tsp (.mode .ini)) c, mkT m0 N (tel s0) c, mkT m0 N (tel s0) c] ++
      List.ofFn (fun k : Fin (Fintype.card A) =>
        mkT m0 N (tel s0) (Function.update c 0 (ordE A k)))⟩ := rfl


end Unfold

end Proof
