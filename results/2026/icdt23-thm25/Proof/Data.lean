import Spec
import DescriptiveComplexity.Problems.MachineAltSpace

/-!
# The full-ded built from an alternating machine: tags and data

See `Proof/PLAN.md`. Everything here is plain data: the kinds of names (bit positions of the
output structure), the kinds of atoms, the term at each argument position, and the
conditions under which a tagged tuple is an atom (`rowP`) or a name (`nameRow`).
The instance `inst N` is built from a naming function `N`.
-/

namespace Proof

open DescriptiveComplexity

/-- Modes of a `W`-tuple. -/
inductive Mode | top | cfg | ini | g1 | g2
  deriving DecidableEq, Repr

instance : Fintype Mode := ⟨{.top, .cfg, .ini, .g1, .g2}, by intro x; cases x <;> simp⟩

/-- Cases of the rule. -/
inductive Kase | acc | exi | uni | ini | g1 | g2
  deriving DecidableEq, Repr

instance : Fintype Kase := ⟨{.acc, .exi, .uni, .ini, .g1, .g2}, by intro x; cases x <;> simp⟩

/-- Special constants. -/
inductive Spc | mode (m : Mode) | kase (k : Kase) | bit (b : Bool)
  deriving DecidableEq, Fintype, Repr

/-- Selectors of the `SV` tables. -/
inductive Sel3 | q | h | c
  deriving DecidableEq, Repr

instance : Fintype Sel3 := ⟨{.q, .h, .c}, by intro x; cases x <;> simp⟩

/-- Kinds of variables. -/
inductive VN
  | uM | uQ | uH | uC | sM | sQ | sH | sC | wM | wQ | wH | wC
  | kK | gX | gU | Sr | Sw | Qd | Hd | T | bX | E | Nx | ai | bm | fi | Hi
  deriving DecidableEq, Repr

instance : Fintype VN :=
  ⟨{.uM, .uQ, .uH, .uC, .sM, .sQ, .sH, .sC, .wM, .wQ, .wH, .wC,
    .kK, .gX, .gU, .Sr, .Sw, .Qd, .Hd, .T, .bX, .E, .Nx, .ai, .bm, .fi, .Hi},
    by intro x; cases x <;> simp⟩

/-- Predicates. -/
inductive PredT | W | caseT | kf | eq | upd | sv (s : Sel3) | ai | stok | mb | a2 | mi
  deriving DecidableEq, Fintype, Repr

/-- Kinds of names (bit positions). -/
inductive BT | pred (P : PredT) | el | sp (s : Spc) | var (v : VN)
  deriving DecidableEq, Fintype, Repr

/-- Kinds of atoms. -/
inductive AT
  | fW | fCase (k : Kase) (m : Mode) | fKF (k : Kase) (m : Mode) (g gu : Bool) | fEq (e : Bool)
  | fUpd (f e : Bool) | fSV (s : Sel3) (k : Kase) | fAI (g b : Bool) | fStOK (g : Bool)
  | fMB (b : Bool) | fA2 (x y z : Bool) | fMI (f : Bool) (m : Mode)
  | bS | bWi | bCase | bKF | bEq | bRd | bNx | bSVq | bSVh | bSVc | bAIx | bStOK | bMBx | bA2x
  | bAIi | bMBi | bA2i | bMIi | bUQi | bUHi | bUCi
  | hU | hG
  deriving DecidableEq, Fintype, Repr

/-- Sources of the coordinates of a name. -/
inductive CS | co (d : Fin 4) | mn
  deriving DecidableEq, Repr

/-- The term at an argument position: variable or constant, kind of name, and the
coordinates of the name. -/
structure TS where
  isVar : Bool
  b : BT
  src : Fin 4 → CS

/-- Number of coordinates of a variable. -/
def VN.k : VN → ℕ
  | .uC | .sC | .E | .Nx => 1
  | .wM | .wQ | .wH | .ai | .bm | .fi | .Hi => 3
  | .wC => 4
  | _ => 0

/-- Variables indexed by a triple. -/
def VN.tri : VN → Bool
  | .wM | .wQ | .wH | .wC | .ai | .bm | .fi | .Hi => true
  | _ => false

/-- Number of coordinates of a name. -/
def BT.k : BT → ℕ
  | .el => 1
  | .var v => v.k
  | _ => 0

/-- Atoms of the right-hand side. -/
def AT.rhs : AT → Bool
  | .hU | .hG => true
  | _ => false

/-- The predicate of an atom. -/
def AT.pred : AT → PredT
  | .fW | .bS | .bWi | .hU | .hG => .W
  | .fCase _ _ | .bCase => .caseT
  | .fKF _ _ _ _ | .bKF => .kf
  | .fEq _ | .bEq => .eq
  | .fUpd _ _ | .bRd | .bNx | .bUQi | .bUHi | .bUCi => .upd
  | .fSV s _ => .sv s
  | .bSVq => .sv .q
  | .bSVh => .sv .h
  | .bSVc => .sv .c
  | .fAI _ _ | .bAIx | .bAIi => .ai
  | .fStOK _ | .bStOK => .stok
  | .fMB _ | .bMBx | .bMBi => .mb
  | .fA2 _ _ _ | .bA2x | .bA2i => .a2
  | .fMI _ _ | .bMIi => .mi

/-- Number of fixed argument positions of the atoms of a predicate. -/
def PredT.nFix : PredT → ℕ
  | .W => 3
  | .caseT => 3
  | .kf => 4
  | .eq => 3
  | .upd => 5
  | .sv _ => 4
  | .ai => 5
  | .stok => 4
  | .mb => 4
  | .a2 => 3
  | .mi => 2

/-- Number of coordinates of an atom. -/
def AT.k : AT → ℕ
  | .fCase _ _ => 1
  | .fEq _ => 2
  | .fUpd _ _ | .fSV _ _ | .fAI _ _ | .fStOK _ | .fMB _ => 3
  | .bWi | .bAIi | .bMBi | .bA2i | .bMIi | .bUQi | .bUHi => 3
  | .bEq | .bRd | .bNx | .bSVc => 1
  | .bUCi => 4
  | _ => 0

/-- The coordinate of the cell of a cell argument position. -/
def AT.cellIdx : AT → Fin 4
  | .bWi => 3
  | _ => 0

/-- All coordinates from a minimum. -/
def s0 : Fin 4 → CS := fun _ => .mn
/-- One coordinate. -/
def s1 (d : Fin 4) : Fin 4 → CS := ![.co d, .mn, .mn, .mn]
/-- Three coordinates. -/
def s3 : Fin 4 → CS := ![.co 0, .co 1, .co 2, .mn]
/-- Four coordinates. -/
def s4 : Fin 4 → CS := ![.co 0, .co 1, .co 2, .co 3]

/-- A variable. -/
def tv (v : VN) (s : Fin 4 → CS) : TS := ⟨true, .var v, s⟩
/-- An element constant. -/
def tel (s : Fin 4 → CS) : TS := ⟨false, .el, s⟩
/-- A special constant. -/
def tsp (x : Spc) : TS := ⟨false, .sp x, s0⟩
/-- A bit constant. -/
def tb (b : Bool) : TS := tsp (.bit b)

/-- The terms at the fixed argument positions. -/
def AT.col : (a : AT) → Fin a.pred.nFix → TS
  | .fW => ![tsp (.mode .top), tel s0, tel s0]
  | .fCase k m => ![tsp (.kase k), tsp (.mode m), tel (s1 0)]
  | .fKF k m g gu => ![tsp (.kase k), tsp (.mode m), tb g, tb gu]
  | .fEq e => ![tel (s1 0), tel (s1 1), tb e]
  | .fUpd f e => ![tb f, tb e, tel (s1 0), tel (s1 1), tel (s1 2)]
  | .fSV _ k => ![tsp (.kase k), tel (s1 0), tel (s1 1), tel (s1 2)]
  | .fAI g b => ![tb g, tel (s1 0), tel (s1 1), tel (s1 2), tb b]
  | .fStOK g => ![tb g, tel (s1 0), tel (s1 1), tel (s1 2)]
  | .fMB b => ![tel (s1 0), tel (s1 1), tel (s1 2), tb b]
  | .fA2 x y z => ![tb x, tb y, tb z]
  | .fMI f m => ![tb f, tsp (.mode m)]
  | .bS => ![tv .sM s0, tv .sQ s0, tv .sH s0]
  | .bWi => ![tv .wM s3, tv .wQ s3, tv .wH s3]
  | .bCase => ![tv .kK s0, tv .uM s0, tv .uQ s0]
  | .bKF => ![tv .kK s0, tv .sM s0, tv .gX s0, tv .gU s0]
  | .bEq => ![tv .uH s0, tel (s1 0), tv .E (s1 0)]
  | .bRd => ![tb true, tv .E (s1 0), tv .Sr s0, tv .uC (s1 0), tv .Sr s0]
  | .bNx => ![tb true, tv .E (s1 0), tv .uC (s1 0), tv .Sw s0, tv .Nx (s1 0)]
  | .bSVq => ![tv .kK s0, tel s0, tv .Qd s0, tv .sQ s0]
  | .bSVh => ![tv .kK s0, tel s0, tv .Hd s0, tv .sH s0]
  | .bSVc => ![tv .kK s0, tel (s1 0), tv .Nx (s1 0), tv .sC (s1 0)]
  | .bAIx => ![tv .gX s0, tv .T s0, tv .uQ s0, tv .Sr s0, tv .gX s0]
  | .bStOK => ![tv .gX s0, tv .T s0, tv .Qd s0, tv .Sw s0]
  | .bMBx => ![tv .T s0, tv .uH s0, tv .Hd s0, tv .bX s0]
  | .bA2x => ![tv .gX s0, tv .bX s0, tv .gX s0]
  | .bAIi => ![tv .gU s0, tel (s1 0), tv .uQ s0, tv .Sr s0, tv .ai s3]
  | .bMBi => ![tel (s1 0), tv .uH s0, tv .Hi s3, tv .bm s3]
  | .bA2i => ![tv .ai s3, tv .bm s3, tv .fi s3]
  | .bMIi => ![tv .fi s3, tv .wM s3]
  | .bUQi => ![tv .fi s3, tb false, tel (s1 1), tel (s1 1), tv .wQ s3]
  | .bUHi => ![tv .fi s3, tb false, tv .Hi s3, tv .Hi s3, tv .wH s3]
  | .bUCi => ![tv .fi s3, tv .E (s1 3), tv .uC (s1 3), tel (s1 2), tv .wC s4]
  | .hU => ![tv .uM s0, tv .uQ s0, tv .uH s0]
  | .hG => ![tsp (.mode .ini), tel s0, tel s0]

/-- The term at the cell argument positions (of `W`-atoms). -/
def AT.cellCol : AT → TS
  | .bS => tv .sC (s1 0)
  | .bWi => tv .wC s4
  | .hU => tv .uC (s1 0)
  | _ => tel s0

section Machine

variable {A : Type} (M : ATMData A)

/-- The move of the head by a transition. -/
def Move (τ h h' : A) : Prop :=
  (M.Right τ ∧ SuccPos M.Le M.Posn h h') ∨ (¬M.Right τ ∧ SuccPos M.Le M.Posn h' h)

/-- A triple `(τ, q', s')` that may give a successor. -/
def Ok3 (τ q s : A) : Prop := M.Tr τ ∧ M.Dst τ q ∧ M.Write τ s

/-- The rows of `CaseT`. -/
def caseRow : Kase → Mode → A → Prop
  | .acc, .cfg, q => M.Acc q
  | .exi, .cfg, q => M.Blk 0 q
  | .uni, .cfg, q => M.Blk 1 q
  | .ini, .ini, _ => True
  | .g1, .g1, _ => True
  | .g2, .g2, _ => True
  | _, _, _ => False

/-- The rows of `KF`. -/
def kfRow : Kase → Mode → Bool → Bool → Prop
  | .acc, m, g, gu => m = .top ∧ g = false ∧ gu = false
  | .exi, m, g, gu => m = .cfg ∧ g = true ∧ gu = false
  | .uni, m, g, gu => m = .cfg ∧ g = true ∧ gu = true
  | .ini, m, g, gu => m = .cfg ∧ g = false ∧ gu = false
  | .g1, m, g, gu => m = .top ∧ g = false ∧ gu = false
  | .g2, m, g, gu => m = .g1 ∧ g = false ∧ gu = false

/-- The initial condition of the `SV` tables. -/
def initRow : Sel3 → A → A → Prop
  | .q, _, z => M.Start z
  | .h, _, z => MinPos M.Le M.Posn z
  | .c, p, z => M.InitTape p z

/-- The rows of `SV`. -/
def svRow (m0 : A) (s : Sel3) : Kase → A → A → A → Prop
  | .acc, _, _, z => z = m0
  | .g1, _, _, z => z = m0
  | .exi, _, x, z => z = x
  | .uni, _, x, z => z = x
  | .ini, p, _, z => initRow M s p z
  | .g2, _, _, _ => True

/-- The condition on the coordinates of an atom. -/
def rowP (m0 : A) (gOK : Prop) : AT → (Fin 4 → A) → Prop
  | .fCase k m, c => caseRow M k m (c 0)
  | .fKF k m g gu, _ => kfRow k m g gu
  | .fEq e, c => (e = true ↔ c 0 = c 1)
  | .fUpd f e, c => c 2 = if f then (if e then c 1 else c 0) else m0
  | .fSV s k, c => svRow M m0 s k (c 0) (c 1) (c 2)
  | .fAI g b, c => (b = true ↔ (g = true ∧ M.Src (c 0) (c 1) ∧ M.Read (c 0) (c 2)))
  | .fStOK g, c => g = true → Ok3 M (c 0) (c 1) (c 2)
  | .fMB b, c => if b then Move M (c 0) (c 1) (c 2) else ¬∃ h', Move M (c 0) (c 1) h'
  | .fA2 x y z, _ => z = (x && y)
  | .fMI f m, _ => (f = true ∧ m = .cfg) ∨ (f = false ∧ m = .top)
  | .bWi, c | .bAIi, c | .bMBi, c | .bA2i, c | .bMIi, c | .bUQi, c | .bUHi, c | .bUCi, c =>
      Ok3 M (c 0) (c 1) (c 2)
  | .hG, _ => gOK
  | _, _ => True

/-- The condition on the coordinates of a name. -/
def nameRow : BT → (Fin 4 → A) → Prop
  | .var v, c => v.tri = true → Ok3 M (c 0) (c 1) (c 2)
  | _, _ => True

end Machine

section Inst

variable {A : Type} [LinearOrder A] [Fintype A]

/-- The canonical tuple with no coordinate. -/
def zc (m0 : A) : Fin 4 → A := fun _ => m0

/-- One coordinate of a name. -/
def csV (m0 : A) (s : CS) (c : Fin 4 → A) : A :=
  match s with
  | .co e => c e
  | .mn => m0

/-- The coordinates of a name, from the coordinates of the atom or argument position. -/
def mkName (m0 : A) (s : Fin 4 → CS) (c : Fin 4 → A) : Fin 4 → A := fun d => csV m0 (s d) c

/-- The term at an argument position. -/
def mkT (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (t : TS) (c : Fin 4 → A) : Problem.Term :=
  if t.isVar then .var (N t.b (mkName m0 t.src c)) else .const (N t.b (mkName m0 t.src c))

/-- The order isomorphism enumerating the cells. -/
noncomputable def ordE (A : Type) [LinearOrder A] [Fintype A] : Fin (Fintype.card A) ≃o A :=
  Fintype.orderIsoFinOfCardEq A rfl

/-- The atom of an atom element. -/
noncomputable def atomOf (m0 : A) (N : BT → (Fin 4 → A) → ℕ) (a : AT) (c : Fin 4 → A) :
    Problem.Atom :=
  ⟨N (.pred a.pred) (zc m0),
    List.ofFn (fun k : Fin a.pred.nFix => mkT m0 N (a.col k) c) ++
      (if a.pred = .W then
        List.ofFn (fun k : Fin (Fintype.card A) =>
          mkT m0 N a.cellCol (Function.update c a.cellIdx (ordE A k)))
      else [])⟩

variable (M : ATMData A)

/-- Validity of an atom element. -/
def ValidAtom (m0 : A) (gOK : Prop) (a : AT) (c : Fin 4 → A) : Prop :=
  rowP M m0 gOK a c ∧ ∀ d : Fin 4, a.k ≤ d.val → c d = m0

/-- Validity of a name. -/
def ValidName (m0 : A) (b : BT) (c : Fin 4 → A) : Prop :=
  nameRow M b c ∧ ∀ d : Fin 4, b.k ≤ d.val → c d = m0

open Classical in
/-- The atom elements of one side. -/
noncomputable def atomSet (m0 : A) (gOK : Prop) (r : Bool) : Finset (AT × (Fin 4 → A)) :=
  Finset.univ.filter fun x => ValidAtom M m0 gOK x.1 x.2 ∧ x.1.rhs = r

/-- The instance. -/
noncomputable def inst (m0 : A) (gOK : Prop) (N : BT → (Fin 4 → A) → ℕ) : Problem.Instance :=
  ⟨(atomSet M m0 gOK false).toList.map fun x => atomOf m0 N x.1 x.2,
    (atomSet M m0 gOK true).toList.map fun x => atomOf m0 N x.1 x.2⟩

theorem mem_inst_lhs (m0 : A) (gOK : Prop) (N : BT → (Fin 4 → A) → ℕ) (t : Problem.Atom) :
    t ∈ (inst M m0 gOK N).lhs ↔
      ∃ a c, ValidAtom M m0 gOK a c ∧ a.rhs = false ∧ atomOf m0 N a c = t := by
  simp [inst, atomSet, and_assoc]

theorem mem_inst_rhs (m0 : A) (gOK : Prop) (N : BT → (Fin 4 → A) → ℕ) (t : Problem.Atom) :
    t ∈ (inst M m0 gOK N).rhs ↔
      ∃ a c, ValidAtom M m0 gOK a c ∧ a.rhs = true ∧ atomOf m0 N a c = t := by
  simp [inst, atomSet, and_assoc]

end Inst

end Proof
