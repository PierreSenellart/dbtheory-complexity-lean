import Proof.Canon

namespace FCD

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

section Defs

variable {A : Type} [Spec.L.Structure A]

abbrev PlR (ρ : blk.Assignment A) : A → A → A → Prop := fun x y z => ρ .plus ![x, y, z]
abbrev IxR (ρ : blk.Assignment A) : A → A → Prop := fun q c => ρ .ix ![q, c]
abbrev VR (ρ : blk.Assignment A) : A → A → A → Prop := fun q x y => ρ .val ![q, x, y]
abbrev PcR (ρ : blk.Assignment A) : A → A → A → Prop := fun q x y => ρ .piece ![q, x, y]
abbrev AnR (ρ : blk.Assignment A) : A → Prop := fun x => ρ .anc ![x]

/-- The anchor of a point is exactly `p`. -/
def AncIs (ρ : blk.Assignment A) (p : A) : Prop := AnR ρ p ∧ ∀ y, AnR ρ y → y = p

/-- The occurrence `q` has exactly one factor pair. -/
def ValFun (ρ : blk.Assignment A) (q : A) : Prop :=
  (∃ x y, VR ρ q x y ∧ FPair x y) ∧ ∀ x y x' y', VR ρ q x y → VR ρ q x' y' → x = x' ∧ y = y'

/-- `x` is the position just before the word. -/
def WStart (x : A) : Prop := (∀ z, Lt x z → KindIs .letter z) ∧ ¬ KindIs .letter x

/-- `y` is the last position. -/
def IsLastP (y : A) : Prop := ∀ z, ¬ Lt y z

/-- The pinned arithmetic. -/
def Common (ρ : blk.Assignment A) : Prop := PlusPin (PlR ρ) ∧ IxPin (IxR ρ)

/-- The conditions on a rule instance anchored at `r`. -/
def InstBody (ρ : blk.Assignment A) (r : A) : Prop :=
  (∀ q, VarOcc r q → ValFun ρ q) ∧
  (∀ q q', VarOcc r q → VarOcc r q' → NumEq (PlR ρ) q q' → ∀ x y x' y', VR ρ q x y →
    VR ρ q' x' y' → WEq (PlR ρ) x y x' y') ∧
  (∀ q u0, VarOcc r q → UnivTok u0 → NumEq (PlR ρ) q u0 → ∀ x y, VR ρ q x y →
    WStart x ∧ IsLastP y) ∧
  (∀ p, BodyEq r p → PatOK (PlR ρ) (VR ρ) (PcR ρ) p)

def StartNode (ρ : blk.Assignment A) : Prop :=
  Common ρ ∧ BoolProg (PlR ρ) (IxR ρ) ∧ ∃ a, AncIs ρ a ∧ AnsTok a

def FactNode (ρ : blk.Assignment A) : Prop :=
  Common ρ ∧ ∃ p, AncIs ρ p ∧ TS p ∧ KindIs .rsym p ∧ ∀ q, ItemOf p q → ValFun ρ q

def InstNode (ρ : blk.Assignment A) : Prop :=
  Common ρ ∧ ∃ r, AncIs ρ r ∧ TS r ∧ KindIs .head r ∧ InstBody ρ r

def UnivNode (ρ : blk.Assignment A) : Prop := ∃ r, AncIs ρ r ∧ TS r ∧ KindIs .head r

def WonNode (ρ : blk.Assignment A) : Prop :=
  InstNode ρ ∧ ∃ r, AncIs ρ r ∧ ¬ ∃ p, BodyRel r p

def MoveSI (ρ σ : blk.Assignment A) : Prop :=
  ∃ r a, AncIs σ r ∧ AnsTok a ∧ NumEq (PlR ρ) a r ∧ ¬ ∃ q, HArg r q

def MoveFI (ρ σ : blk.Assignment A) : Prop :=
  ∃ p r, AncIs ρ p ∧ AncIs σ r ∧ NumEq (PlR ρ) p r ∧
    (∀ c, (∃ q, ItemOf p q ∧ IxR ρ q c) ↔ (∃ q', HArg r q' ∧ IxR ρ q' c)) ∧
    ∀ q q' c, ItemOf p q → HArg r q' → IxR ρ q c → IxR ρ q' c → ∀ x y x' y', VR ρ q x y →
      VR σ q' x' y' → WEq (PlR ρ) x y x' y'

def MoveIF (ρ σ : blk.Assignment A) : Prop :=
  ∃ r p, AncIs ρ r ∧ AncIs σ p ∧ BodyRel r p ∧ ∀ q, ItemOf p q → ∀ x y, VR ρ q x y ↔ VR σ q x y

def MoveN (ρ σ : blk.Assignment A) : Prop :=
  (StartNode ρ ∧ InstNode σ ∧ MoveSI ρ σ) ∨ (FactNode ρ ∧ InstNode σ ∧ MoveFI ρ σ) ∨
    (InstNode ρ ∧ FactNode σ ∧ MoveIF ρ σ)

end Defs

section Forms

variable {n : ℕ} {α : Type}

noncomputable def fCommon (k : Fin n) : (LX n).Formula α := fPlusPin k ⊓ fIxPin k
noncomputable def fAncIs (k : Fin n) (p : α) : (LX n).Formula α :=
  fo%[p] (fAnc k)⟨p⟩ ∧ ∀ y, (fAnc k)⟨y⟩ → y ≐ p
noncomputable def fValFun (k : Fin n) (q : α) : (LX n).Formula α :=
  fo%[q] (∃ x y, (fVal k)⟨q, x, y⟩ ∧ fFPair⟨x, y⟩) ∧
    ∀ x y x' y', (fVal k)⟨q, x, y⟩ → (fVal k)⟨q, x', y'⟩ → x ≐ x' ∧ y ≐ y'
noncomputable def fWStart (x : α) : (LX n).Formula α :=
  fo%[x] (∀ z, fLt⟨x, z⟩ → (fKind .letter)⟨z⟩) ∧ ¬ (fKind .letter)⟨x⟩
noncomputable def fIsLast (y : α) : (LX n).Formula α := fo%[y] ∀ z, ¬ fLt⟨y, z⟩
noncomputable def fInstBody (k : Fin n) (r : α) : (LX n).Formula α :=
  fo%[r] (∀ q, fVarOcc⟨r, q⟩ → (fValFun k)⟨q⟩) ∧
  (∀ q q', fVarOcc⟨r, q⟩ → fVarOcc⟨r, q'⟩ → (fNumEq k)⟨q, q'⟩ → ∀ x y x' y',
    (fVal k)⟨q, x, y⟩ → (fVal k)⟨q', x', y'⟩ → (fWEq k)⟨x, y, x', y'⟩) ∧
  (∀ q u0, fVarOcc⟨r, q⟩ → fUnivTok⟨u0⟩ → (fNumEq k)⟨q, u0⟩ → ∀ x y, (fVal k)⟨q, x, y⟩ →
    fWStart⟨x⟩ ∧ fIsLast⟨y⟩) ∧
  (∀ p, fBodyEq⟨r, p⟩ → (fPatOK k)⟨p⟩)
noncomputable def fStartNode (k : Fin n) : (LX n).Formula α :=
  fCommon k ⊓ fBoolProg k ⊓ (fo% ∃ a, (fAncIs k)⟨a⟩ ∧ fAnsTok⟨a⟩)
noncomputable def fFactNode (k : Fin n) : (LX n).Formula α :=
  fCommon k ⊓ (fo% ∃ p, (fAncIs k)⟨p⟩ ∧ fTS⟨p⟩ ∧ (fKind .rsym)⟨p⟩ ∧
    ∀ q, fItemOf⟨p, q⟩ → (fValFun k)⟨q⟩)
noncomputable def fInstNode (k : Fin n) : (LX n).Formula α :=
  fCommon k ⊓ (fo% ∃ r, (fAncIs k)⟨r⟩ ∧ fTS⟨r⟩ ∧ (fKind .head)⟨r⟩ ∧ (fInstBody k)⟨r⟩)
noncomputable def fUnivNode (k : Fin n) : (LX n).Formula α :=
  fo% ∃ r, (fAncIs k)⟨r⟩ ∧ fTS⟨r⟩ ∧ (fKind .head)⟨r⟩
noncomputable def fWonNode (k : Fin n) : (LX n).Formula α :=
  fInstNode k ⊓ (fo% ∃ r, (fAncIs k)⟨r⟩ ∧ ¬ ∃ p, fBodyRel⟨r, p⟩)
noncomputable def fMoveSI : (LX 2).Formula α :=
  fo% ∃ r a, (fAncIs 1)⟨r⟩ ∧ fAnsTok⟨a⟩ ∧ (fNumEq 0)⟨a, r⟩ ∧ ¬ ∃ q, fHArg⟨r, q⟩
noncomputable def fMoveFI : (LX 2).Formula α :=
  fo% ∃ p r, (fAncIs 0)⟨p⟩ ∧ (fAncIs 1)⟨r⟩ ∧ (fNumEq 0)⟨p, r⟩ ∧
    (∀ c, ((∃ q, fItemOf⟨p, q⟩ ∧ (fIx 0)⟨q, c⟩) ↔ (∃ q', fHArg⟨r, q'⟩ ∧ (fIx 0)⟨q', c⟩))) ∧
    ∀ q q' c, fItemOf⟨p, q⟩ → fHArg⟨r, q'⟩ → (fIx 0)⟨q, c⟩ → (fIx 0)⟨q', c⟩ → ∀ x y x' y',
      (fVal 0)⟨q, x, y⟩ → (fVal 1)⟨q', x', y'⟩ → (fWEq 0)⟨x, y, x', y'⟩
noncomputable def fMoveIF : (LX 2).Formula α :=
  fo% ∃ r p, (fAncIs 0)⟨r⟩ ∧ (fAncIs 1)⟨p⟩ ∧ fBodyRel⟨r, p⟩ ∧
    ∀ q, fItemOf⟨p, q⟩ → ∀ x y, ((fVal 0)⟨q, x, y⟩ ↔ (fVal 1)⟨q, x, y⟩)
noncomputable def fMoveN : (LX 2).Formula α :=
  (fStartNode 0 ⊓ fInstNode 1 ⊓ fMoveSI) ⊔ (fFactNode 0 ⊓ fInstNode 1 ⊓ fMoveFI) ⊔
    (fInstNode 0 ⊓ fFactNode 1 ⊓ fMoveIF)

variable {A : Type} [Spec.L.Structure A] [LinearOrder A] (ρs : Fin n → blk.Assignment A)
  (v : α → A)

@[simp, fo_rw] theorem realize_fCommon (k : Fin n) :
    @Formula.Realize (LX n) A (strX ρs) α (fCommon k) v ↔ Common (ρs k) := by
  unfold fCommon Common; fo_simp
@[simp, fo_rw] theorem realize_fAncIs (k : Fin n) (p : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fAncIs k p) v ↔ AncIs (ρs k) (v p) := by
  unfold fAncIs AncIs; fo_simp
@[simp, fo_rw] theorem realize_fValFun (k : Fin n) (p : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fValFun k p) v ↔ ValFun (ρs k) (v p) := by
  unfold fValFun ValFun; fo_simp
@[simp, fo_rw] theorem realize_fWStart (p : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fWStart p) v ↔ WStart (v p) := by
  unfold fWStart WStart Lt; fo_simp
@[simp, fo_rw] theorem realize_fIsLast (p : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fIsLast p) v ↔ IsLastP (v p) := by
  unfold fIsLast IsLastP Lt; fo_simp
@[simp, fo_rw] theorem realize_fInstBody (k : Fin n) (p : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fInstBody k p) v ↔ InstBody (ρs k) (v p) := by
  unfold fInstBody InstBody; fo_simp
@[simp, fo_rw] theorem realize_fStartNode (k : Fin n) :
    @Formula.Realize (LX n) A (strX ρs) α (fStartNode k) v ↔ StartNode (ρs k) := by
  unfold fStartNode StartNode; fo_simp; tauto
@[simp, fo_rw] theorem realize_fFactNode (k : Fin n) :
    @Formula.Realize (LX n) A (strX ρs) α (fFactNode k) v ↔ FactNode (ρs k) := by
  unfold fFactNode FactNode; fo_simp
@[simp, fo_rw] theorem realize_fInstNode (k : Fin n) :
    @Formula.Realize (LX n) A (strX ρs) α (fInstNode k) v ↔ InstNode (ρs k) := by
  unfold fInstNode InstNode; fo_simp
@[simp, fo_rw] theorem realize_fUnivNode (k : Fin n) :
    @Formula.Realize (LX n) A (strX ρs) α (fUnivNode k) v ↔ UnivNode (ρs k) := by
  unfold fUnivNode UnivNode; fo_simp
@[simp, fo_rw] theorem realize_fWonNode (k : Fin n) :
    @Formula.Realize (LX n) A (strX ρs) α (fWonNode k) v ↔ WonNode (ρs k) := by
  unfold fWonNode WonNode; fo_simp

end Forms

section Forms2

variable {α : Type} {A : Type} [Spec.L.Structure A] [LinearOrder A]
  (ρs : Fin 2 → blk.Assignment A) (v : α → A)

@[simp, fo_rw] theorem realize_fMoveSI :
    @Formula.Realize (LX 2) A (strX ρs) α fMoveSI v ↔ MoveSI (ρs 0) (ρs 1) := by
  unfold fMoveSI MoveSI; fo_simp
@[simp, fo_rw] theorem realize_fMoveFI :
    @Formula.Realize (LX 2) A (strX ρs) α fMoveFI v ↔ MoveFI (ρs 0) (ρs 1) := by
  unfold fMoveFI MoveFI; fo_simp
@[simp, fo_rw] theorem realize_fMoveIF :
    @Formula.Realize (LX 2) A (strX ρs) α fMoveIF v ↔ MoveIF (ρs 0) (ρs 1) := by
  unfold fMoveIF MoveIF; fo_simp
@[simp, fo_rw] theorem realize_fMoveN :
    @Formula.Realize (LX 2) A (strX ρs) α fMoveN v ↔ MoveN (ρs 0) (ρs 1) := by
  unfold fMoveN MoveN; fo_simp; tauto

end Forms2

end FCD
