import Proof.Pos
import DescriptiveComplexity.PSpace

/-!
# The walk deciding the failure of synchronous resets: its block and semantics

The SO(TC) walk carries, as relations on the universe:
* persistent constants, guessed by the starting state and copied by every step:
  `QB` (the bits of `Q`), `QA` (for each atom, `q = Q / den`), `CA` (for each
  atom, `C = num * q`, the constant in units of `1 / Q`), and Horner tableaux
  `T1, K1` (checking `den * q = Q`) and `T2, K2` (checking `num * q = C`);
* the run state: `ST`, `ST2` (the current states of the two runs), `DF` (the
  defined clocks), `VL` (their values, in units of `1 / Q`), `BD` (the bad flag);
* the guesses of the step that entered the state: `DL` (the delay), `SM`, `SK`
  (the delayed values and the carries of the addition), `PT`, `GT`, `GD` (truth
  of predicate nodes, of clock-condition nodes, definedness of their clocks),
  and the event (`EU`, `EB`, `EP`, `EG`, `TY`).

Numbers are written in binary on triples of elements, ordered lexicographically
along `lt`. This file states, as Lean propositions, what the first-order
sentences of the walk say.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

/-- The relation variables of the walk. -/
inductive WV
  | QB | QA | CA | T1 | K1 | T2 | K2
  | ST | ST2 | DF | VL | BD
  | DL | SM | SK | PT | GT | GD | EU | EB | EP | EG | TY
  deriving DecidableEq

instance : Fintype WV :=
  ⟨{.QB, .QA, .CA, .T1, .K1, .T2, .K2, .ST, .ST2, .DF, .VL, .BD, .DL, .SM, .SK, .PT, .GT, .GD,
    .EU, .EB, .EP, .EG, .TY}, fun x => by cases x <;> decide⟩

/-- Their arities. -/
def wAr : WV → ℕ
  | .QB => 3 | .QA => 4 | .CA => 4 | .T1 => 5 | .K1 => 5 | .T2 => 5 | .K2 => 5
  | .ST => 1 | .ST2 => 1 | .DF => 1 | .VL => 4 | .BD => 1
  | .DL => 3 | .SM => 4 | .SK => 4 | .PT => 1 | .GT => 1 | .GD => 1
  | .EU => 1 | .EB => 1 | .EP => 2 | .EG => 2 | .TY => 1

/-- The block of the walk. -/
def wB : SOBlock where
  ι := WV
  arity := wAr

variable {A : Type} [L.Structure A]

/-! ### Propositional helpers -/

/-- Majority. -/
def Maj (a b c : Prop) : Prop := (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)
/-- Exclusive or of three. -/
def Xor3 (a b c : Prop) : Prop := a ↔ (b ↔ c)

/-! ### Numbers on triples -/

/-- `X < Y`, bitwise. -/
def NLt (X Y : (Fin 3 → A) → Prop) : Prop :=
  ∃ p, ¬ X p ∧ Y p ∧ ∀ q, Lt3 p q → (X q ↔ Y q)
/-- `X = Y`, bitwise. -/
def NEq (X Y : (Fin 3 → A) → Prop) : Prop := ∀ p, X p ↔ Y p
/-- `X = 0`. -/
def NZ (X : (Fin 3 → A) → Prop) : Prop := ∀ p, ¬ X p

/-- Unsigned comparison. -/
def NCmp : Cmp → ((Fin 3 → A) → Prop) → ((Fin 3 → A) → Prop) → Prop
  | .eq, X, Y => NEq X Y
  | .lt, X, Y => NLt X Y
  | .le, X, Y => NLt X Y ∨ NEq X Y
  | .ge, X, Y => NLt Y X ∨ NEq X Y
  | .gt, X, Y => NLt Y X

/-- Signed `<`: the signs are true for negative numbers. -/
def SLt (sx : Prop) (X : (Fin 3 → A) → Prop) (sy : Prop) (Y : (Fin 3 → A) → Prop) : Prop :=
  (sx ∧ ¬ sy ∧ ¬ (NZ X ∧ NZ Y)) ∨ (¬ sx ∧ ¬ sy ∧ NLt X Y) ∨ (sx ∧ sy ∧ NLt Y X)
/-- Signed `=`. -/
def SEq (sx : Prop) (X : (Fin 3 → A) → Prop) (sy : Prop) (Y : (Fin 3 → A) → Prop) : Prop :=
  (NEq X Y ∧ (sx ↔ sy)) ∨ (NZ X ∧ NZ Y)

/-- Signed comparison. -/
def SCmp : Cmp → Prop → ((Fin 3 → A) → Prop) → Prop → ((Fin 3 → A) → Prop) → Prop
  | .eq, sx, X, sy, Y => SEq sx X sy Y
  | .lt, sx, X, sy, Y => SLt sx X sy Y
  | .le, sx, X, sy, Y => SLt sx X sy Y ∨ SEq sx X sy Y
  | .ge, sx, X, sy, Y => SLt sy Y sx X ∨ SEq sx X sy Y
  | .gt, sx, X, sy, Y => SLt sy Y sx X

/-! ### The relations of an assignment -/

variable (ρ σ : wB.Assignment A)

/-- A unary relation variable. -/
def V1 (i : WV) (a : A) : Prop :=
  match i with
  | .ST => ρ .ST ![a] | .ST2 => ρ .ST2 ![a] | .DF => ρ .DF ![a] | .BD => ρ .BD ![a]
  | .PT => ρ .PT ![a] | .GT => ρ .GT ![a] | .GD => ρ .GD ![a] | .EU => ρ .EU ![a]
  | .EB => ρ .EB ![a] | .TY => ρ .TY ![a]
  | _ => False
/-- The number of a relation variable with one parameter. -/
def N1 (i : WV) (a : A) (p : Fin 3 → A) : Prop :=
  match i with
  | .QA => ρ .QA ![a, p 0, p 1, p 2] | .CA => ρ .CA ![a, p 0, p 1, p 2]
  | .VL => ρ .VL ![a, p 0, p 1, p 2] | .SM => ρ .SM ![a, p 0, p 1, p 2]
  | .SK => ρ .SK ![a, p 0, p 1, p 2]
  | _ => False
/-- The number of a relation variable with no parameter. -/
def N0 (i : WV) (p : Fin 3 → A) : Prop :=
  match i with
  | .QB => ρ .QB ![p 0, p 1, p 2] | .DL => ρ .DL ![p 0, p 1, p 2]
  | _ => False
/-- The number of a relation variable with two parameters. -/
def N2 (i : WV) (a e : A) (p : Fin 3 → A) : Prop :=
  match i with
  | .T1 => ρ .T1 ![a, e, p 0, p 1, p 2] | .K1 => ρ .K1 ![a, e, p 0, p 1, p 2]
  | .T2 => ρ .T2 ![a, e, p 0, p 1, p 2] | .K2 => ρ .K2 ![a, e, p 0, p 1, p 2]
  | _ => False
/-- A binary relation variable. -/
def V2 (i : WV) (a b : A) : Prop :=
  match i with
  | .EP => ρ .EP ![a, b] | .EG => ρ .EG ![a, b]
  | _ => False

/-- Same attribute name (or event type): same identifier bits. -/
def SameId (a b : A) : Prop := ∀ x, R2 sIdBit a x ↔ R2 sIdBit b x

/-- The comparison of a node, tested through the relations `op`. -/
def OpIs (n : A) (P : Cmp → Prop) : Prop := ∀ c : Cmp, R1 (sOp c) n → P c

/-! ### The source -/

/-- A Horner tableau `T, K` (parameter `a`) checks `y * X = Z`, `y` on single
elements, `X` and `Z` on triples. -/
def HornerSem (y : A → Prop) (X Z : (Fin 3 → A) → Prop) (T K : A → (Fin 3 → A) → Prop) :
    Prop :=
  ∀ (e : A) (p : Fin 3 → A),
    let prev := ∃ e', IsSucc e e' ∧ ∃ p', IsSucc3 p' p ∧ T e' p'
    let add := y e ∧ X p
    (IsFirst3 p → ¬ K e p) ∧
    (∀ q, IsSucc3 p q → (K e q ↔ Maj prev add (K e p))) ∧
    (T e p ↔ Xor3 prev add (K e p)) ∧
    (IsLast3 p → ¬ Maj prev add (K e p)) ∧
    (IsLast3 p → ∀ e', IsSucc e e' → ¬ T e' p) ∧
    (IsFirst e → (T e p ↔ Z p))

/-- The constants are consistent. -/
def ConstSem : Prop :=
  (∃ p, N0 ρ .QB p) ∧
  ∀ a : A, Kd .pAttr a ∨ Kd .cAtom a →
    HornerSem (fun e => R2 sDenBit a e) (N1 ρ .QA a) (N0 ρ .QB)
      (N2 ρ .T1 a) (N2 ρ .K1 a) ∧
    HornerSem (fun e => R2 sNumBit a e) (N1 ρ .QA a) (N1 ρ .CA a)
      (N2 ρ .T2 a) (N2 ρ .K2 a) ∧
    (Kd .cAtom a → ∀ p, IsLow p → ¬ N1 ρ .CA a p)

/-- The initial run state. -/
def InitSem : Prop :=
  (∀ q, V1 ρ .ST q ↔ R1 sInit q) ∧ (∀ q, V1 ρ .ST2 q ↔ R1 sInit q) ∧
  (∀ z, ¬ V1 ρ .DF z) ∧ (∀ x, ¬ V1 ρ .BD x)

/-- The starting states: junk structures, or the initial run state with
consistent constants. -/
def SrcSem : Prop := ¬ A ⊨ wfSentence ∨ (A ⊨ wfSentence ∧ InitSem ρ ∧ ConstSem ρ)

/-- The accepting states: junk structures, or the bad flag. -/
def TgtSem : Prop := ¬ A ⊨ wfSentence ∨ ∃ x, V1 ρ .BD x

/-! ### The step -/

/-- The persistent relations are copied. -/
def CopySem : Prop :=
  (∀ x : Fin 3 → A, σ .QB x ↔ ρ .QB x) ∧ (∀ x : Fin 4 → A, σ .QA x ↔ ρ .QA x) ∧
  (∀ x : Fin 4 → A, σ .CA x ↔ ρ .CA x) ∧ (∀ x : Fin 5 → A, σ .T1 x ↔ ρ .T1 x) ∧
  (∀ x : Fin 5 → A, σ .K1 x ↔ ρ .K1 x) ∧ (∀ x : Fin 5 → A, σ .T2 x ↔ ρ .T2 x) ∧
  (∀ x : Fin 5 → A, σ .K2 x ↔ ρ .K2 x)

/-- The delayed values: `SM = VL + DL` with carries `SK`, for defined clocks. -/
def SumSem : Prop :=
  ∀ z, V1 ρ .DF z →
    (∀ p, IsFirst3 p → ¬ N1 σ .SK z p) ∧
    (∀ p q, IsSucc3 p q → (N1 σ .SK z q ↔ Maj (N1 ρ .VL z p) (N0 σ .DL p) (N1 σ .SK z p))) ∧
    (∀ p, N1 σ .SM z p ↔ Xor3 (N1 ρ .VL z p) (N0 σ .DL p) (N1 σ .SK z p)) ∧
    (∀ p, IsLast3 p → ¬ Maj (N1 ρ .VL z p) (N0 σ .DL p) (N1 σ .SK z p))

/-- The event guesses: one choice per attribute name, one event type. -/
def EventSem : Prop :=
  (∀ a a', Kd .pAttr a → Kd .pAttr a' → SameId a a' →
    (V1 σ .EU a ↔ V1 σ .EU a') ∧ (V1 σ .EB a ↔ V1 σ .EB a') ∧
    (∀ b, V2 σ .EP a b ↔ V2 σ .EP a' b) ∧ (∀ b, V2 σ .EG a b ↔ V2 σ .EG a' b)) ∧
  (∀ a, Kd .pAttr a →
    (V1 σ .EU a ∧ ¬ V1 σ .EB a ∧ (∀ b, ¬ V2 σ .EP a b) ∧ (∀ b, ¬ V2 σ .EG a b)) ∨
    (¬ V1 σ .EU a ∧ V1 σ .EB a ∧ (∀ b, ¬ V2 σ .EP a b) ∧ (∀ b, ¬ V2 σ .EG a b)) ∨
    (¬ V1 σ .EU a ∧ ¬ V1 σ .EB a ∧ (∃ b, Kd .pAttr b ∧ V2 σ .EP a b ∧
      ∀ b', V2 σ .EP a b' → b' = b) ∧ (∀ b, ¬ V2 σ .EG a b)) ∨
    (¬ V1 σ .EU a ∧ ¬ V1 σ .EB a ∧ (∀ b, ¬ V2 σ .EP a b) ∧
      (∃ b, Kd .pAttr b ∧ V2 σ .EG a b ∧ ∀ b', V2 σ .EG a b' → b' = b))) ∧
  (∀ m, V1 σ .TY m → Kd .pType m) ∧
  (∀ m m', V1 σ .TY m → V1 σ .TY m' → SameId m m')

/-- The truth of an attribute atom `n` under the event guesses. -/
def AttrSem (n : A) : Prop :=
  -- below all constants
  (V1 σ .EB n ∧ OpIs n fun c => c = .lt ∨ c = .le) ∨
  -- equal to the constant of `b`
  (∃ b, V2 σ .EP n b ∧ OpIs n fun c =>
    SCmp c (R1 sNeg b) (N1 ρ .CA b) (R1 sNeg n) (N1 ρ .CA n)) ∨
  -- just above the constant of `b`
  (∃ b, V2 σ .EG n b ∧ OpIs n fun c =>
    ((c = .gt ∨ c = .ge) ∧ (SLt (R1 sNeg n) (N1 ρ .CA n) (R1 sNeg b) (N1 ρ .CA b) ∨
      SEq (R1 sNeg n) (N1 ρ .CA n) (R1 sNeg b) (N1 ρ .CA b))) ∨
    ((c = .lt ∨ c = .le) ∧ SLt (R1 sNeg b) (N1 ρ .CA b) (R1 sNeg n) (N1 ρ .CA n)))

/-- The truth of predicate nodes. -/
def PredSem : Prop :=
  ∀ n,
    (Kd .pTop n → V1 σ .PT n) ∧
    (Kd .pType n → (V1 σ .PT n ↔ ∃ m, V1 σ .TY m ∧ SameId m n)) ∧
    (Kd .pAttr n → (V1 σ .PT n ↔ ¬ V1 σ .EU n ∧ AttrSem ρ σ n)) ∧
    (Kd .pInter n → (V1 σ .PT n ↔
      ∀ l r, R2 sLeft n l → R2 sRight n r → V1 σ .PT l ∧ V1 σ .PT r)) ∧
    (Kd .pCompl n → (V1 σ .PT n ↔ ∀ c, R2 sLeft n c → ¬ V1 σ .PT c))

/-- The truth of clock-condition nodes, on the delayed values. -/
def GuardSem : Prop :=
  ∀ n,
    (Kd .cTop n → V1 σ .GT n ∧ V1 σ .GD n) ∧
    (Kd .cAtom n → (V1 σ .GD n ↔ ∀ z, R2 sAclock n z → V1 ρ .DF z) ∧
      (V1 σ .GT n ↔ ∀ z, R2 sAclock n z → V1 ρ .DF z ∧
        OpIs n fun c => NCmp c (N1 σ .SM z) (N1 ρ .CA n))) ∧
    (Kd .cAnd n → (V1 σ .GT n ↔ ∀ l r, R2 sLeft n l → R2 sRight n r →
        V1 σ .GT l ∧ V1 σ .GT r) ∧
      (V1 σ .GD n ↔ ∀ l r, R2 sLeft n l → R2 sRight n r → V1 σ .GD l ∧ V1 σ .GD r)) ∧
    (Kd .cOr n → (V1 σ .GT n ↔ ∀ l r, R2 sLeft n l → R2 sRight n r →
        V1 σ .GT l ∨ V1 σ .GT r) ∧
      (V1 σ .GD n ↔ ∀ l r, R2 sLeft n l → R2 sRight n r → V1 σ .GD l ∧ V1 σ .GD r))

/-- A value is above the cap: nonzero and above every clock constant. -/
def Big (X : (Fin 3 → A) → Prop) : Prop := (∃ p, X p) ∧ ∀ n, Kd .cAtom n → NLt (N1 ρ .CA n) X

/-- The low part of a number. -/
def Lo (X : (Fin 3 → A) → Prop) : (Fin 3 → A) → Prop := fun p => IsLow p ∧ X p

/-- The value of clock `z` after the step, before normalization. -/
def RV (t z : A) : (Fin 3 → A) → Prop := fun p => ¬ R2 sReset t z ∧ N1 σ .SM z p

/-- The normalized values are region-equivalent to the reset delayed values. -/
def RegionSem (t : A) : Prop :=
  (∀ z, V1 σ .DF z →
    (Big ρ (N1 σ .VL z) ↔ Big ρ (RV σ t z)) ∧
    (¬ Big ρ (RV σ t z) →
      (∀ p, ¬ IsLow p → (N1 σ .VL z p ↔ RV σ t z p)) ∧
      ((∀ p, IsLow p → ¬ N1 σ .VL z p) ↔ (∀ p, IsLow p → ¬ RV σ t z p)))) ∧
  (∀ z z', V1 σ .DF z → V1 σ .DF z' → ¬ Big ρ (RV σ t z) → ¬ Big ρ (RV σ t z') →
    ((NLt (Lo (RV σ t z)) (Lo (RV σ t z')) ∨ NEq (Lo (RV σ t z)) (Lo (RV σ t z'))) ↔
      (NLt (Lo (N1 σ .VL z)) (Lo (N1 σ .VL z')) ∨ NEq (Lo (N1 σ .VL z)) (Lo (N1 σ .VL z')))))

/-- The two transitions have different resets. -/
def ResetsDiff (t t' : A) : Prop := ∃ z, ¬ (R2 sReset t z ↔ R2 sReset t' z)

/-- The normal update of the run state. -/
def UpdSem (t t' : A) : Prop :=
  (∀ q, V1 σ .ST q ↔ R2 sDst t q) ∧ (∀ q, V1 σ .ST2 q ↔ R2 sDst t' q) ∧
  (∀ z, V1 σ .DF z ↔ V1 ρ .DF z ∨ R2 sReset t z) ∧ RegionSem ρ σ t

/-- One step, with the two chosen transitions. -/
def StepT (t t' : A) : Prop :=
  Kd .trans t ∧ Kd .trans t' ∧
  (∀ q, R2 sSrc t q → V1 ρ .ST q) ∧ (∀ q, R2 sSrc t' q → V1 ρ .ST2 q) ∧
  (∀ x, R2 sLabel t x ↔ R2 sLabel t' x) ∧
  (∀ r, R2 sPRoot t r → V1 σ .PT r) ∧ (∀ r, R2 sPRoot t' r → V1 σ .PT r) ∧
  (∀ g, R2 sGRoot t g → V1 σ .GT g ∧ V1 σ .GD g) ∧
  (∀ g, R2 sGRoot t' g → V1 σ .GT g ∧ V1 σ .GD g) ∧
  ((ResetsDiff t t' ∧ ∃ x, V1 σ .BD x) ∨
    (¬ ResetsDiff t t' ∧ (∀ x, ¬ V1 σ .BD x) ∧ UpdSem ρ σ t t'))

/-- One step of the walk. -/
def StepSem : Prop :=
  CopySem ρ σ ∧ (∃ p, N0 σ .DL p) ∧ SumSem ρ σ ∧ EventSem σ ∧ PredSem ρ σ ∧ GuardSem ρ σ ∧
    ∃ t t', StepT ρ σ t t'

end Proof
