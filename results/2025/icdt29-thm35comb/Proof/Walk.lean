import Proof.FOBase

/-!
# The walk, on natural-number positions

Every predicate is stated in the shape of the first-order formula that defines it: quantifiers
are bounded by `l.length`.
-/

namespace FCD

open Spec

variable (l : List Token)

/-- Position `i` carries kind `κ`. -/
def kd (κ : Kind) (i : ℕ) : Prop := i < l.length ∧ kk l i = κ

/-- The kind at position `i` satisfies `p`. -/
def kp (p : Kind → Bool) (i : ℕ) : Prop := i < l.length ∧ p (kk l i) = true

/-! ### Boundaries of factors: the letters, then the end (position `0`) -/

def IsEnd (x : ℕ) : Prop := x < l.length ∧ ∀ y, y < l.length → ¬ y < x

def Bd (x : ℕ) : Prop := kd l .letter x ∨ IsEnd l x

def BLt (b b' : ℕ) : Prop := kd l .letter b ∧ ((kd l .letter b' ∧ b < b') ∨ IsEnd l b')

def BLe (b b' : ℕ) : Prop := (Bd l b ∧ b = b') ∨ BLt l b b'

def BSucc (b b' : ℕ) : Prop :=
  kd l .letter b ∧
    ((kd l .letter b' ∧ b < b' ∧ ∀ z, z < l.length → kd l .letter z → ¬ (b < z ∧ z < b')) ∨
      (IsEnd l b' ∧ ∀ z, z < l.length → kd l .letter z → ¬ b < z))

def FirstB (b : ℕ) : Prop :=
  (kd l .letter b ∧ ∀ z, z < l.length → kd l .letter z → ¬ z < b) ∨
    (IsEnd l b ∧ ∀ z, z < l.length → ¬ kd l .letter z)

/-- The defining property of the distance relation `E` on boundaries. -/
def EOK (E : ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ b, b < l.length → ∀ x, x < l.length → ∀ c, c < l.length → ∀ y, y < l.length →
    (E b x c y ↔ (Bd l b ∧ Bd l c ∧ ((x = b ∧ y = c) ∨
      ∃ x', x' < l.length ∧ ∃ y', y' < l.length ∧ BSucc l x' x ∧ BSucc l y' y ∧ E b x' c y')))

/-! ### Names and words -/

def NameEq (D : ℕ → ℕ → Prop) (m1 m2 : ℕ) : Prop :=
  (∀ d, d < l.length → DigOf l m1 d → bt l d →
      ∃ d', d' < l.length ∧ DigOf l m2 d' ∧ D d d' ∧ bt l d') ∧
    (∀ d', d' < l.length → DigOf l m2 d' → bt l d' →
      ∃ d, d < l.length ∧ DigOf l m1 d ∧ D d d' ∧ bt l d)

def WordEq (D : ℕ → ℕ → Prop) (E : ℕ → ℕ → ℕ → ℕ → Prop) (b1 b2 b3 b4 : ℕ) : Prop :=
  E b1 b2 b3 b4 ∧ ∀ x, x < l.length → ∀ y, y < l.length → BLe l b1 x → BLt l x b2 →
    E b1 x b3 y → kd l .letter y ∧ NameEq l D x y

/-! ### Frames -/

/-- Slots holding a variable: head arguments, left-hand sides, variable symbols, arguments. -/
def isVSlotK (κ : Kind) : Bool := κ == .head || κ == .eqAtom || κ == .var || κ == .arg

/-- All slots: variable slots and terminal symbols. -/
def isSlotK (κ : Kind) : Bool := isVSlotK κ || κ == .term

/-- Variable occurrences of a rule body. -/
def isBodyVarK (κ : Kind) : Bool := κ == .eqAtom || κ == .var || κ == .arg

def FunTh (Th : ℕ → ℕ → ℕ → Prop) (o : ℕ) : Prop :=
  ∃ b, b < l.length ∧ ∃ b', b' < l.length ∧ Th o b b' ∧ BLe l b b' ∧
    ∀ c, c < l.length → ∀ c', c' < l.length → Th o c c' → c = b ∧ c' = b'

/-- The symbols of the pattern equation at `a` cut its factor `(b1, b2)` into consecutive
factors. -/
def EqOK (Th : ℕ → ℕ → ℕ → Prop) (a b1 b2 : ℕ) : Prop :=
  (∀ s, s < l.length → InAtom l a s → kp l isSymK s →
      (∀ s', s' < l.length → InAtom l a s' → kp l isSymK s' → ¬ s' < s) →
      ∀ c, c < l.length → ∀ c', c' < l.length → Th s c c' → c = b1) ∧
  (∀ s, s < l.length → ∀ s', s' < l.length → InAtom l a s → InAtom l a s' → kp l isSymK s →
      kp l isSymK s' → s < s' →
      (∀ z, z < l.length → InAtom l a z → kp l isSymK z → ¬ (s < z ∧ z < s')) →
      ∀ c, c < l.length → ∀ c', c' < l.length → ∀ e, e < l.length → ∀ e', e' < l.length →
        Th s c c' → Th s' e e' → c' = e) ∧
  (∀ s, s < l.length → InAtom l a s → kp l isSymK s →
      (∀ s', s' < l.length → InAtom l a s' → kp l isSymK s' → ¬ s < s') →
      ∀ c, c < l.length → ∀ c', c' < l.length → Th s c c' → c' = b2) ∧
  ((∀ s, s < l.length → InAtom l a s → ¬ kp l isSymK s) → b1 = b2)

/-- The substitution of the frame of rule `r` is well formed and satisfies the pattern
equations. -/
def FrameOK (D : ℕ → ℕ → Prop) (E : ℕ → ℕ → ℕ → ℕ → Prop) (Th : ℕ → ℕ → ℕ → Prop) (r : ℕ) :
    Prop :=
  (∀ o, o < l.length → InRule l r o → kp l isSlotK o → FunTh l Th o) ∧
  (∀ o1, o1 < l.length → ∀ o2, o2 < l.length → InRule l r o1 → InRule l r o2 →
      kp l isVSlotK o1 → kp l isVSlotK o2 → NameEq l D o1 o2 →
      ∀ b1, b1 < l.length → ∀ b2, b2 < l.length → ∀ b3, b3 < l.length → ∀ b4, b4 < l.length →
        Th o1 b1 b2 → Th o2 b3 b4 → WordEq l D E b1 b2 b3 b4) ∧
  (∀ o, o < l.length → InRule l r o → kp l isVSlotK o → ∀ u, u < l.length → IsEnd l u →
      NameEq l D o u → ∀ b, b < l.length → ∀ b', b' < l.length → Th o b b' →
        ∀ f, f < l.length → FirstB l f → WordEq l D E b b' f u) ∧
  (∀ s, s < l.length → InRule l r s → kd l .term s → ∀ b, b < l.length → ∀ b', b' < l.length →
      Th s b b' → BSucc l b b' ∧ NameEq l D b s) ∧
  (∀ a, a < l.length → InRule l r a → kd l .eqAtom a → ∀ b1, b1 < l.length →
      ∀ b2, b2 < l.length → Th a b1 b2 → EqOK l Th a b1 b2)

/-- The new frame of rule `r'` proves the atom `a` of its parent. -/
def Link (D : ℕ → ℕ → Prop) (E : ℕ → ℕ → ℕ → ℕ → Prop) (Th Th' : ℕ → ℕ → ℕ → Prop)
    (r' a : ℕ) : Prop :=
  NameEq l D r' a ∧
  (∀ h, h < l.length → kd l .head h → InRule l r' h →
      ∃ y, y < l.length ∧ kd l .arg y ∧ InAtom l a y ∧ D h y) ∧
  (∀ y, y < l.length → kd l .arg y → InAtom l a y →
      ∃ h, h < l.length ∧ kd l .head h ∧ InRule l r' h ∧ D h y) ∧
  (∀ h, h < l.length → ∀ y, y < l.length → kd l .head h → InRule l r' h → kd l .arg y →
      InAtom l a y → D h y →
      ∀ b1, b1 < l.length → ∀ b2, b2 < l.length → ∀ b3, b3 < l.length → ∀ b4, b4 < l.length →
        Th' h b1 b2 → Th y b3 b4 → WordEq l D E b1 b2 b3 b4)

def RootOK (D : ℕ → ℕ → Prop) (r : ℕ) : Prop :=
  (∃ pa, pa < l.length ∧ kd l .ans pa ∧ NameEq l D r pa) ∧
    ∀ h, h < l.length → kd l .head h → ¬ InRule l r h

def NewPend (Pend : ℕ → Prop) (r : ℕ) : Prop :=
  ∀ a, a < l.length → InRule l r a → kd l .relAtom a → Pend a

/-! ### Steps -/

def Top (σ : St) (g : ℕ) : Prop :=
  σ.Act g ∧ ∀ x, x < l.length → ∀ b, b < l.length → σ.Act x → σ.Par x b → ¬ InRule l g b

def Keep (σ σ' : St) (x : ℕ) : Prop :=
  (∀ o, o < l.length → InRule l x o → ∀ b, b < l.length → ∀ b', b' < l.length →
      (σ'.Th o b b' ↔ σ.Th o b b')) ∧
  (∀ a, a < l.length → InRule l x a → (σ'.Pend a ↔ σ.Pend a)) ∧
  (∀ b, b < l.length → (σ'.Par x b ↔ σ.Par x b))

def KeepPop (σ σ' : St) (p a : ℕ) : Prop :=
  (∀ o, o < l.length → InRule l p o → ∀ b, b < l.length → ∀ b', b' < l.length →
      (σ'.Th o b b' ↔ σ.Th o b b')) ∧
  (∀ b, b < l.length → InRule l p b → (σ'.Pend b ↔ (σ.Pend b ∧ ¬ b = a))) ∧
  (∀ b, b < l.length → (σ'.Par p b ↔ σ.Par p b))

def Const (σ σ' : St) : Prop :=
  (∀ p, p < l.length → ∀ q, q < l.length → (σ'.D p q ↔ σ.D p q)) ∧
  (∀ a, a < l.length → ∀ b, b < l.length → ∀ c, c < l.length → ∀ d, d < l.length →
      (σ'.E a b c d ↔ σ.E a b c d)) ∧
  (∀ p, p < l.length → ∀ q, q < l.length → (σ'.T p q ↔ σ.T p q))

def Push (σ σ' : St) : Prop :=
  ∃ g, g < l.length ∧ ∃ a, a < l.length ∧ ∃ r', r' < l.length ∧
    Top l σ g ∧ InRule l g a ∧ kk l a = .relAtom ∧ σ.Pend a ∧ kk l r' = .rule ∧ ¬ σ.Act r' ∧
    Link l σ.D σ.E σ.Th σ'.Th r' a ∧ FrameOK l σ.D σ.E σ'.Th r' ∧ NewPend l σ'.Pend r' ∧
    (∀ b, b < l.length → (σ'.Par r' b ↔ b = a)) ∧
    (∀ x, x < l.length → (σ'.Act x ↔ (σ.Act x ∨ x = r'))) ∧
    (∀ x, x < l.length → σ.Act x → Keep l σ σ' x)

def Replace (σ σ' : St) : Prop :=
  ∃ g, g < l.length ∧ ∃ a, a < l.length ∧ ∃ r', r' < l.length ∧
    Top l σ g ∧ InRule l g a ∧ kk l a = .relAtom ∧ σ.Pend a ∧
    (∀ b, b < l.length → InRule l g b → kd l .relAtom b → σ.Pend b → b = a) ∧
    kk l r' = .rule ∧ (¬ σ.Act r' ∨ r' = g) ∧
    Link l σ.D σ.E σ.Th σ'.Th r' a ∧ FrameOK l σ.D σ.E σ'.Th r' ∧ NewPend l σ'.Pend r' ∧
    (∀ b, b < l.length → (σ'.Par r' b ↔ σ.Par g b)) ∧
    (∀ x, x < l.length → (σ'.Act x ↔ ((σ.Act x ∧ ¬ x = g) ∨ x = r'))) ∧
    (∀ x, x < l.length → σ.Act x → ¬ x = g → Keep l σ σ' x)

def Pop (σ σ' : St) : Prop :=
  ∃ g, g < l.length ∧ ∃ a, a < l.length ∧ ∃ p, p < l.length ∧
    Top l σ g ∧ (∀ b, b < l.length → InRule l g b → kd l .relAtom b → ¬ σ.Pend b) ∧
    σ.Par g a ∧ σ.Act p ∧ ¬ p = g ∧ InRule l p a ∧
    (∀ x, x < l.length → (σ'.Act x ↔ (σ.Act x ∧ ¬ x = g))) ∧
    (∀ x, x < l.length → σ.Act x → ¬ x = g → ¬ x = p → Keep l σ σ' x) ∧
    KeepPop l σ σ' p a

def Step (σ σ' : St) : Prop := Const l σ σ' ∧ (Push l σ σ' ∨ Replace l σ σ' ∨ Pop l σ σ')

/-! ### The checks of the source state -/

def TOK (D T : ℕ → ℕ → Prop) : Prop :=
  (∀ r1, r1 < l.length → ∀ r2, r2 < l.length → ∀ a, a < l.length → kd l .rule r1 →
      kd l .rule r2 → InRule l r1 a → kd l .relAtom a → NameEq l D a r2 → T r1 r2) ∧
  (∀ r1, r1 < l.length → ∀ r2, r2 < l.length → ∀ r3, r3 < l.length →
      T r1 r2 → T r2 r3 → T r1 r3) ∧
  (∀ r1, r1 < l.length → ∀ r1', r1' < l.length → ∀ r2, r2 < l.length → kd l .rule r1' →
      NameEq l D r1 r1' → T r1 r2 → T r1' r2)

def Rec (D T : ℕ → ℕ → Prop) (r a : ℕ) : Prop :=
  ∃ r2, r2 < l.length ∧ kd l .rule r2 ∧ NameEq l D a r2 ∧ T r r2 ∧ T r2 r

def LIN (D T : ℕ → ℕ → Prop) : Prop :=
  ∀ r, r < l.length → ∀ a, a < l.length → ∀ a', a' < l.length → kd l .rule r →
    InRule l r a → InRule l r a' → kd l .relAtom a → kd l .relAtom a' →
    Rec l D T r a → Rec l D T r a' → a = a'

/-- `am` is the arity marker of the declaration `d`. -/
def ArityM (d am : ℕ) : Prop :=
  kd l .decl d ∧ kd l .arity am ∧ d < am ∧
    ∀ z, z < l.length → d < z → z < am → ¬ kp l Kind.IsMarker z

def WFB (D : ℕ → ℕ → Prop) : Prop :=
  (∀ d1, d1 < l.length → ∀ d2, d2 < l.length → kd l .decl d1 → kd l .decl d2 →
      NameEq l D d1 d2 → d1 = d2) ∧
  (∃ d, d < l.length ∧ ∃ pa, pa < l.length ∧ ∃ am, am < l.length ∧ kk l pa = .ans ∧
      NameEq l D d pa ∧ ArityM l d am ∧ ∀ t, t < l.length → ¬ DigOf l am t) ∧
  (∀ r, r < l.length → kd l .rule r →
    (∃ d, d < l.length ∧ ∃ am, am < l.length ∧ NameEq l D d r ∧ ArityM l d am ∧
      (∀ h, h < l.length → (kd l .head h ∧ InRule l r h) →
        ∃ t, t < l.length ∧ DigOf l am t ∧ D h t) ∧
      (∀ t, t < l.length → DigOf l am t →
        ∃ h, h < l.length ∧ (kd l .head h ∧ InRule l r h) ∧ D h t)) ∧
    (∃ a, a < l.length ∧ kp l isAtomK a ∧ InRule l r a) ∧
    (∀ h, h < l.length → kd l .head h → InRule l r h →
      ∃ o, o < l.length ∧ kp l isBodyVarK o ∧ InRule l r o ∧ NameEq l D h o) ∧
    (∀ a, a < l.length → InRule l r a → kd l .relAtom a →
      ∃ d, d < l.length ∧ ∃ am, am < l.length ∧ NameEq l D d a ∧ ArityM l d am ∧
        (∀ y, y < l.length → (kd l .arg y ∧ InAtom l a y) →
          ∃ t, t < l.length ∧ DigOf l am t ∧ D y t) ∧
        (∀ t, t < l.length → DigOf l am t →
          ∃ y, y < l.length ∧ (kd l .arg y ∧ InAtom l a y) ∧ D y t)))

def Src (σ : St) : Prop :=
  DOK l σ.D ∧ EOK l σ.E ∧ TOK l σ.D σ.T ∧ LIN l σ.D σ.T ∧ WFB l σ.D ∧
    ∃ r0, r0 < l.length ∧ kd l .rule r0 ∧ (∀ x, x < l.length → (σ.Act x ↔ x = r0)) ∧
      RootOK l σ.D r0 ∧ FrameOK l σ.D σ.E σ.Th r0 ∧ NewPend l σ.Pend r0 ∧
      ∀ b, b < l.length → ¬ σ.Par r0 b

def Tgt (σ : St) : Prop :=
  ∃ r, r < l.length ∧ σ.Act r ∧ (∀ b, b < l.length → ¬ σ.Par r b) ∧
    ∀ b, b < l.length → InRule l r b → kd l .relAtom b → ¬ σ.Pend b

end FCD
