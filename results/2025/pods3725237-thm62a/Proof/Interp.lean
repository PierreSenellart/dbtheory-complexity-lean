import Proof.Fm
import Spec

/-!
# The first-order interpretation

From a wide tile system, the interpretation builds the presentation (in the vocabulary
`Spec.L`) of the instance `(A, δ, 1)` of the minimization problem, where

  δ() = x —K→ y ∧ x —A*→ x' ∧ ⋀ⱼ x' —Lⱼ→ y' ∧ y' —A*→ y.

Its universe is made of tagged pairs of elements; the tags name the letters, the four
variables, the atoms, the states of the automata, the transition entries (a state and a
letter) and the bound. Coordinates a tag does not use are the least element.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Rd

open DescriptiveComplexity FirstOrder Language Structure Enc Fm

instance : Fintype Mode :=
  ⟨{.win, .edgeR, .horiz, .incr, .noacc}, by intro x; cases x <;> simp⟩

/-! ### Tags -/

/-- Tags of the letters of the encoding. -/
inductive CT
  | dollar | fin | tile (r : Bool) | bit (b c : Bool)
  deriving DecidableEq, Fintype

/-- Tags of the letters. -/
inductive LT
  | core (c : CT) | cm0 (b : Bool) | cmD | dd
  deriving DecidableEq, Fintype

/-- Tags of the variables. -/
inductive VT
  | x | x' | y' | y
  deriving DecidableEq

instance : Fintype VT := ⟨{.x, .x', .y', .y}, by intro v; cases v <;> simp⟩

/-- Tags of the atoms. -/
inductive AT
  | K | U1 | U2 | L0 (b : Bool) | LD
  deriving DecidableEq, Fintype

/-- Tags of the states of the bottom-row automaton. -/
inductive KT
  | k0 | k1 | kz | seg | nsa | nsb0 | nsb1 | nsc (f1 f2 : Bool) | kr | kf
  deriving DecidableEq, Fintype

/-- Tags of the states of the tile comparison. -/
inductive GT
  | q0 | p | p' | f
  deriving DecidableEq

instance : Fintype GT := ⟨{.q0, .p, .p', .f}, by intro v; cases v <;> simp⟩

/-- Tags of the states of the bit comparison. -/
inductive DT
  | q0 | q1 | q2 (b : Bool) | q3 (b : Bool) | q4 (b : Bool) | q5
  deriving DecidableEq, Fintype

/-- Tags of the states of the automaton of local errors. -/
inductive FT
  | init | mid (m : Mode) (c : CT) | final
  deriving DecidableEq, Fintype

/-- Tags of the states. -/
inductive ST
  | u
  | k (q : KT)
  | dd (i : Bool)
  | f (q : FT)
  | g (b : Bool) (q : GT)
  | dg (q : DT)
  | c0 (b i : Bool)
  | cD (i : Bool)
  deriving DecidableEq, Fintype

/-- The tags of the interpretation. -/
inductive Tag
  | ltr (l : LT)
  | var (v : VT)
  | atom (a : AT)
  | st (s : ST)
  | ent (s : ST) (l : LT)
  | bound
  deriving DecidableEq, Fintype

/-! ### Tags of semantic values, and back -/

variable {A : Type}

def tagC : Ltr A → CT
  | .dollar => .dollar
  | .fin => .fin
  | .tile _ r => .tile r
  | .bit _ b c => .bit b c

def coC : Ltr A → Option A
  | .tile t _ => some t
  | .bit d _ _ => some d
  | _ => none

def decC : CT → A → Ltr A
  | .dollar, _ => .dollar
  | .fin, _ => .fin
  | .tile r, a => .tile a r
  | .bit b c, a => .bit a b c

def tagL : FL A → LT
  | .core ℓ => .core (tagC ℓ)
  | .cm0 b => .cm0 b
  | .cmD _ => .cmD
  | .dd => .dd

def coL : FL A → Option A
  | .core ℓ => coC ℓ
  | .cmD d => some d
  | _ => none

def decL : LT → A → FL A
  | .core c, a => .core (decC c a)
  | .cm0 b, _ => .cm0 b
  | .cmD, a => .cmD a
  | .dd, _ => .dd

def tagK : KSt A → KT
  | .k0 => .k0 | .k1 => .k1 | .kz => .kz | .seg _ => .seg | .nsa => .nsa | .nsb0 => .nsb0
  | .nsb1 => .nsb1 | .nsc _ f1 f2 => .nsc f1 f2 | .kr => .kr | .kf => .kf

def coK : KSt A → Option A
  | .seg m => some m
  | .nsc y _ _ => some y
  | _ => none

def decK : KT → A → KSt A
  | .k0, _ => .k0 | .k1, _ => .k1 | .kz, _ => .kz | .seg, a => .seg a | .nsa, _ => .nsa
  | .nsb0, _ => .nsb0 | .nsb1, _ => .nsb1 | .nsc f1 f2, a => .nsc a f1 f2 | .kr, _ => .kr
  | .kf, _ => .kf

def tagG : GSt A → GT
  | .q0 => .q0 | .p _ => .p | .p' _ => .p' | .f => .f

def coG : GSt A → Option A
  | .p t => some t
  | .p' t => some t
  | _ => none

def decG : GT → A → GSt A
  | .q0, _ => .q0 | .p, a => .p a | .p', a => .p' a | .f, _ => .f

def tagD : DSt → DT
  | .q0 => .q0 | .q1 => .q1 | .q2 b => .q2 b | .q3 b => .q3 b | .q4 b => .q4 b | .q5 => .q5

def tagF : FSt A → FT
  | .init => .init | .mid m ℓ => .mid m (tagC ℓ) | .final => .final

def coF : FSt A → Option A
  | .mid _ ℓ => coC ℓ
  | _ => none

/-- Whether a tag of a letter of the encoding uses its coordinate. -/
def usesC : CT → Bool
  | .tile _ => true
  | .bit _ _ => true
  | _ => false

/-- Whether a tag of a letter uses its coordinate. -/
def usesL : LT → Bool
  | .core c => usesC c
  | .cmD => true
  | _ => false

/-- Whether a tag of a state uses its coordinate. -/
def usesS : ST → Bool
  | .k .seg => true
  | .k (.nsc _ _) => true
  | .f (.mid _ c) => usesC c
  | .g _ .p => true
  | .g _ .p' => true
  | .dg _ => true
  | .cD _ => true
  | _ => false

/-- A tile letter starting a row. -/
def isRSc : CT → Bool
  | .tile true => true
  | _ => false

/-- A bit letter. -/
def isBitc : CT → Bool
  | .bit _ _ => true
  | _ => false

/-! ### The formulas of the steps -/

variable {α : Type}

/-- The steps of the bottom-row automaton from a given state. -/
def stepKA : KT → CT → KT → α → α → α → LS.Formula α
  | .k0, .dollar, .k1, _, _, _ => ⊤
  | .k1, .tile true, .kz, _, l, _ => start l
  | .kz, .bit false _, .kz, _, _, _ => ⊤
  | .seg, .bit b _, .seg, s, l, r => eq r s ⊓ iff (bc b) (wle l s ⊓ hf l)
  | .nsa, .bit false _, .nsa, _, _, _ => ⊤
  | .nsb0, .bit _ _, .nsb0, _, _, _ => ⊤
  | .nsb0, .bit true _, .nsb1, _, l, _ => ∼(hf l)
  | .nsb1, .bit _ _, .nsb1, _, _, _ => ⊤
  | .nsc f1 f2, .bit b _, .nsc f1' f2', s, l, r =>
      eq r s ⊓ iff (bc f1') (bc f1 ⊔ (eq l s ⊓ bc (!b))) ⊓
        iff (bc f2') (bc f2 ⊔ (bc b ⊓ lt s l))
  | .kr, .tile _, .kr, _, _, _ => ⊤
  | .kr, .bit _ _, .kr, _, _, _ => ⊤
  | .kr, .fin, .kf, _, _, _ => ⊤
  | _, _, _, _, _, _ => ⊥

/-- The steps of the bottom-row automaton from a complete state. -/
def stepKC : CT → KT → α → α → LS.Formula α
  | .tile false, .seg, l, r => first r l ⊓ static r
  | .tile false, .nsa, l, _ => base l
  | .tile false, .nsb0, l, _ => base l
  | .tile false, .nsc f1 f2, l, r => base l ⊓ hf r ⊓ iff (bc f1) (∼(dig r)) ⊓ bc (!f2)
  | .tile true, .kr, _, _ => ⊤
  | .fin, .kf, _, _ => ⊤
  | _, _, _, _ => ⊥

/-- The complete states. -/
def kComplete : KT → Bool
  | .kz => true | .seg => true | .nsa => true | .nsb1 => true | .nsc true true => true
  | _ => false

/-- The steps of the bottom-row automaton. -/
def stepK (q : KT) (c : CT) (q' : KT) (s l r : α) : LS.Formula α :=
  stepKA q c q' s l r ⊔ (bc (kComplete q) ⊓ stepKC c q' l r)

/-- The steps of the tile comparison. -/
def stepG : GT → CT → GT → α → α → α → LS.Formula α
  | .q0, .tile _, .p, _, l, r => eq r l
  | .p, c, .p, s, _, r => eq r s ⊓ bc (!isRSc c)
  | .p, .tile true, .p', s, _, r => eq r s
  | .p, .tile true, .f, s, l, _ => ∼(vert s l)
  | .p', c, .p', s, _, r => eq r s ⊓ bc (!isRSc c)
  | .p', .tile false, .f, s, l, _ => ∼(vert s l)
  | .f, c, .f, _, _, _ => bc (isBitc c)
  | _, _, _, _, _, _ => ⊥

/-- The steps of the bit comparison, the digit being `s`. -/
def stepD : DT → CT → DT → α → α → LS.Formula α
  | .q0, .tile _, .q1, _, _ => ⊤
  | .q1, .bit _ _, .q1, s, l => ∼(eq l s)
  | .q1, .bit b _, .q2 b', s, l => eq l s ⊓ bc (b' == b)
  | .q2 b, c, .q2 b', _, _ => bc (b' == b && !isRSc c)
  | .q2 b, .tile true, .q3 b', _, _ => bc (b' == b)
  | .q2 b, .tile true, .q4 b', _, _ => bc (b' == b)
  | .q3 b, c, .q3 b', _, _ => bc (b' == b && !isRSc c)
  | .q3 b, .tile false, .q4 b', _, _ => bc (b' == b)
  | .q4 b, .bit _ _, .q4 b', s, l => bc (b' == b) ⊓ ∼(eq l s)
  | .q4 b, .bit b' _, .q5, s, l => eq l s ⊓ bc (b' == b)
  | .q5, c, .q5, _, _ => bc (isBitc c)
  | _, _, _, _, _ => ⊥

/-- `Enc.Next` on tags. -/
def nextF : CT → CT → α → α → LS.Formula α
  | .dollar, .tile r, _, _ => bc r
  | .tile _, .bit _ c, _, l => dmax l ⊓ bc c
  | .tile _, .tile r', _, _ => noDig ⊓ bc r'
  | .tile _, .fin, _, _ => noDig
  | .bit b c, .bit _ c', s, l => dpred s l ⊓ bc (c' == (c && b))
  | .bit b c, .tile r', s, _ => dmin s ⊓ bc (r' == (c && b))
  | .bit b c, .fin, s, _ => dmin s ⊓ bc (c && b)
  | _, _, _, _ => ⊥

/-- `Enc.SStart` on tags. -/
def sstartF : Mode → CT → α → LS.Formula α
  | .win, _, _ => ⊤
  | .edgeR, .tile _, x => ∼(edgeR x)
  | .horiz, .tile _, _ => ⊤
  | .incr, .bit _ _, _ => ⊤
  | .noacc, .tile true, x => ∼(acc x)
  | _, _, _ => ⊥

/-- `Enc.SMid` on tags. -/
def smidF : Mode → CT → CT → α → α → LS.Formula α
  | .win, _, _, _, _ => ⊥
  | .edgeR, _, c, _, _ => bc (isBitc c)
  | .horiz, _, c, _, _ => bc (isBitc c)
  | .incr, .bit _ _, .bit _ _, s, l => ∼(eq l s)
  | .incr, .bit _ _, _, _, _ => ⊤
  | .noacc, _, .bit _ _, _, _ => ⊤
  | .noacc, _, .tile false, _, l => ∼(acc l)
  | _, _, _, _, _ => ⊥

/-- `Enc.SStop` on tags. -/
def sstopF : Mode → CT → CT → α → α → LS.Formula α
  | .win, c₁, c, s, l => ∼(nextF c₁ c s l)
  | .edgeR, _, .fin, _, _ => ⊤
  | .edgeR, _, .tile true, _, _ => ⊤
  | .horiz, .tile _, .tile false, s, l => ∼(horiz s l)
  | .incr, .bit b c, .bit b' _, s, l => eq l s ⊓ bc (b' != xor b c)
  | .noacc, _, .fin, _, _ => ⊤
  | _, _, _, _, _ => ⊥

/-- The steps of the automaton of local errors. -/
def stepFF : FT → CT → FT → α → α → α → LS.Formula α
  | .init, c, .mid m c', _, l, r => bc (c' == c) ⊓ eq r l ⊓ sstartF m c l
  | .mid m c₁, c, .mid m' c₁', s, l, r => bc (m' == m && c₁' == c₁) ⊓ eq r s ⊓ smidF m c₁ c s l
  | .mid m c₁, c, .final, s, l, _ => sstopF m c₁ c s l
  | _, _, _, _, _, _ => ⊥

/-- The steps of all the automata, on tags. -/
def stepF : ST → LT → ST → α → α → α → LS.Formula α
  | .u, _, .u, _, _, _ => ⊤
  | .dd false, .dd, .dd true, _, _, _ => ⊤
  | .k q, .core c, .k q', s, l, r => stepK q c q' s l r
  | .f q, .core c, .f q', s, l, r => stepFF q c q' s l r
  | .g b q, .core c, .g b' q', s, l, r => bc (b' == b) ⊓ stepG q c q' s l r
  | .dg q, .core c, .dg q', s, l, r => eq r s ⊓ stepD q c q' s l
  | .c0 b false, .cm0 b', .c0 b'' true, _, _, _ => bc (b' == b && b'' == b)
  | .cD false, .cmD, .cD true, s, l, r => eq l s ⊓ eq r s
  | _, _, _, _, _, _ => ⊥

/-- The step formula on three canonical variables: source state, letter, target state. -/
def stepF3 (s : ST) (l : LT) (r : ST) : LS.Formula (Fin 3) := stepF s l r 0 1 2

/-- The states of the atoms. -/
def stOfF : ST → AT → α → α → LS.Formula α
  | .u, .U1, _, _ => ⊤
  | .u, .U2, _, _ => ⊤
  | .k _, .K, _, _ => ⊤
  | .dd _, .K, _, _ => ⊤
  | .dd _, .L0 _, _, _ => ⊤
  | .dd _, .LD, _, _ => ⊤
  | .f _, .L0 _, _, _ => ⊤
  | .f _, .LD, _, _ => ⊤
  | .g b _, .L0 b', _, _ => bc (b == b')
  | .dg _, .LD, s, a => eq s a
  | .c0 b _, .L0 b', _, _ => bc (b == b')
  | .cD _, .LD, s, a => eq s a
  | _, _, _, _ => ⊥

/-- The initial states. -/
def initS : ST → LS.Formula α
  | .u => ⊤
  | .k .k0 => lin
  | .dd false => ⊤
  | .f .init => ⊤
  | .g _ .q0 => ⊤
  | .dg .q0 => ⊤
  | .c0 _ false => ⊤
  | .cD false => ⊤
  | _ => ⊥

/-- The final states. -/
def finalS : ST → LS.Formula α
  | .u => ⊤
  | .k .kf => ⊤
  | .dd true => ⊤
  | .f .final => ⊤
  | .g _ .f => ⊤
  | .dg .q5 => ⊤
  | .c0 _ true => ⊤
  | .cD true => ⊤
  | _ => ⊥

/-- The source variable of an atom. -/
def srcV : AT → VT
  | .K => .x | .U1 => .x | .U2 => .y' | .L0 _ => .x' | .LD => .x'

/-- The target variable of an atom. -/
def tgtV : AT → VT
  | .K => .y | .U1 => .x' | .U2 => .y | .L0 _ => .y' | .LD => .y'

/-! ### The domain -/

/-- A letter tag holds of its coordinate. -/
def validL : LT → α → LS.Formula α
  | .core (.tile r), x => tile x ⊓ (bc (!r) ⊔ edgeL x)
  | .core (.bit _ _), x => dig x
  | .cmD, x => dig x
  | _, _ => ⊤

/-- A state tag holds of its coordinate. -/
def validS : ST → α → LS.Formula α
  | .dg _, x => dig x
  | .cD _, x => dig x
  | _, _ => ⊤

/-- The coordinate of a letter. -/
def domL (l : LT) (x : α) : LS.Formula α := if usesL l then validL l x else isMin x

/-- The coordinate of a state. -/
def domS (s : ST) (x : α) : LS.Formula α := if usesS s then validS s x else isMin x

/-- The domain of a tag. -/
def dom : Tag → LS.Formula (Fin 2)
  | .ltr l => domL l 0 ⊓ isMin 1
  | .var _ => isMin 0 ⊓ isMin 1
  | .atom .LD => dig 0 ⊓ isMin 1
  | .atom _ => isMin 0 ⊓ isMin 1
  | .st s => domS s 0 ⊓ isMin 1
  | .ent s l => domS s 0 ⊓ domL l 1
  | .bound => isMin 0 ⊓ isMin 1

/-! ### The relations -/

/-- Variables of the target state in the formula of `transOf`. -/
abbrev TV := Option (Option (Fin 2 × Fin 2))

/-- The coordinates of an argument, lifted under two quantifiers. -/
def up (p : Fin 2 × Fin 2) : TV := some (some p)

noncomputable section

/-- The formula of `transOf`: the entry's state is a state of the atom, and a step leads
from it, reading the entry's letter, to a state of the atom. -/
def transOfF (s : ST) (l : LT) (a : AT) : LS.Formula (Fin 2 × Fin 2) :=
  stOfF s a (0, 0) (1, 0) ⊓
    ex (ex (Formula.iSup fun r : ST =>
      domS r none ⊓ isMin (some none) ⊓ (stepF3 s l r).relabel ![up (0, 0), up (0, 1), none] ⊓
        stOfF r a none (up (1, 0))))

/-- The relations of the interpreted structure. -/
def relF : ∀ {n : ℕ}, Language.crpqMin.Relations n → (Fin n → Tag) →
    LS.Formula (Fin n × Fin 2)
  | _, .letter, t => match t 0 with
    | .ltr _ => ⊤
    | _ => ⊥
  | _, .pos, _ => ⊥
  | _, .posLt, _ => ⊥
  | _, .posVar, _ => ⊥
  | _, .atom, t => match t 0 with
    | .atom _ => ⊤
    | _ => ⊥
  | _, .src, t => match t 0, t 1 with
    | .atom a, .var v => bc (srcV a == v)
    | _, _ => ⊥
  | _, .tgt, t => match t 0, t 1 with
    | .atom a, .var v => bc (tgtV a == v)
    | _, _ => ⊥
  | _, .stateOf, t => match t 0, t 1 with
    | .st s, .atom a => stOfF s a (0, 0) (1, 0)
    | _, _ => ⊥
  | _, .initOf, t => match t 0, t 1 with
    | .st s, .atom a => stOfF s a (0, 0) (1, 0) ⊓ initS s
    | _, _ => ⊥
  | _, .initState, t => match t 0, t 1 with
    | .st s, .st s' => bc (s == s') ⊓ eq (0, 0) (1, 0)
    | _, _ => ⊥
  | _, .finalOf, t => match t 0, t 1 with
    | .st s, .atom a => stOfF s a (0, 0) (1, 0) ⊓ finalS s
    | _, _ => ⊥
  | _, .finalState, t => match t 0, t 1 with
    | .st s, .st s' => bc (s == s') ⊓ eq (0, 0) (1, 0)
    | _, _ => ⊥
  | _, .transOf, t => match t 0, t 1 with
    | .ent s l, .atom a => transOfF s l a
    | _, _ => ⊥
  | _, .transSrc, t => match t 0, t 1 with
    | .ent s _, .st s' => bc (s == s') ⊓ eq (0, 0) (1, 0)
    | _, _ => ⊥
  | _, .transLetter, t => match t 0, t 1 with
    | .ent _ l, .ltr l' => bc (l == l') ⊓ eq (0, 1) (1, 0)
    | _, _ => ⊥
  | _, .transTgt, t => match t 0, t 1 with
    | .ent s l, .st r => (stepF3 s l r).relabel ![(0, 0), (0, 1), (1, 0)]
    | _, _ => ⊥
  | _, .bound, t => match t 0 with
    | .bound => ⊤
    | _ => ⊥

/-- **The interpretation.** -/
def interp : RelFOInterpretation LS Language.crpqMin Tag 2 where
  relFormula := relF
  domFormula := dom

end

end Rd
