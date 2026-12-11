import Proof.Formulas
import Proof.Els
import Spec
import DescriptiveComplexity.Relativized

/-!
# The interpretation

The hard query, written as a token string with numbers in binary, by a relativized
first-order interpretation of dimension 4 over the ordered tiling instance.

The elements of the output are tagged quadruples. They are ordered by a *key*, a list
of constants and coordinates compared lexicographically; the key lays out the token
string: the empty output tuple, the atoms (`K`, `L_*`, then `L_a` for the digits `a`
in increasing order), each with its source, its automaton (initial states, final
states, transitions) and its target, then the bit positions, which are the
identifiers (states, letters, variables). A number token has a single bit, at the
position of the identifier it names.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

/-! ### Tags -/

/-- The parts of an atom. -/
inductive Part
  | item | src | init (s : STag) | initClose | final (s : STag) | finalClose
  | trans (n : Rule) (sub : Fin 4) | transClose | tgt
  deriving DecidableEq

/-- The tags of the output elements. -/
inductive Tag
  | outClose | atom (κ : Kind) (pt : Part) | atomsClose | stop
  | posS (s : STag) | posL (l : LTag) | posV (v : Fin 4)
  deriving DecidableEq

/-- An injective code of the parts. -/
def Part.enc : Part → Fin 9 × STag × Rule × Fin 4
  | .item => (0, .kS, .kh1, 0)
  | .src => (1, .kS, .kh1, 0)
  | .init s => (2, s, .kh1, 0)
  | .initClose => (3, .kS, .kh1, 0)
  | .final s => (4, s, .kh1, 0)
  | .finalClose => (5, .kS, .kh1, 0)
  | .trans n sub => (6, .kS, n, sub)
  | .transClose => (7, .kS, .kh1, 0)
  | .tgt => (8, .kS, .kh1, 0)

theorem Part.enc_injective : Function.Injective Part.enc := by
  intro a b h
  cases a <;> cases b <;> simp_all [Part.enc]

instance : Finite Part := Finite.of_injective _ Part.enc_injective

/-- An injective code of the tags. -/
def Tag.enc : Tag → Fin 7 × Kind × Part × STag × LTag × Fin 4
  | .outClose => (0, .K, .item, .kS, .tile, 0)
  | .atom κ pt => (1, κ, pt, .kS, .tile, 0)
  | .atomsClose => (2, .K, .item, .kS, .tile, 0)
  | .stop => (3, .K, .item, .kS, .tile, 0)
  | .posS s => (4, .K, .item, s, .tile, 0)
  | .posL l => (5, .K, .item, .kS, l, 0)
  | .posV v => (6, .K, .item, .kS, .tile, v)

theorem Tag.enc_injective : Function.Injective Tag.enc := by
  intro a b h
  cases a <;> cases b <;> simp_all [Tag.enc]

instance : Finite Tag := Finite.of_injective _ Tag.enc_injective

/-! ### Indices of state tags, letter tags and rules -/

/-- Index of a state tag. -/
noncomputable def sIdx (s : STag) : ℕ := (Fintype.equivFin STag s).val
/-- Index of a letter tag. -/
noncomputable def lIdx (l : LTag) : ℕ := (Fintype.equivFin LTag l).val
/-- Index of a rule. -/
noncomputable def rIdx (n : Rule) : ℕ := (Fintype.equivFin Rule n).val

/-- The state tags, in index order. -/
noncomputable def stagList : List STag :=
  (List.finRange (Fintype.card STag)).map (Fintype.equivFin STag).symm
/-- The letter tags, in index order. -/
noncomputable def ltagList : List LTag :=
  (List.finRange (Fintype.card LTag)).map (Fintype.equivFin LTag).symm
/-- The rules, in index order. -/
noncomputable def ruleList : List Rule :=
  (List.finRange (Fintype.card Rule)).map (Fintype.equivFin Rule).symm

/-- The rank of an atom kind. -/
def Kind.rk : Kind → ℕ
  | .K => 0
  | .Ls => 1
  | .Ld => 2

/-! ### Keys -/

/-- The shape of the key of a tag: constants, and coordinates. -/
noncomputable def Part.shape : Part → List (ℕ ⊕ Fin 4)
  | .item => [.inl 0]
  | .src => [.inl 1]
  | .init s => [.inl 2, .inl (sIdx s)]
  | .initClose => [.inl 3]
  | .final s => [.inl 4, .inl (sIdx s)]
  | .finalClose => [.inl 5]
  | .trans n sub => [.inl 6, .inl (rIdx n), .inr 1, .inr 2, .inr 3, .inl sub.val]
  | .transClose => [.inl 7]
  | .tgt => [.inl 8]

/-- The shape of the key of a tag. -/
noncomputable def Tag.shape : Tag → List (ℕ ⊕ Fin 4)
  | .outClose => [.inl 0]
  | .atom κ pt => [.inl 1, .inl κ.rk, .inr 0] ++ pt.shape
  | .atomsClose => [.inl 2]
  | .stop => [.inl 3]
  | .posS s => [.inl 4, .inl 0, .inl (sIdx s), .inr 0]
  | .posL l => [.inl 4, .inl 1, .inl (lIdx l), .inr 0]
  | .posV v => [.inl 4, .inl 2, .inl v.val]

section Keys

variable {A : Type} [LinearOrder A]

/-- Comparison of key entries: constants before coordinates. -/
def EltLt : ℕ ⊕ A → ℕ ⊕ A → Prop
  | .inl m, .inl n => m < n
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr a, .inr b => a < b

/-- Lexicographic comparison of keys. -/
def KeyLt : List (ℕ ⊕ A) → List (ℕ ⊕ A) → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | a :: s, b :: s' => EltLt a b ∨ (a = b ∧ KeyLt s s')

/-- The key of a tagged quadruple. -/
noncomputable def key (t : Tag) (x : Fin 4 → A) : List (ℕ ⊕ A) := t.shape.map (Sum.map id x)

end Keys

/-! ### The formulas -/

/-- Comparison of key entries, as a formula. -/
noncomputable def eltLtF : ℕ ⊕ Fin 4 → ℕ ⊕ Fin 4 → WL.Formula (Fin 2 × Fin 4)
  | .inl m, .inl n => boolF (decide (m < n))
  | .inl _, .inr _ => ⊤
  | .inr _, .inl _ => ⊥
  | .inr i, .inr j => ltF (0, i) (1, j)

/-- Equality of key entries, as a formula. -/
noncomputable def eltEqF : ℕ ⊕ Fin 4 → ℕ ⊕ Fin 4 → WL.Formula (Fin 2 × Fin 4)
  | .inl m, .inl n => boolF (decide (m = n))
  | .inl _, .inr _ => ⊥
  | .inr _, .inl _ => ⊥
  | .inr i, .inr j => eqF (0, i) (1, j)

/-- Lexicographic comparison of keys, as a formula. -/
noncomputable def lexF : List (ℕ ⊕ Fin 4) → List (ℕ ⊕ Fin 4) → WL.Formula (Fin 2 × Fin 4)
  | [], [] => ⊥
  | [], _ :: _ => ⊤
  | _ :: _, [] => ⊥
  | a :: s, b :: s' => eltLtF a b ⊔ (eltEqF a b ⊓ lexF s s')

/-- The instance's order is linear. -/
noncomputable def linF {α : Type} : WL.Formula α :=
  BoundedFormula.all (Relations.boundedFormula₂ wtLeS (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0)))
  ⊓ BoundedFormula.all (BoundedFormula.all (BoundedFormula.all
      ((Relations.boundedFormula₂ wtLeS (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))).imp
        ((Relations.boundedFormula₂ wtLeS (Term.var (Sum.inr 1)) (Term.var (Sum.inr 2))).imp
          (Relations.boundedFormula₂ wtLeS (Term.var (Sum.inr 0)) (Term.var (Sum.inr 2)))))))
  ⊓ BoundedFormula.all (BoundedFormula.all
      ((Relations.boundedFormula₂ wtLeS (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))).imp
        ((Relations.boundedFormula₂ wtLeS (Term.var (Sum.inr 1)) (Term.var (Sum.inr 0))).imp
          (Term.bdEqual (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))))))
  ⊓ BoundedFormula.all (BoundedFormula.all
      ((Relations.boundedFormula₂ wtLeS (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))) ⊔
        (Relations.boundedFormula₂ wtLeS (Term.var (Sum.inr 1)) (Term.var (Sum.inr 0)))))

/-- All the listed coordinates are the least element. -/
noncomputable def allMinF : List (Fin 4) → WL.Formula (Fin 4)
  | [] => ⊤
  | i :: l => isMinF i ⊓ allMinF l

/-- A state identifier is well formed. -/
noncomputable def okSF (s : STag) (i : Fin 4) : WL.Formula (Fin 4) := boolF s.coord ⊔ isMinF i
/-- A letter identifier is well formed. -/
noncomputable def okLF (l : LTag) (i : Fin 4) : WL.Formula (Fin 4) := boolF l.coord ⊔ isMinF i

/-- The index of an atom. -/
noncomputable def atomJF : Kind → WL.Formula (Fin 4)
  | .K => isMinF 0
  | .Ls => isMinF 0
  | .Ld => digF 0

/-- The domain of the parts of an atom. -/
noncomputable def partDomF (κ : Kind) : Part → WL.Formula (Fin 4)
  | .trans n _ => boolF (n.applies κ) ⊓ (okSF n.tags.1 1 ⊓ (okLF n.tags.2.1 2 ⊓
      (okSF n.tags.2.2 3 ⊓ ruleF n)))
  | .init s => boolF (decide (s ∈ inits κ)) ⊓ allMinF [1, 2, 3]
  | .final s => boolF (decide (s ∈ finals κ)) ⊓ allMinF [1, 2, 3]
  | _ => allMinF [1, 2, 3]

/-- **The domain formulas.** -/
noncomputable def domF : Tag → WL.Formula (Fin 4)
  | .outClose => allMinF [0, 1, 2, 3]
  | .atom κ pt => atomJF κ ⊓ partDomF κ pt
  | .atomsClose => allMinF [0, 1, 2, 3]
  | .stop => allMinF [0, 1, 2, 3]
  | .posS s => okSF s 0 ⊓ allMinF [1, 2, 3]
  | .posL l => okLF l 0 ⊓ allMinF [1, 2, 3]
  | .posV _ => allMinF [0, 1, 2, 3]

/-- The identifier a number token names: the tag of its bit position, and the
coordinate of the number token giving the coordinate of the bit position. -/
def identOf : Tag → Option (Tag × Fin 4)
  | .atom κ .src => some (.posV (if κ = .K then 0 else 2), 1)
  | .atom κ .tgt => some (.posV (if κ = .K then 1 else 3), 1)
  | .atom _ (.init s) => some (.posS s, 1)
  | .atom _ (.final s) => some (.posS s, 1)
  | .atom _ (.trans n sub) =>
    if sub = 1 then some (.posS n.tags.1, 1)
    else if sub = 2 then some (.posL n.tags.2.1, 2)
    else if sub = 3 then some (.posS n.tags.2.2, 3)
    else none
  | _ => none

def Tag.isPos : Tag → Bool
  | .posS _ | .posL _ | .posV _ => true
  | _ => false

def Tag.isNum (t : Tag) : Bool := (identOf t).isSome

def Tag.isItem : Tag → Bool
  | .atom _ .item => true
  | .atom _ (.trans _ sub) => sub = 0
  | _ => false

def Tag.isClose : Tag → Bool
  | .outClose | .atom _ .initClose | .atom _ .finalClose | .atom _ .transClose | .atomsClose => true
  | _ => false

def Tag.isStop : Tag → Bool
  | .stop => true
  | _ => false

/-- The bit relation, as a formula. -/
noncomputable def bitTF (t₁ t₂ : Tag) : WL.Formula (Fin 2 × Fin 4) :=
  match identOf t₁ with
  | some (t, c) => boolF (decide (t = t₂)) ⊓ eqF (0, c) (1, 0)
  | none => ⊥

/-- **The interpretation.** -/
noncomputable def interp : RelFOInterpretation WL Spec.ucrpqTok Tag 4 where
  relFormula {n} R :=
    match n, R with
    | _, .lt => fun ts => lexF (ts 0).shape (ts 1).shape
    | _, .pos => fun ts => linF ⊓ boolF (ts 0).isPos
    | _, .bit => fun ts => linF ⊓ bitTF (ts 0) (ts 1)
    | _, .num => fun ts => linF ⊓ boolF (ts 0).isNum
    | _, .item => fun ts => linF ⊓ boolF (ts 0).isItem
    | _, .close => fun ts => linF ⊓ boolF (ts 0).isClose
    | _, .stop => fun ts => linF ⊓ boolF (ts 0).isStop
  domFormula := domF

end Proof
