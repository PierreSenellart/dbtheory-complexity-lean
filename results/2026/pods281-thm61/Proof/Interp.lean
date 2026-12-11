import Proof.Combin
import Proof.Match
import Spec
import DescriptiveComplexity.OrderedComposition
import DescriptiveComplexity.Padding
import DescriptiveComplexity.Relativized

/-!
# The interpretation

A relativized ordered first-order interpretation of the structures of `Spec.lang (m + 1) w`
in triple systems. Its output universe consists of tagged triples of input elements; the tags
are (with `d = true` marking the elements of the new triple `(none, none, none)`, whose
coordinates are all the minimum of the input order):

* `fill f d`: bit positions below the marker, `3|X'| + |Y'| + |Z'|` of them;
* `mark`: the marker position, of rank `L = 3|X'| + |Y'| + |Z'|`;
* `idp c d`: one bit position per value (class `c`, element);
* `tupT d`, `entT c d`: one tuple `T(…)` per triple, with its five entries;
* `tupU c d`, `entU c d`: one tuple `U(v)` per value, with its entry.

The value of class `c` of element `a` is `2 ^ L + 2 ^ ρ` where `ρ` is the rank of the position
`idp c` of `a`; the relation name of `T` is `0`, that of `U` is `1` (a bit at the lowest
position, `fill x1 true`).
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

/-! ### Tags -/

/-- The filler classes: three copies of the first class, one of each other class. -/
inductive FC
  | x1
  | x2
  | x3
  | y
  | z
  deriving DecidableEq

instance : Fintype FC where
  elems := {.x1, .x2, .x3, .y, .z}
  complete := by intro c; cases c <;> decide

theorem FC.sum_univ {M : Type} [AddCommMonoid M] (f : FC → M) :
    ∑ c, f c = f .x1 + f .x2 + f .x3 + f .y + f .z := by
  rw [show (Finset.univ : Finset FC) = {.x1, .x2, .x3, .y, .z} from rfl]
  simp [Finset.sum_insert, add_assoc]

def FC.idx : FC → ℕ
  | .x1 => 0
  | .x2 => 1
  | .x3 => 2
  | .y => 3
  | .z => 4

def FC.ofIdx : ℕ → FC
  | 0 => .x1
  | 1 => .x2
  | 2 => .x3
  | 3 => .y
  | _ => .z

def VC.ofIdx : ℕ → VC
  | 0 => .x
  | 1 => .y1
  | 2 => .z1
  | 3 => .y2
  | _ => .z2

/-- The coordinate (of a triple) read by a value class. -/
def VC.ci : VC → Fin 3
  | .x => 0
  | .y1 => 1
  | .y2 => 1
  | .z1 => 2
  | .z2 => 2

/-- The tags. -/
inductive Tg
  | fill (f : FC) (d : Bool)
  | mark
  | idp (c : VC) (d : Bool)
  | tupT (d : Bool)
  | entT (c : VC) (d : Bool)
  | tupU (c : VC) (d : Bool)
  | entU (c : VC) (d : Bool)
  deriving DecidableEq

def bv (d : Bool) : ℕ := if d then 0 else 5

/-- The code of a tag, defining the order on tags. -/
def Tg.code : Tg → ℕ
  | .fill f d => bv d + f.idx
  | .mark => 10
  | .idp c d => 20 + bv d + c.idx
  | .tupT d => 30 + bv d
  | .entT c d => 40 + bv d + c.idx
  | .tupU c d => 50 + bv d + c.idx
  | .entU c d => 60 + bv d + c.idx

def Tg.decode (n : ℕ) : Tg :=
  let s := n % 10
  let d := decide (s < 5)
  let i := s % 5
  match n / 10 with
  | 0 => .fill (FC.ofIdx i) d
  | 1 => .mark
  | 2 => .idp (VC.ofIdx i) d
  | 3 => .tupT d
  | 4 => .entT (VC.ofIdx i) d
  | 5 => .tupU (VC.ofIdx i) d
  | _ => .entU (VC.ofIdx i) d

theorem Tg.decode_code (t : Tg) : Tg.decode t.code = t := by
  cases t with
  | fill f d => cases f <;> cases d <;> rfl
  | mark => rfl
  | idp c d => cases c <;> cases d <;> rfl
  | tupT d => cases d <;> rfl
  | entT c d => cases c <;> cases d <;> rfl
  | tupU c d => cases c <;> cases d <;> rfl
  | entU c d => cases c <;> cases d <;> rfl

theorem Tg.code_injective : Function.Injective Tg.code := fun a b h => by
  rw [← Tg.decode_code a, ← Tg.decode_code b, h]

instance : LinearOrder Tg := LinearOrder.lift' Tg.code Tg.code_injective

theorem Tg.le_iff {a b : Tg} : a ≤ b ↔ a.code ≤ b.code := Iff.rfl

theorem Tg.lt_iff {a b : Tg} : a < b ↔ a.code < b.code := Iff.rfl

theorem Tg.code_lt (t : Tg) : t.code < 70 := by
  cases t with
  | fill f d => cases f <;> cases d <;> decide
  | mark => decide
  | idp c d => cases c <;> cases d <;> decide
  | tupT d => cases d <;> decide
  | entT c d => cases c <;> cases d <;> decide
  | tupU c d => cases c <;> cases d <;> decide
  | entU c d => cases c <;> cases d <;> decide

instance : Finite Tg :=
  Finite.of_injective (fun t : Tg => (⟨t.code, t.code_lt⟩ : Fin 70))
    fun _ _ h => Tg.code_injective (congrArg Fin.val h)

/-! ### Classification of tags -/

namespace Tg

def isPos : Tg → Bool
  | .fill _ _ => true
  | .mark => true
  | .idp _ _ => true
  | _ => false

def isTup : Tg → Bool
  | .tupT _ => true
  | .tupU _ _ => true
  | _ => false

def isEnt : Tg → Bool
  | .entT _ _ => true
  | .entU _ _ => true
  | _ => false

def isTupU : Tg → Bool
  | .tupU _ _ => true
  | _ => false

def isFill : Tg → Bool
  | .fill _ _ => true
  | _ => false

def isIdpX : Tg → Bool
  | .idp .x _ => true
  | _ => false

/-- The position carrying the value of an entry. -/
def idpOf : Tg → Tg
  | .entT c d => .idp c d
  | .entU c d => .idp c d
  | _ => .mark

/-- The tuple of an entry. -/
def tupOf : Tg → Tg
  | .entT _ d => .tupT d
  | .entU c d => .tupU c d
  | _ => .mark

/-- The coordinate of an entry holding its value's element. -/
def eci : Tg → Fin 3
  | .entT c _ => c.ci
  | _ => 0

end Tg

/-! ### Formula builders -/

/-- The ordered expansion of the language of triple systems. -/
abbrev Lin : Language := Language.tripleSys.sum Language.order

/-- The symbols of the input vocabulary, in the ordered expansion. -/
abbrev xSym : Lin.Relations 1 := Sum.inl tsXEl
abbrev ySym : Lin.Relations 1 := Sum.inl tsYEl
abbrev zSym : Lin.Relations 1 := Sum.inl tsZEl
abbrev tripSym : Lin.Relations 3 := Sum.inl tsTrip

section Builders

variable {α : Type}

def xF (a : α) : Lin.Formula α := Relations.formula₁ xSym (Term.var a)

def yF (a : α) : Lin.Formula α := Relations.formula₁ ySym (Term.var a)

def zF (a : α) : Lin.Formula α := Relations.formula₁ zSym (Term.var a)

def tripF (a b c : α) : Lin.Formula α :=
  Relations.formula tripSym ![Term.var a, Term.var b, Term.var c]

def eqF (a b : α) : Lin.Formula α := Term.equal (Term.var a) (Term.var b)

noncomputable def minF (a : α) : Lin.Formula α := botF (L := Language.tripleSys) a

end Builders

section RealizeBuilders

variable {α A : Type} [Language.tripleSys.Structure A] [LinearOrder A] {v : α → A}

@[simp] theorem realize_xF {a : α} : (xF a).Realize v ↔ TSXEl (v a) := by
  rw [xF, Formula.realize_rel₁]; exact Iff.rfl

@[simp] theorem realize_yF {a : α} : (yF a).Realize v ↔ TSYEl (v a) := by
  rw [yF, Formula.realize_rel₁]; exact Iff.rfl

@[simp] theorem realize_zF {a : α} : (zF a).Realize v ↔ TSZEl (v a) := by
  rw [zF, Formula.realize_rel₁]; exact Iff.rfl

@[simp] theorem realize_tripF {a b c : α} :
    (tripF a b c).Realize v ↔ TSTrip (v a) (v b) (v c) := by
  rw [tripF, realize_rel₃]; exact Iff.rfl

@[simp] theorem realize_eqF {a b : α} : (eqF a b).Realize v ↔ v a = v b := by
  simp [eqF]

@[simp] theorem realize_minF {a : α} : (minF a).Realize v ↔ IsBot (v a) := realize_botF

end RealizeBuilders

/-! ### The domain formulas -/

/-- The class predicate of a filler class, as a formula on the first coordinate. -/
def fclsF : FC → Lin.Formula (Fin 3)
  | .x1 => xF 0
  | .x2 => xF 0
  | .x3 => xF 0
  | .y => yF 0
  | .z => zF 0

/-- The class predicate of a value class, as a formula on the first coordinate. -/
def vclsF : VC → Lin.Formula (Fin 3)
  | .x => xF 0
  | .y1 => yF 0
  | .y2 => yF 0
  | .z1 => zF 0
  | .z2 => zF 0

noncomputable def allMinF : Lin.Formula (Fin 3) := minF 0 ⊓ minF 1 ⊓ minF 2

def diagF (φ : Lin.Formula (Fin 3)) : Lin.Formula (Fin 3) := φ ⊓ eqF 1 0 ⊓ eqF 2 0

def tripDomF : Lin.Formula (Fin 3) := tripF 0 1 2 ⊓ xF 0 ⊓ yF 1 ⊓ zF 2

noncomputable def domF : Tg → Lin.Formula (Fin 3)
  | .fill f d => if d then allMinF else diagF (fclsF f)
  | .mark => allMinF
  | .idp c d => if d then allMinF else diagF (vclsF c)
  | .tupT d => if d then allMinF else tripDomF
  | .entT _ d => if d then allMinF else tripDomF
  | .tupU c d => if d then allMinF else diagF (vclsF c)
  | .entU c d => if d then allMinF else diagF (vclsF c)

/-! ### The interpretation -/

/-- The equality of the coordinates of the two arguments. -/
def eqAllF : Lin.Formula (Fin 2 × Fin 3) := eqF (0, 0) (1, 0) ⊓ eqF (0, 1) (1, 1) ⊓ eqF (0, 2) (1, 2)

/-- Defining formula of `bit`. -/
def bitF (t₁ t₂ : Tg) : Lin.Formula (Fin 2 × Fin 3) :=
  ((if t₁.isEnt ∧ t₂ = .mark then ⊤ else ⊥) ⊔
    (if t₁.isEnt ∧ t₂ = t₁.idpOf then eqF (0, t₁.eci) (1, 0) else ⊥)) ⊔
    (if t₁.isTupU ∧ t₂ = .fill .x1 true then ⊤ else ⊥)

open Classical in
/-- The interpretation, for marked sets of arity `m + 1`, the kind `w` of threshold, and the
choice `prov` of the provenance threshold. -/
noncomputable def interp (m : ℕ) (w prov : Bool) :
    RelFOInterpretation Lin (Spec.lang (m + 1) w) Tg 3 where
  relFormula {n} R :=
    match n, R with
    | _, .le => fun t => lexLeF Language.tripleSys 3 (t 0) (t 1)
    | _, .pos => fun t => if (t 0).isPos then ⊤ else ⊥
    | _, .tup => fun t => if (t 0).isTup then ⊤ else ⊥
    | _, .ent => fun t => if (t 0).isEnt then ⊤ else ⊥
    | _, .entOf => fun t => if (t 0).isEnt ∧ t 1 = (t 0).tupOf then eqAllF else ⊥
    | _, .bit => fun t => bitF (t 0) (t 1)
    | _, .kSet => fun t => if (t 0).isIdpX ∧ ∀ i, i ≠ 0 → t i = .mark then ⊤ else ⊥
    | _, .thSet _ => fun t =>
      if ((t 0).isFill ∨ (prov ∧ (t 0).isIdpX)) ∧ ∀ i, i ≠ 0 → t i = .mark then ⊤ else ⊥
    | _, .thPos _ => fun t => if t 0 = .fill .x1 true then ⊤ else ⊥
    | _, .thNeg _ => fun _ => ⊥
    | _, .thDen _ => fun t => if t 0 = .fill .x1 true then ⊤ else ⊥
  domFormula := domF

end Proof
