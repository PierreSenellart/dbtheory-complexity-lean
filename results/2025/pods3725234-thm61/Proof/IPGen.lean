import DescriptiveComplexity.Problems.ZeroOneIP
import DescriptiveComplexity.OrderWalk
import DescriptiveComplexity.Syntax

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Linear systems over binary numbers, as 0-1 integer programs

A *system* over an ordered vocabulary (`Sys`) has families of numbers, of bits and of rows,
each indexed by triples of elements of the input. A row family has, for each number family,
two incidence formulas (the number appears with coefficient `1`, or its complement
`2^W' − 1 − X` appears with coefficient `1`), and for each bit family three (coefficient `1` on
the bit, `M` on the bit, `M` on its complement), and a right-hand side.

`ipI S` interprets the corresponding 0-1 integer program: every number is written in binary
on the `W' = mN · N²` lowest positions (`N` the size of the input), with complement columns
tied to it by complement rows. `hasSol_iff` states that the program has a solution iff the
system has one in numbers below `2^W'` and bits.
-/

namespace CF.IPGen

open FirstOrder Language Structure DescriptiveComplexity

/-- The ordered expansion of a language. -/
abbrev LO (L : FirstOrder.Language.{0, 0}) : Language := L.sum Language.order

/-- A linear system over binary numbers. -/
structure Sys (L : FirstOrder.Language.{0, 0}) where
  /-- Number families. -/
  NF : Type
  /-- Bit families. -/
  BF : Type
  /-- Row families. -/
  RF : Type
  [nfF : Fintype NF]
  [nfD : DecidableEq NF]
  [bfF : Fintype BF]
  [bfD : DecidableEq BF]
  [rfF : Fintype RF]
  [rfD : DecidableEq RF]
  /-- The number of position blocks of `N²` positions carrying the numbers. -/
  mN : ℕ
  hmN : 2 ≤ mN
  /-- The rows of a family that exist. -/
  dom : RF → (LO L).Formula (Fin 3)
  /-- The number appears with coefficient `1`. -/
  inc : RF → NF → (LO L).Formula (Fin 2 × Fin 3)
  /-- The complement of the number appears with coefficient `1`. -/
  incC : RF → NF → (LO L).Formula (Fin 2 × Fin 3)
  /-- The bit appears with coefficient `1`. -/
  b1 : RF → BF → (LO L).Formula (Fin 2 × Fin 3)
  /-- The bit appears with coefficient `M`. -/
  bM : RF → BF → (LO L).Formula (Fin 2 × Fin 3)
  /-- The complement of the bit appears with coefficient `M`. -/
  bCM : RF → BF → (LO L).Formula (Fin 2 × Fin 3)
  /-- The right-hand side is `2^W' − 1 − [r1]` (otherwise it is `[r1] + [rM] M`). -/
  rW : RF → Bool
  /-- The unit part of the right-hand side. -/
  r1 : RF → (LO L).Formula (Fin 3)
  /-- The right-hand side contains `M`. -/
  rM : RF → Bool

attribute [instance] Sys.nfF Sys.nfD Sys.bfF Sys.bfD Sys.rfF Sys.rfD

/-- The tags of the program. -/
inductive Tg (NF BF RF : Type) (mN : ℕ) : Type
  | pos (j : Fin (mN + 1))
  | num (f : NF) (j : Fin mN)
  | cnum (f : NF) (j : Fin mN)
  | bit (g : BF)
  | cbit (g : BF)
  | row (ρ : RF)
  | crow (f : NF) (j : Fin mN)
  | cbrow (g : BF)
  deriving DecidableEq

section TgFin

variable {NF BF RF : Type} {mN : ℕ}

/-- An encoding of the tags, to derive finiteness. -/
def Tg.toSum : Tg NF BF RF mN →
    Fin (mN + 1) ⊕ (NF × Fin mN) ⊕ (NF × Fin mN) ⊕ BF ⊕ BF ⊕ RF ⊕ (NF × Fin mN) ⊕ BF
  | .pos j => .inl j
  | .num f j => .inr (.inl (f, j))
  | .cnum f j => .inr (.inr (.inl (f, j)))
  | .bit g => .inr (.inr (.inr (.inl g)))
  | .cbit g => .inr (.inr (.inr (.inr (.inl g))))
  | .row ρ => .inr (.inr (.inr (.inr (.inr (.inl ρ)))))
  | .crow f j => .inr (.inr (.inr (.inr (.inr (.inr (.inl (f, j)))))))
  | .cbrow g => .inr (.inr (.inr (.inr (.inr (.inr (.inr g))))))

theorem Tg.toSum_injective : Function.Injective (Tg.toSum (NF := NF) (BF := BF) (RF := RF) (mN := mN)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [Tg.toSum]

instance [Finite NF] [Finite BF] [Finite RF] : Finite (Tg NF BF RF mN) :=
  Finite.of_injective _ Tg.toSum_injective

end TgFin

variable {L : FirstOrder.Language.{0, 0}}

/-! ### Formula builders over 5-tuples -/

section Builders

variable {n : ℕ}

/-- The index coordinates of an argument. -/
def iv (i : Fin n) (k : Fin 3) : Fin n × Fin 5 := (i, ⟨k.val, by omega⟩)

/-- Relabel a formula on (row index, column index) to arguments `i`, `j`. -/
def rel2 (i j : Fin n) (φ : (LO L).Formula (Fin 2 × Fin 3)) : (LO L).Formula (Fin n × Fin 5) :=
  φ.relabel fun p => if p.1 = 0 then iv i p.2 else iv j p.2

/-- Relabel a formula on a row index to argument `i`. -/
def rel1 (i : Fin n) (φ : (LO L).Formula (Fin 3)) : (LO L).Formula (Fin n × Fin 5) :=
  φ.relabel fun k => iv i k

/-- Coordinates `3` and `4` of argument `i` are minima. -/
noncomputable def canonF (i : Fin n) : (LO L).Formula (Fin n × Fin 5) :=
  minF (i, 3) ⊓ minF (i, 4)

/-- Coordinates `0`, `1`, `2` of argument `i` are minima. -/
noncomputable def canonPF (i : Fin n) : (LO L).Formula (Fin n × Fin 5) :=
  minF (i, 0) ⊓ (minF (i, 1) ⊓ minF (i, 2))

/-- Argument `p` is the position carried by the column `j` (same block index checked
separately). -/
noncomputable def posAtF (j p : Fin n) : (LO L).Formula (Fin n × Fin 5) :=
  canonPF p ⊓ (Term.equal (Term.var (p, 3)) (Term.var (j, 3)) ⊓
    Term.equal (Term.var (p, 4)) (Term.var (j, 4)))

/-- Argument `p` is the lowest position, given its block `jp`. -/
noncomputable def minPosF {mN : ℕ} (jp : Fin (mN + 1)) (p : Fin n) : (LO L).Formula (Fin n × Fin 5) :=
  if jp.val = 0 then canonPF p ⊓ canonF p else ⊥

/-- Argument `p` is the position of place value `M = 2 ^ (W' - 1)`, given its block. -/
noncomputable def mPosF {mN : ℕ} (jp : Fin (mN + 1)) (p : Fin n) : (LO L).Formula (Fin n × Fin 5) :=
  if jp.val + 1 = mN then canonPF p ⊓ (maxF (p, 3) ⊓ maxF (p, 4)) else ⊥

/-- Arguments `i` and `j` carry equal tuples. -/
def eqTupF (i j : Fin n) : (LO L).Formula (Fin n × Fin 5) :=
  Term.equal (Term.var (i, 0)) (Term.var (j, 0)) ⊓ (Term.equal (Term.var (i, 1)) (Term.var (j, 1)) ⊓
    (Term.equal (Term.var (i, 2)) (Term.var (j, 2)) ⊓ (Term.equal (Term.var (i, 3)) (Term.var (j, 3)) ⊓
      Term.equal (Term.var (i, 4)) (Term.var (j, 4)))))

/-- The lexicographic order of the tuples of arguments `i` and `j`. -/
noncomputable def lexF (i j : Fin n) : (LO L).Formula (Fin n × Fin 5) :=
  ltF (i, 0) (j, 0) ⊔ (Term.equal (Term.var (i, 0)) (Term.var (j, 0)) ⊓
    (ltF (i, 1) (j, 1) ⊔ (Term.equal (Term.var (i, 1)) (Term.var (j, 1)) ⊓
      (ltF (i, 2) (j, 2) ⊔ (Term.equal (Term.var (i, 2)) (Term.var (j, 2)) ⊓
        (ltF (i, 3) (j, 3) ⊔ (Term.equal (Term.var (i, 3)) (Term.var (j, 3)) ⊓
          leF (i, 4) (j, 4))))))))

end Builders

/-! ### The interpretation -/

section Interp

variable (S : Sys L)

noncomputable instance instFintypeTg : Fintype (Tg S.NF S.BF S.RF S.mN) := Fintype.ofFinite _

/-- The rank of a tag in the order of the program: the position blocks first, in order. -/
noncomputable def tk : Tg S.NF S.BF S.RF S.mN → ℕ
  | .pos j => j.val
  | t => S.mN + 1 + (Fintype.equivFin (Tg S.NF S.BF S.RF S.mN)) t

theorem tk_injective : Function.Injective (tk S) := by
  intro a b h
  have hlt : ∀ t : Tg S.NF S.BF S.RF S.mN, (∀ j, t ≠ .pos j) →
      tk S t = S.mN + 1 + (Fintype.equivFin (Tg S.NF S.BF S.RF S.mN)) t := by
    intro t ht
    cases t with
    | pos j => exact absurd rfl (ht j)
    | _ => rfl
  rcases a with ja | _ | _ | _ | _ | _ | _ | _ <;> rcases b with jb | _ | _ | _ | _ | _ | _ | _ <;>
    first
    | (simp only [tk] at h; exact congrArg _ (Fin.ext h))
    | (simp only [tk] at h; have := ja.2; omega)
    | (simp only [tk] at h; have := jb.2; omega)
    | (simp only [tk, add_right_inj] at h
       exact (Fintype.equivFin _).injective (Fin.ext h))

/-- The coefficient formula. -/
noncomputable def coefF : Tg S.NF S.BF S.RF S.mN → Tg S.NF S.BF S.RF S.mN →
    Tg S.NF S.BF S.RF S.mN → (LO L).Formula (Fin 3 × Fin 5)
  | .row ρ, .num f j, .pos jp =>
    if jp = j.castSucc then canonF 0 ⊓ (rel2 0 1 (S.inc ρ f) ⊓ posAtF 1 2) else ⊥
  | .row ρ, .cnum f j, .pos jp =>
    if jp = j.castSucc then canonF 0 ⊓ (rel2 0 1 (S.incC ρ f) ⊓ posAtF 1 2) else ⊥
  | .row ρ, .bit g, .pos jp =>
    canonF 0 ⊓ (canonF 1 ⊓ ((rel2 0 1 (S.b1 ρ g) ⊓ minPosF jp 2) ⊔
      (rel2 0 1 (S.bM ρ g) ⊓ mPosF jp 2)))
  | .row ρ, .cbit g, .pos jp =>
    canonF 0 ⊓ (canonF 1 ⊓ (rel2 0 1 (S.bCM ρ g) ⊓ mPosF jp 2))
  | .crow f j, .num f' j', .pos jp =>
    if f' = f ∧ j' = j then eqTupF 0 1 ⊓ minPosF jp 2 else ⊥
  | .crow f j, .cnum f' j', .pos jp =>
    if f' = f ∧ j' = j then eqTupF 0 1 ⊓ minPosF jp 2 else ⊥
  | .cbrow g, .bit g', .pos jp =>
    if g' = g then canonF 0 ⊓ (eqTupF 0 1 ⊓ minPosF jp 2) else ⊥
  | .cbrow g, .cbit g', .pos jp =>
    if g' = g then canonF 0 ⊓ (eqTupF 0 1 ⊓ minPosF jp 2) else ⊥
  | _, _, _ => ⊥

/-- The right-hand side formula. -/
noncomputable def rhsF : Tg S.NF S.BF S.RF S.mN → Tg S.NF S.BF S.RF S.mN →
    (LO L).Formula (Fin 2 × Fin 5)
  | .row ρ, .pos jp =>
    canonF 0 ⊓
      (if S.rW ρ then
        (if jp.val < S.mN then canonPF 1 ⊓ ∼(rel1 0 (S.r1 ρ) ⊓ minPosF jp 1) else ⊥)
      else (rel1 0 (S.r1 ρ) ⊓ minPosF jp 1) ⊔ (if S.rM ρ then mPosF jp 1 else ⊥))
  | .crow _ _, .pos jp => minPosF jp 1
  | .cbrow _, .pos jp => canonF 0 ⊓ minPosF jp 1
  | _, _ => ⊥

/-- The order formula. -/
noncomputable def leTF (t t' : Tg S.NF S.BF S.RF S.mN) : (LO L).Formula (Fin 2 × Fin 5) :=
  if tk S t < tk S t' then ⊤ else if tk S t' < tk S t then ⊥ else lexF 0 1

/-- **The interpretation of the program.** -/
noncomputable def ipI : FOInterpretation (LO L) Language.zeroOneIP (Tg S.NF S.BF S.RF S.mN) 5 where
  relFormula {n} R :=
    match n, R with
    | _, .col => fun ts => match ts 0 with
      | .num _ _ | .cnum _ _ => ⊤
      | .bit _ | .cbit _ => canonF 0
      | _ => ⊥
    | _, .row => fun ts => match ts 0 with
      | .row ρ => rel1 0 (S.dom ρ) ⊓ canonF 0
      | .crow _ _ => ⊤
      | .cbrow _ => canonF 0
      | _ => ⊥
    | _, .posn => fun ts => match ts 0 with
      | .pos _ => canonPF 0
      | _ => ⊥
    | _, .coef => fun ts => coefF S (ts 0) (ts 1) (ts 2)
    | _, .rhs => fun ts => rhsF S (ts 0) (ts 1)
    | _, .le => fun ts => leTF S (ts 0) (ts 1)

end Interp

end CF.IPGen
