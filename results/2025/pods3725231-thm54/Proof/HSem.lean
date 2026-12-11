import Proof.Member
import DescriptiveComplexity.Problems.Machine.Defs
import DescriptiveComplexity.Numbers.BinRel

/-!
# Hardness: the timed CEA simulating a machine, semantically

From a machine instance `A` (with a linear order), a timed CEA whose runs
simulate the machine. The tape is held by clocks: for each slot `(p, a)` (a
position and a symbol), a timing clock `w` and a bit clock `z`; the bit is
`1` when both were reset at the same visit of the slot. Each sweep visits the
slots in order, one event per slot. The automaton reaches its accepting
control, where two transitions with the same output reset different clocks,
iff the machine accepts.

This file describes the output structure as Lean predicates.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

/-- The kinds of transitions. -/
inductive TK
  | t0 | ti | til | tia | tm0 | tm1 | tml0 | tml1 | tma0 | tma1 | g1 | g2
  deriving DecidableEq

instance : Fintype TK :=
  ⟨{.t0, .ti, .til, .tia, .tm0, .tm1, .tml0, .tml1, .tma0, .tma1, .g1, .g2},
    fun x => by cases x <;> decide⟩

/-- The kinds of index elements. -/
inductive IK
  | init | acc | ci | cr | z | w | v (k : TK)
  deriving DecidableEq

instance : Fintype IK :=
  ⟨{.init, .acc, .ci, .cr, .z, .w} ∪ Finset.univ.image IK.v, fun x => by
    cases x <;> simp⟩

/-- The tags of the output. -/
inductive HT
  | idx (i : IK) | tr (k : TK) | pn (k : TK) | gn (k : TK) (i : Fin 3)
  deriving DecidableEq

instance : Fintype HT :=
  ⟨Finset.univ.image HT.idx ∪ Finset.univ.image HT.tr ∪ Finset.univ.image HT.pn ∪
    (Finset.univ : Finset (TK × Fin 3)).image (fun q => HT.gn q.1 q.2), fun x => by
    cases x <;> simp⟩

/-- The rank of a transition kind. -/
def tkR : TK → ℕ
  | .t0 => 0 | .ti => 1 | .til => 2 | .tia => 3 | .tm0 => 4 | .tm1 => 5 | .tml0 => 6
  | .tml1 => 7 | .tma0 => 8 | .tma1 => 9 | .g1 => 10 | .g2 => 11

theorem tkR_lt (k : TK) : tkR k < 12 := by cases k <;> decide

theorem tkR_inj {k k' : TK} (h : tkR k = tkR k') : k = k' := by
  cases k <;> cases k' <;> first | rfl | (simp [tkR] at h)

/-- The rank of an index kind. -/
def ikR : IK → ℕ
  | .init => 0 | .acc => 1 | .ci => 2 | .cr => 3 | .z => 4 | .w => 5 | .v k => 6 + tkR k

/-- The rank of a tag. -/
def htR : HT → ℕ
  | .idx i => ikR i
  | .tr k => 18 + tkR k
  | .pn k => 30 + tkR k
  | .gn k i => 42 + 3 * tkR k + i.val

theorem htR_inj {t t' : HT} (h : htR t = htR t') : t = t' := by
  cases t with
  | idx i =>
    cases t' with
    | idx i' =>
      cases i <;> cases i' <;> simp only [htR, ikR] at h <;>
        first | rfl | omega | (have := tkR_lt ‹_›; omega) |
          (rename_i k k'; rw [tkR_inj (by omega : tkR k = tkR k')])
    | tr k' => cases i <;> simp only [htR, ikR] at h <;> have := tkR_lt k' <;>
        first | omega | (have := tkR_lt ‹TK›; omega)
    | pn k' => cases i <;> simp only [htR, ikR] at h <;> have := tkR_lt k' <;>
        first | omega | (have := tkR_lt ‹TK›; omega)
    | gn k' j => cases i <;> simp only [htR, ikR] at h <;> have := tkR_lt k' <;>
        first | omega | (have := tkR_lt ‹TK›; omega)
  | tr k =>
    cases t' with
    | idx i' => cases i' <;> simp only [htR, ikR] at h <;> have := tkR_lt k <;>
        first | omega | (have := tkR_lt ‹TK›; omega)
    | tr k' => simp only [htR] at h; rw [tkR_inj (by omega : tkR k = tkR k')]
    | pn k' => simp only [htR] at h; have := tkR_lt k; omega
    | gn k' j => simp only [htR] at h; have := tkR_lt k; omega
  | pn k =>
    cases t' with
    | idx i' => cases i' <;> simp only [htR, ikR] at h <;> have := tkR_lt k <;>
        first | omega | (have := tkR_lt ‹TK›; omega)
    | tr k' => simp only [htR] at h; have := tkR_lt k'; omega
    | pn k' => simp only [htR] at h; rw [tkR_inj (by omega : tkR k = tkR k')]
    | gn k' j => simp only [htR] at h; have := tkR_lt k; omega
  | gn k i =>
    cases t' with
    | idx i' => cases i' <;> simp only [htR, ikR] at h <;> have := tkR_lt k <;>
        first | omega | (have := tkR_lt ‹TK›; omega)
    | tr k' => simp only [htR] at h; have := tkR_lt k'; omega
    | pn k' => simp only [htR] at h; have := tkR_lt k'; omega
    | gn k' j =>
      simp only [htR] at h
      have hi := i.isLt; have hj := j.isLt
      have e1 : tkR k = tkR k' := by omega
      rw [tkR_inj e1]
      have : i.val = j.val := by omega
      rw [Fin.ext this]

/-! ### The machine, read on the ordered input -/

section MachineSem

variable {A : Type} [Language.turing.Structure A] [LinearOrder A]

/-- The least element. -/
def IsMinA (a : A) : Prop := ∀ b, a ≤ b

/-- The order of slots. -/
def SlLt (p a p' a' : A) : Prop := p < p' ∨ (p = p' ∧ a < a')

/-- The first slot. -/
def FirstSlot (p a : A) : Prop := TMPosn p ∧ ∀ p' a', TMPosn p' → ¬ SlLt p' a' p a
/-- The last slot. -/
def LastSlot (p a : A) : Prop := TMPosn p ∧ ∀ p' a', TMPosn p' → ¬ SlLt p a p' a'
/-- The next slot. -/
def NextSlot (p a p' a' : A) : Prop :=
  TMPosn p ∧ TMPosn p' ∧ SlLt p a p' a' ∧
    ∀ p'' a'', TMPosn p'' → ¬ (SlLt p a p'' a'' ∧ SlLt p'' a'' p' a')

/-- The initial tape. -/
def ITape (p a : A) : Prop := TMInp p a ∨ ((∀ b, ¬ TMInp p b) ∧ TMBlank a)

/-- The head move of a transition. -/
def Move (τ h h' : A) : Prop :=
  (TMRight τ ∧ SuccPos TMLe TMPosn h h') ∨ (¬ TMRight τ ∧ SuccPos TMLe TMPosn h' h)

/-- The machine is well-formed. -/
def MWF (A : Type) [Language.turing.Structure A] : Prop := (tmData A).WellFormed

/-- All coordinates minimal. -/
def AllMin (x : Fin 5 → A) : Prop := ∀ i, IsMinA (x i)

/-- Coordinates `2, 3, 4` minimal. -/
def Tail2 (x : Fin 5 → A) : Prop := IsMinA (x 2) ∧ IsMinA (x 3) ∧ IsMinA (x 4)

/-- Coordinates `3, 4` minimal. -/
def Tail3 (x : Fin 5 → A) : Prop := IsMinA (x 3) ∧ IsMinA (x 4)

/-- The head slot is read by the transition. -/
def ReadAtLast (τ h : A) : Prop := ∀ p a, LastSlot p a → p = h → TMRead τ a

/-- The domain of transition tags. -/
def TDom (k : TK) (x : Fin 5 → A) : Prop :=
  MWF A ∧
  match k with
  | .t0 => AllMin x
  | .ti => TMPosn (x 0) ∧ ¬ LastSlot (x 0) (x 1) ∧ Tail2 x
  | .til => TMTr (x 0) ∧ (∃ q, TMStart q ∧ TMSrc (x 0) q) ∧ TMWrite (x 0) (x 1) ∧ Tail2 x
  | .tia => AllMin x ∧ ∃ q : A, TMStart q ∧ TMAcc q
  | .tm0 => TMTr (x 0) ∧ TMPosn (x 2) ∧ TMPosn (x 3) ∧ ¬ LastSlot (x 3) (x 4)
  | .tm1 => TMTr (x 0) ∧ TMPosn (x 2) ∧ TMPosn (x 3) ∧ ¬ LastSlot (x 3) (x 4) ∧
      (x 3 = x 2 → TMRead (x 0) (x 4))
  | .tml0 => TMTr (x 0) ∧ TMPosn (x 2) ∧ TMTr (x 3) ∧ (∃ q, TMDst (x 0) q ∧ TMSrc (x 3) q) ∧
      TMWrite (x 3) (x 4) ∧ ∃ h', Move (x 0) (x 2) h'
  | .tml1 => TMTr (x 0) ∧ TMPosn (x 2) ∧ TMTr (x 3) ∧ (∃ q, TMDst (x 0) q ∧ TMSrc (x 3) q) ∧
      TMWrite (x 3) (x 4) ∧ (∃ h', Move (x 0) (x 2) h') ∧ ReadAtLast (x 0) (x 2)
  | .tma0 => TMTr (x 0) ∧ TMPosn (x 2) ∧ (∃ q, TMDst (x 0) q ∧ TMAcc q) ∧
      (∃ h', Move (x 0) (x 2) h') ∧ Tail3 x
  | .tma1 => TMTr (x 0) ∧ TMPosn (x 2) ∧ (∃ q, TMDst (x 0) q ∧ TMAcc q) ∧
      (∃ h', Move (x 0) (x 2) h') ∧ Tail3 x ∧ ReadAtLast (x 0) (x 2)
  | .g1 => AllMin x
  | .g2 => AllMin x

/-- The domain of index tags. -/
def IDom : IK → (Fin 5 → A) → Prop
  | .init, x => AllMin x
  | .acc, x => AllMin x
  | .ci, x => TMPosn (x 0) ∧ Tail2 x
  | .cr, x => TMTr (x 0) ∧ TMPosn (x 2) ∧ TMPosn (x 3)
  | .z, x => TMPosn (x 0) ∧ Tail2 x
  | .w, x => TMPosn (x 0) ∧ Tail2 x
  | .v k, x => TDom k x

/-- The domain of tags. -/
def HDom : HT → (Fin 5 → A) → Prop
  | .idx i => IDom i
  | .tr k => TDom k
  | .pn k => TDom k
  | .gn k _ => TDom k

end MachineSem

/-! ### The output structure -/

section Output

variable (A : Type) [Language.turing.Structure A] [LinearOrder A]

/-- The output universe. -/
def OU : Type := {x : HT × (Fin 5 → A) // HDom x.1 x.2}

variable {A}

/-- Guarded transitions. -/
def isTM : TK → Bool
  | .tm0 | .tm1 | .tml0 | .tml1 | .tma0 | .tma1 => true
  | _ => false

/-- Transitions reading a bit `1`. -/
def bit1 : TK → Bool
  | .tm1 | .tml1 | .tma1 => true
  | _ => false

/-- Transitions at the last slot. -/
def atLast : TK → Bool
  | .tml0 | .tml1 | .tma0 | .tma1 => true
  | _ => false

/-- The slot of a guarded transition. -/
def SlotOf (k : TK) (x : Fin 5 → A) (p a : A) : Prop :=
  if atLast k then LastSlot p a else p = x 3 ∧ a = x 4

/-- The sort of an element. -/
def kindT : HT → Kind
  | .idx _ => .idx
  | .tr _ => .trans
  | .pn _ => .pTop
  | .gn _ ⟨0, _⟩ => .cAnd
  | .gn k _ => if isTM k then .cAtom else .cTop

/-- The clock tuple of a slot. -/
def ClockT (p a : A) (y : Fin 5 → A) : Prop := y 0 = p ∧ y 1 = a ∧ Tail2 y

/-- The source of a transition. -/
def SrcR (k : TK) (x : Fin 5 → A) (t : HT) (y : Fin 5 → A) : Prop :=
  match k with
  | .t0 => t = .idx .init ∧ AllMin y
  | .ti => t = .idx .ci ∧ ClockT (x 0) (x 1) y
  | .til | .tia => t = .idx .ci ∧ LastSlot (y 0) (y 1) ∧ Tail2 y
  | .tm0 | .tm1 => t = .idx .cr ∧ y = x
  | .tml0 | .tml1 | .tma0 | .tma1 =>
      t = .idx .cr ∧ y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = x 2 ∧ LastSlot (y 3) (y 4)
  | .g1 | .g2 => t = .idx .acc ∧ AllMin y

/-- The target of a transition. -/
def DstR (k : TK) (x : Fin 5 → A) (t : HT) (y : Fin 5 → A) : Prop :=
  match k with
  | .t0 => t = .idx .ci ∧ FirstSlot (y 0) (y 1) ∧ Tail2 y
  | .ti => t = .idx .ci ∧ NextSlot (x 0) (x 1) (y 0) (y 1) ∧ Tail2 y
  | .til => t = .idx .cr ∧ y 0 = x 0 ∧ y 1 = x 1 ∧ MinPos TMLe TMPosn (y 2) ∧ FirstSlot (y 3) (y 4)
  | .tm0 | .tm1 =>
      t = .idx .cr ∧ y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = x 2 ∧ NextSlot (x 3) (x 4) (y 3) (y 4)
  | .tml0 | .tml1 =>
      t = .idx .cr ∧ y 0 = x 3 ∧ y 1 = x 4 ∧ Move (x 0) (x 2) (y 2) ∧ FirstSlot (y 3) (y 4)
  | .tia | .tma0 | .tma1 | .g1 | .g2 => t = .idx .acc ∧ AllMin y

/-- The new bit written by a guarded transition at slot `(p, a)`. -/
def NewBit (k : TK) (x : Fin 5 → A) (p a : A) : Prop :=
  if bit1 k then p ≠ x 2 ∨ a = x 1 else p = x 2 ∧ a = x 1

/-- The resets of a transition. -/
def ResetR (k : TK) (x : Fin 5 → A) (t : HT) (y : Fin 5 → A) : Prop :=
  match k with
  | .t0 => (t = .idx .w ∨ t = .idx .z) ∧ TMPosn (y 0) ∧ Tail2 y
  | .ti => ClockT (x 0) (x 1) y ∧ (t = .idx .w ∨ (t = .idx .z ∧ ITape (x 0) (x 1)))
  | .til | .tia => LastSlot (y 0) (y 1) ∧ Tail2 y ∧
      (t = .idx .w ∨ (t = .idx .z ∧ ITape (y 0) (y 1)))
  | .tm0 | .tm1 | .tml0 | .tml1 | .tma0 | .tma1 =>
      SlotOf k x (y 0) (y 1) ∧ Tail2 y ∧ (t = .idx .w ∨ (t = .idx .z ∧ NewBit k x (y 0) (y 1)))
  | .g1 => False
  | .g2 => t = .idx .w ∧ FirstSlot (y 0) (y 1) ∧ Tail2 y

/-- The relations of the output structure. -/
def OURel : ∀ {n : ℕ}, Rel n → (Fin n → OU A) → Prop
  | _, .lt, xs => htR (xs 0).1.1 < htR (xs 1).1.1 ∨
      ((xs 0).1.1 = (xs 1).1.1 ∧ toLex (xs 0).1.2 < toLex (xs 1).1.2)
  | _, .kind k, xs => kindT (xs 0).1.1 = k
  | _, .state, xs => ∃ i, (xs 0).1.1 = .idx i
  | _, .var, xs => ∃ i, (xs 0).1.1 = .idx i
  | _, .clock, xs => ∃ i, (xs 0).1.1 = .idx i
  | _, .init, xs => (xs 0).1.1 = .idx .init
  | _, .final, _ => False
  | _, .src, xs => ∃ k, (xs 0).1.1 = .tr k ∧ SrcR k (xs 0).1.2 (xs 1).1.1 (xs 1).1.2
  | _, .dst, xs => ∃ k, (xs 0).1.1 = .tr k ∧ DstR k (xs 0).1.2 (xs 1).1.1 (xs 1).1.2
  | _, .label, xs => ∃ k, (xs 0).1.1 = .tr k ∧ k ≠ .g1 ∧ k ≠ .g2 ∧
      (xs 1).1.1 = .idx (.v k) ∧ (xs 1).1.2 = (xs 0).1.2
  | _, .reset, xs => ∃ k, (xs 0).1.1 = .tr k ∧ ResetR k (xs 0).1.2 (xs 1).1.1 (xs 1).1.2
  | _, .pRoot, xs => ∃ k, (xs 0).1.1 = .tr k ∧ (xs 1).1.1 = .pn k ∧ (xs 1).1.2 = (xs 0).1.2
  | _, .gRoot, xs => ∃ k, (xs 0).1.1 = .tr k ∧ (xs 1).1.1 = .gn k 0 ∧ (xs 1).1.2 = (xs 0).1.2
  | _, .left, xs => ∃ k, (xs 0).1.1 = .gn k 0 ∧ (xs 1).1.1 = .gn k 1 ∧ (xs 1).1.2 = (xs 0).1.2
  | _, .right, xs => ∃ k, (xs 0).1.1 = .gn k 0 ∧ (xs 1).1.1 = .gn k 2 ∧ (xs 1).1.2 = (xs 0).1.2
  | _, .aclock, xs => ∃ k, isTM k ∧
      (((xs 0).1.1 = .gn k 1 ∧ (xs 1).1.1 = .idx .w) ∨ ((xs 0).1.1 = .gn k 2 ∧ (xs 1).1.1 = .idx .z)) ∧
      SlotOf k (xs 0).1.2 ((xs 1).1.2 0) ((xs 1).1.2 1) ∧ Tail2 (xs 1).1.2
  | _, .op c, xs => ∃ k, isTM k ∧ (((xs 0).1.1 = .gn k 1 ∧ c = .eq) ∨
      ((xs 0).1.1 = .gn k 2 ∧ c = if bit1 k then .eq else .gt))
  | _, .neg, _ => False
  | _, .idBit, _ => False
  | _, .numBit, xs => ∃ k, isTM k ∧ ((xs 0).1.1 = .gn k 1 ∨ (xs 0).1.1 = .gn k 2) ∧
      (xs 1).1.1 = .idx .init ∧ AllMin (xs 1).1.2
  | _, .denBit, xs => ∃ k, isTM k ∧ ((xs 0).1.1 = .gn k 1 ∨ (xs 0).1.1 = .gn k 2) ∧
      (xs 1).1.1 = .idx .init ∧ AllMin (xs 1).1.2

instance : L.Structure (OU A) where
  funMap f := isEmptyElim f
  RelMap R xs := OURel R xs

end Output

end Proof
