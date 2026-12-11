import Proof.Cond
import Spec

/-!
# The interpretation: tags, encodings and transition schemas

The output structure has universe `Tag × A` (dimension one). An element is a letter, an
atom, a variable, the disjunct, one of the two bound elements, or an automaton state, and
carries one element of the instance as parameter (the least element when it needs none).
-/

namespace VM

open DescriptiveComplexity FirstOrder Language

/-- Letter tags. -/
inductive LTg where
  | start | sep | fin | ma | mb | mc
  | bit (b : Bool)
  | tile
  deriving DecidableEq, Fintype

/-- Atom tags: the shape atom, the two marker atoms, and the vertical atoms (`L0` for
`j = none`, `Ld` for `j = some d`). -/
inductive ATg where
  | K | A | B | L0 | Ld
  deriving DecidableEq

instance : Fintype ATg := ⟨{.K, .A, .B, .L0, .Ld}, fun x => by cases x <;> simp⟩

/-- Variable tags. -/
inductive VTg where
  | x | y | u | v
  deriving DecidableEq

instance : Fintype VTg := ⟨{.x, .y, .u, .v}, fun x => by cases x <;> simp⟩

/-- State tags. -/
inductive STg where
  | k0 | kB | kD | kT | kF
  | o (b : Bool)
  | w0 | w1 (β : Bool) | w2 (β : Bool) | w3 (β : Bool) | w4 | wF
  | i0 | isc | iC (β f : Bool) | iD (β f : Bool) | iso | iov | iF
  | h0 | h1 | hF
  | f0 | f1 | f2 | fF
  | l0 | l1 | l2 | lF
  | s0 | s1 | sF
  | a0 | a1 | aF
  | b0 | b1 | b2 | bS | bN | bP | bV | bF
  | m0 | mF
  deriving DecidableEq, Fintype

/-- Tags of the output structure. -/
inductive Tag where
  | lt (t : LTg)
  | at (t : ATg)
  | var (t : VTg)
  | disj
  | bnd (b : Bool)
  | st (t : STg)
  deriving DecidableEq, Fintype

instance : Nonempty Tag := ⟨.disj⟩

variable {A : Type}

/-- A point: a tag and a parameter. -/
abbrev Pt (A : Type) := Tag × A

section Enc

variable (m : A)

/-- The letters. -/
def lam : Letter A → Pt A
  | .start => (.lt .start, m)
  | .sep => (.lt .sep, m)
  | .fin => (.lt .fin, m)
  | .ma => (.lt .ma, m)
  | .mb => (.lt .mb, m)
  | .mc => (.lt .mc, m)
  | .bit d b => (.lt (.bit b), d)
  | .tile t => (.lt .tile, t)

/-- The states of the shape automaton. -/
def encK : KS A → Pt A
  | .k0 => (.st .k0, m)
  | .kB => (.st .kB, m)
  | .kD d => (.st .kD, d)
  | .kT => (.st .kT, m)
  | .kF => (.st .kF, m)

/-- The states of the one-letter automata. -/
def encO (b : Bool) : Pt A := (.st (.o b), m)

def encV : VS A → Pt A
  | .w0 => (.st .w0, m)
  | .w1 β => (.st (.w1 β), m)
  | .w2 β t => (.st (.w2 β), t)
  | .w3 β t => (.st (.w3 β), t)
  | .w4 t => (.st .w4, t)
  | .wF => (.st .wF, m)

def encInc : IncS A → Pt A
  | .i0 => (.st .i0, m)
  | .sc => (.st .isc, m)
  | .cC d β f => (.st (.iC β f), d)
  | .cD d β f => (.st (.iD β f), d)
  | .so => (.st .iso, m)
  | .ov => (.st .iov, m)
  | .iF => (.st .iF, m)

def encHor : HorS A → Pt A
  | .h0 => (.st .h0, m)
  | .h1 t => (.st .h1, t)
  | .hF => (.st .hF, m)

def encFst : FstS → Pt A
  | .f0 => (.st .f0, m)
  | .f1 => (.st .f1, m)
  | .f2 => (.st .f2, m)
  | .fF => (.st .fF, m)

def encLst : LstS → Pt A
  | .l0 => (.st .l0, m)
  | .l1 => (.st .l1, m)
  | .l2 => (.st .l2, m)
  | .lF => (.st .lF, m)

def encSt : StS → Pt A
  | .s0 => (.st .s0, m)
  | .s1 => (.st .s1, m)
  | .sF => (.st .sF, m)

def encAcc : AccS → Pt A
  | .a0 => (.st .a0, m)
  | .a1 => (.st .a1, m)
  | .aF => (.st .aF, m)

def encBot : BotS A → Pt A
  | .b0 => (.st .b0, m)
  | .b1 => (.st .b1, m)
  | .b2 => (.st .b2, m)
  | .bS x => (.st .bS, x)
  | .bN => (.st .bN, m)
  | .bP => (.st .bP, m)
  | .bV => (.st .bV, m)
  | .bF => (.st .bF, m)

def encMc : McS → Pt A
  | .m0 => (.st .m0, m)
  | .mF => (.st .mF, m)

/-- The states of the error automata. -/
abbrev ErrS (A : Type) := IncS A ⊕ (HorS A ⊕ (FstS ⊕ (LstS ⊕ (StS ⊕ (AccS ⊕ BotS A)))))

/-- The states of the automata `lNFA j`. -/
abbrev LS (A : Type) := VS A ⊕ (ErrS A ⊕ McS)

def encErr : ErrS A → Pt A
  | .inl s => encInc m s
  | .inr (.inl s) => encHor m s
  | .inr (.inr (.inl s)) => encFst m s
  | .inr (.inr (.inr (.inl s))) => encLst m s
  | .inr (.inr (.inr (.inr (.inl s)))) => encSt m s
  | .inr (.inr (.inr (.inr (.inr (.inl s))))) => encAcc m s
  | .inr (.inr (.inr (.inr (.inr (.inr s))))) => encBot m s

def encL : LS A → Pt A
  | .inl s => encV m s
  | .inr (.inl s) => encErr m s
  | .inr (.inr s) => encMc m s

end Enc

/-! ## Transition schemas -/

section Schemas

local infixr:35 " ⋏ " => Cond.and

/-- Shorthands: the parameter `i` is the least element, a digit, a tile. -/
abbrev mn (i : Fin 4) : Cond 4 := .isMin i
abbrev dg (i : Fin 4) : Cond 4 := .r1 wtDig i
abbrev tl (i : Fin 4) : Cond 4 := .r1 wtTile i
abbrev eqc (i j : Fin 4) : Cond 4 := .eq i j

/-- A Lean condition guarding a condition. -/
def guard (c : Prop) [Decidable c] (C : Cond 4) : Cond 4 := if c then C else .ff

@[simp]
theorem eval_guard {A : Type} [Language.wtile.Structure A] [LinearOrder A] (c : Prop) [Decidable c]
    (C : Cond 4) (v : Fin 4 → A) : (guard c C).eval v ↔ c ∧ C.eval v := by
  unfold guard; split_ifs with h <;> simp [h, Cond.eval]

def atomK : ATg → Cond 4
  | .K => mn 0
  | _ => .ff

def atomL : ATg → Cond 4
  | .L0 => mn 0
  | .Ld => dg 0
  | _ => .ff

def atomL0 : ATg → Cond 4
  | .L0 => mn 0
  | _ => .ff

def atomLd : ATg → Cond 4
  | .Ld => dg 0
  | _ => .ff

def kArms : STg → LTg → STg → Cond 4
  | .k0, .start, .kB => mn 1 ⋏ mn 2 ⋏ mn 3
  | .kB, .bit _, .kD => mn 1 ⋏ dg 2 ⋏ .firstDig 2 ⋏ eqc 3 2
  | .kT, .bit _, .kD => mn 1 ⋏ dg 2 ⋏ .firstDig 2 ⋏ eqc 3 2
  | .kB, .tile, .kT => mn 1 ⋏ tl 2 ⋏ .noDig ⋏ mn 3
  | .kT, .tile, .kT => mn 1 ⋏ tl 2 ⋏ .noDig ⋏ mn 3
  | .kD, .bit _, .kD => dg 2 ⋏ .consecDig 1 2 ⋏ eqc 3 2
  | .kD, .tile, .kT => tl 2 ⋏ .lastDig 1 ⋏ mn 3
  | .kT, .sep, .kB => mn 1 ⋏ mn 2 ⋏ mn 3
  | .kT, .fin, .kF => mn 1 ⋏ mn 2 ⋏ mn 3
  | _, _, _ => .ff

def oArms : ATg → STg → LTg → STg → Cond 4
  | .A, .o false, .ma, .o true => mn 0 ⋏ mn 1 ⋏ mn 2 ⋏ mn 3
  | .B, .o false, .mb, .o true => mn 0 ⋏ mn 1 ⋏ mn 2 ⋏ mn 3
  | _, _, _, _ => .ff

def vArms (a : ATg) : STg → LTg → STg → Cond 4
  | .w0, .bit _, .w0 => mn 1 ⋏ dg 2 ⋏ mn 3
  | .w0, .bit β, .w1 β' => guard (β' = β) (atomLd a ⋏ mn 1 ⋏ dg 2 ⋏ eqc 2 0 ⋏ mn 3)
  | .w0, .tile, .w2 β => guard (β = false) (atomL0 a ⋏ mn 1 ⋏ tl 2 ⋏ eqc 3 2)
  | .w1 β, .bit _, .w1 β' => guard (β' = β) (mn 1 ⋏ dg 2 ⋏ mn 3)
  | .w1 β, .tile, .w2 β' => guard (β' = β) (mn 1 ⋏ tl 2 ⋏ eqc 3 2)
  | .w2 β, .bit _, .w2 β' => guard (β' = β) (dg 2 ⋏ eqc 3 1)
  | .w2 β, .tile, .w2 β' => guard (β' = β) (tl 2 ⋏ eqc 3 1)
  | .w2 β, .sep, .w3 β' => guard (β' = β) (mn 2 ⋏ eqc 3 1)
  | .w3 β, .bit _, .w3 β' => guard (β' = β) (dg 2 ⋏ eqc 3 1)
  | .w3 β, .tile, .w3 β' => guard (β' = β) (tl 2 ⋏ eqc 3 1)
  | .w3 β, .bit γ, .w4 => guard (γ = β) (atomLd a ⋏ dg 2 ⋏ eqc 2 0 ⋏ eqc 3 1)
  | .w4, .bit _, .w4 => dg 2 ⋏ eqc 3 1
  | .w4, .tile, .wF => tl 2 ⋏ .not (.r2 wtVert 1 2) ⋏ mn 3
  | .w3 _, .tile, .wF => atomL0 a ⋏ tl 2 ⋏ .not (.r2 wtVert 1 2) ⋏ mn 3
  | _, _, _ => .ff

def incArms : STg → LTg → STg → Cond 4
  | .i0, .start, .isc => mn 1 ⋏ mn 2 ⋏ mn 3
  | .i0, .sep, .isc => mn 1 ⋏ mn 2 ⋏ mn 3
  | .i0, .tile, .isc => mn 1 ⋏ tl 2 ⋏ mn 3
  | .i0, .start, .iso => mn 1 ⋏ mn 2 ⋏ mn 3
  | .i0, .sep, .iso => mn 1 ⋏ mn 2 ⋏ mn 3
  | .i0, .tile, .iso => mn 1 ⋏ tl 2 ⋏ mn 3
  | .isc, .bit _, .isc => mn 1 ⋏ dg 2 ⋏ mn 3
  | .isc, .bit β, .iC β' f => guard (β' = β ∧ f = true) (mn 1 ⋏ dg 2 ⋏ eqc 3 2)
  | .iC β f, .bit γ, .iC β' f' => guard (β' = β ∧ f' = (f && γ)) (dg 2 ⋏ eqc 3 1)
  | .iC β f, .tile, .iD β' f' => guard (β' = β ∧ f' = f) (tl 2 ⋏ eqc 3 1)
  | .iD β f, .bit _, .iD β' f' => guard (β' = β ∧ f' = f) (dg 2 ⋏ eqc 3 1)
  | .iD β f, .bit γ, .iF => guard (γ ≠ xor β f) (dg 2 ⋏ eqc 2 1 ⋏ mn 3)
  | .iso, .bit true, .iso => mn 1 ⋏ dg 2 ⋏ mn 3
  | .iso, .tile, .iov => mn 1 ⋏ tl 2 ⋏ mn 3
  | .iov, .bit _, .iF => mn 1 ⋏ dg 2 ⋏ mn 3
  | .iov, .tile, .iF => mn 1 ⋏ tl 2 ⋏ mn 3
  | _, _, _ => .ff

def horArms : STg → LTg → STg → Cond 4
  | .h0, .tile, .h1 => mn 1 ⋏ tl 2 ⋏ eqc 3 2
  | .h1, .bit _, .h1 => dg 2 ⋏ eqc 3 1
  | .h1, .tile, .hF => tl 2 ⋏ .not (.r2 wtHoriz 1 2) ⋏ mn 3
  | _, _, _ => .ff

def fstArms : STg → LTg → STg → Cond 4
  | .f0, .start, .f1 => mn 1 ⋏ mn 2 ⋏ mn 3
  | .f0, .sep, .f1 => mn 1 ⋏ mn 2 ⋏ mn 3
  | .f1, .bit _, .f1 => mn 1 ⋏ dg 2 ⋏ mn 3
  | .f1, .bit true, .f2 => mn 1 ⋏ dg 2 ⋏ mn 3
  | .f2, .bit _, .f2 => mn 1 ⋏ dg 2 ⋏ mn 3
  | .f2, .tile, .fF => mn 1 ⋏ tl 2 ⋏ mn 3
  | .f1, .tile, .fF => mn 1 ⋏ tl 2 ⋏ .not (.r1 wtEdgeL 2) ⋏ mn 3
  | _, _, _ => .ff

def lstArms : STg → LTg → STg → Cond 4
  | .l0, .bit false, .l1 => mn 1 ⋏ dg 2 ⋏ mn 3
  | .l1, .bit _, .l1 => mn 1 ⋏ dg 2 ⋏ mn 3
  | .l1, .tile, .l2 => mn 1 ⋏ tl 2 ⋏ mn 3
  | .l0, .tile, .l2 => mn 1 ⋏ tl 2 ⋏ .not (.r1 wtEdgeR 2) ⋏ mn 3
  | .l2, .sep, .lF => mn 1 ⋏ mn 2 ⋏ mn 3
  | .l2, .fin, .lF => mn 1 ⋏ mn 2 ⋏ mn 3
  | _, _, _ => .ff

def stArms : STg → LTg → STg → Cond 4
  | .s0, .start, .s1 => mn 1 ⋏ mn 2 ⋏ mn 3
  | .s1, .bit _, .s1 => mn 1 ⋏ dg 2 ⋏ mn 3
  | .s1, .tile, .sF => mn 1 ⋏ tl 2 ⋏ .not (.r1 wtStart 2) ⋏ mn 3
  | _, _, _ => .ff

def accArms : STg → LTg → STg → Cond 4
  | .a0, .start, .a1 => mn 1 ⋏ mn 2 ⋏ mn 3
  | .a0, .sep, .a1 => mn 1 ⋏ mn 2 ⋏ mn 3
  | .a1, .bit _, .a1 => mn 1 ⋏ dg 2 ⋏ mn 3
  | .a1, .tile, .a1 => mn 1 ⋏ tl 2 ⋏ .not (.r1 wtAcc 2) ⋏ mn 3
  | .a1, .fin, .aF => mn 1 ⋏ mn 2 ⋏ mn 3
  | _, _, _ => .ff

def botArms : STg → LTg → STg → Cond 4
  | .b0, .start, .b1 => mn 1 ⋏ mn 2 ⋏ mn 3
  | .b1, .tile, .b1 => mn 1 ⋏ tl 2 ⋏ mn 3
  | .b1, .bit _, .b2 => mn 1 ⋏ dg 2 ⋏ mn 3
  | .b2, .bit _, .b2 => mn 1 ⋏ dg 2 ⋏ mn 3
  | .b2, .tile, .b1 => mn 1 ⋏ tl 2 ⋏ mn 3
  | .b1, .bit γ, .bS => mn 1 ⋏ dg 2 ⋏ .segOK 3 ⋏ Cond.segBitC 3 2 γ
  | .bS, .bit γ, .bS => dg 2 ⋏ eqc 3 1 ⋏ Cond.segBitC 1 2 γ
  | .bS, .tile, .bF => tl 2 ⋏ .not (.r2 wtFirst 1 2) ⋏ mn 3
  | .b1, .bit _, .bN => mn 1 ⋏ dg 2 ⋏ mn 3
  | .bN, .bit _, .bN => mn 1 ⋏ dg 2 ⋏ mn 3
  | .b1, .bit true, .bV => mn 1 ⋏ dg 2 ⋏ .violOne 2 ⋏ mn 3
  | .bN, .bit true, .bV => mn 1 ⋏ dg 2 ⋏ .violOne 2 ⋏ mn 3
  | .b1, .bit false, .bP => mn 1 ⋏ dg 2 ⋏ .hasFirst 2 ⋏ mn 3
  | .bN, .bit false, .bP => mn 1 ⋏ dg 2 ⋏ .hasFirst 2 ⋏ mn 3
  | .bP, .bit _, .bP => mn 1 ⋏ dg 2 ⋏ mn 3
  | .bP, .bit true, .bV => mn 1 ⋏ dg 2 ⋏ mn 3
  | .bV, .bit _, .bV => mn 1 ⋏ dg 2 ⋏ mn 3
  | .bV, .tile, .bF => mn 1 ⋏ tl 2 ⋏ .not (.r1 wtBase 2) ⋏ mn 3
  | _, _, _ => .ff

def mcArms : STg → LTg → STg → Cond 4
  | .m0, .mc, .mF => mn 1 ⋏ mn 2 ⋏ mn 3
  | _, _, _ => .ff

/-- The transition condition. -/
def transCond (a : ATg) (s : STg) (l : LTg) (s' : STg) : Cond 4 :=
  Cond.anyOf [atomK a ⋏ kArms s l s', oArms a s l s', atomL a ⋏ vArms a s l s',
    atomL a ⋏ incArms s l s', atomL a ⋏ horArms s l s', atomL a ⋏ fstArms s l s',
    atomL a ⋏ lstArms s l s', atomL a ⋏ stArms s l s', atomL a ⋏ accArms s l s',
    atomL a ⋏ botArms s l s', atomL a ⋏ mcArms s l s']

end Schemas

/-! ## Real letters, and the components' transitions -/

section Comp

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]

/-- The letters that exist in the output: bits of digits and tiles. -/
def Real : Letter A → Prop
  | .bit d _ => WTDig d
  | .tile t => WTTile t
  | _ => True

variable (m : A) (hm : ∀ a : A, m ≤ a)
include hm


def decK (s : STg) (a : A) : KS A :=
  match s with
  | .k0 => .k0 | .kB => .kB | .kD => .kD a | .kT => .kT | .kF => .kF | _ => .k0

def decHor (s : STg) (a : A) : HorS A :=
  match s with
  | .h0 => .h0 | .h1 => .h1 a | .hF => .hF | _ => .h0

def decFst (s : STg) (_a : A) : FstS :=
  match s with
  | .f0 => .f0 | .f1 => .f1 | .f2 => .f2 | .fF => .fF | _ => .f0

def decLst (s : STg) (_a : A) : LstS :=
  match s with
  | .l0 => .l0 | .l1 => .l1 | .l2 => .l2 | .lF => .lF | _ => .l0

def decSt (s : STg) (_a : A) : StS :=
  match s with
  | .s0 => .s0 | .s1 => .s1 | .sF => .sF | _ => .s0

def decAcc (s : STg) (_a : A) : AccS :=
  match s with
  | .a0 => .a0 | .a1 => .a1 | .aF => .aF | _ => .a0

def decBot (s : STg) (a : A) : BotS A :=
  match s with
  | .b0 => .b0 | .b1 => .b1 | .b2 => .b2 | .bS => .bS a | .bN => .bN | .bP => .bP
  | .bV => .bV | .bF => .bF | _ => .b0

def decMc (s : STg) (_a : A) : McS :=
  match s with
  | .m0 => .m0 | .mF => .mF | _ => .m0

def decV (s : STg) (a : A) : VS A :=
  match s with
  | .w0 => .w0 | .w1 β => .w1 β | .w2 β => .w2 β a | .w3 β => .w3 β a | .w4 => .w4 a
  | .wF => .wF | _ => .w0

omit [Language.wtile.Structure A] in
theorem isMin_iff {a : A} : (∀ b, a ≤ b) ↔ a = m :=
  ⟨fun h => le_antisymm (h m) (hm a), fun h b => h ▸ hm b⟩

/-- The shape automaton's transitions. -/
theorem kArms_sound {s : STg} {l : LTg} {s' : STg} {pa ps pl ps' : A}
    (h : (kArms s l s').eval ![pa, ps, pl, ps']) :
    ∃ s0 l0 s0', encK m s0 = (.st s, ps) ∧ lam m l0 = (.lt l, pl) ∧ Real l0 ∧
      encK m s0' = (.st s', ps') ∧ KStep' (tsysOf A) s0 l0 s0' := by
  have mn := fun {a : A} => (isMin_iff m hm (a := a)).mp
  unfold kArms at h
  split at h <;> simp only [Cond.eval, Matrix.cons_val] at h
  · obtain ⟨h1, h2, h3⟩ := h
    exact ⟨.k0, .start, .kB, by simp [encK, mn h1], by simp [lam, mn h2], trivial,
      by simp [encK, mn h3], .start⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h
    subst h4
    exact ⟨.kB, .bit ps' _, .kD ps', by simp [encK, mn h1], rfl, h2, rfl, .bitB h3⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h
    subst h4
    exact ⟨.kT, .bit ps' _, .kD ps', by simp [encK, mn h1], rfl, h2, rfl, .bitT h3⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨.kB, .tile pl, .kT, by simp [encK, mn h1], rfl, h2, by simp [encK, mn h4],
      .tileB h3 h2⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨.kT, .tile pl, .kT, by simp [encK, mn h1], rfl, h2, by simp [encK, mn h4],
      .tileT h3 h2⟩
  · obtain ⟨h2, h3, h4⟩ := h
    subst h4
    exact ⟨.kD ps, .bit ps' _, .kD ps', rfl, rfl, h2, rfl, .bitD h3⟩
  · obtain ⟨h2, h3, h4⟩ := h
    exact ⟨.kD ps, .tile pl, .kT, rfl, rfl, h2, by simp [encK, mn h4], .tileD h3 h2⟩
  · obtain ⟨h1, h2, h3⟩ := h
    exact ⟨.kT, .sep, .kB, by simp [encK, mn h1], by simp [lam, mn h2], trivial,
      by simp [encK, mn h3], .sep⟩
  · obtain ⟨h1, h2, h3⟩ := h
    exact ⟨.kT, .fin, .kF, by simp [encK, mn h1], by simp [lam, mn h2], trivial,
      by simp [encK, mn h3], .fin⟩

theorem kArms_complete {s0 s0' : KS A} {l0 : Letter A} (hr : Real l0)
    (hs : KStep' (tsysOf A) s0 l0 s0') (pa : A) :
    ∃ s l s' ps pl ps', encK m s0 = (.st s, ps) ∧ lam m l0 = (.lt l, pl) ∧
      encK m s0' = (.st s', ps') ∧ (kArms s l s').eval ![pa, ps, pl, ps'] := by
  have mn := fun a => (isMin_iff m hm (a := a)).mpr
  cases hs with
  | start => exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, by simp [kArms, Cond.eval, mn]⟩
  | bitB h => exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, by simp_all [kArms, Cond.eval, mn, Real, WTDig, WTTile, FirstDig, tsysOf]⟩
  | bitT h => exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, by simp_all [kArms, Cond.eval, mn, Real, WTDig, WTTile, FirstDig, tsysOf]⟩
  | tileB h1 h2 => exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, by simp_all [kArms, Cond.eval, mn, Real, WTDig, WTTile, tsysOf]⟩
  | tileT h1 h2 => exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, by simp_all [kArms, Cond.eval, mn, Real, WTDig, WTTile, tsysOf]⟩
  | bitD h => exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, by simp_all [kArms, Cond.eval, Real, WTDig, ConsecDig, tsysOf]⟩
  | tileD h1 h2 => exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, by simp_all [kArms, Cond.eval, mn, Real, WTDig, WTTile, tsysOf]⟩
  | sep => exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, by simp [kArms, Cond.eval, mn]⟩
  | fin => exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, by simp [kArms, Cond.eval, mn]⟩

/-! ### Decoders -/

/-- The state tag of a point (junk for other points). -/
def stT : Tag → STg
  | .st s => s
  | _ => .k0

/-- The letter tag of a point (junk for other points). -/
def ltT : Tag → LTg
  | .lt l => l
  | _ => .start

def decL (l : LTg) (a : A) : Letter A :=
  match l with
  | .start => .start | .sep => .sep | .fin => .fin | .ma => .ma | .mb => .mb | .mc => .mc
  | .bit b => .bit a b | .tile => .tile a

def decInc (s : STg) (a : A) : IncS A :=
  match s with
  | .i0 => .i0 | .isc => .sc | .iC β f => .cC a β f | .iD β f => .cD a β f | .iso => .so
  | .iov => .ov | .iF => .iF | _ => .i0

theorem incArms_sound {s : STg} {l : LTg} {s' : STg} {pa ps pl ps' : A}
    (h : (incArms s l s').eval ![pa, ps, pl, ps']) :
    ∃ s0 l0 s0', encInc m s0 = (.st s, ps) ∧ lam m l0 = (.lt l, pl) ∧ Real l0 ∧
      encInc m s0' = (.st s', ps') ∧ IncStep s0 l0 s0' := by
  have hmn : ∀ a : A, (∀ b, a ≤ b) ↔ a = m := fun a => isMin_iff m hm
  refine ⟨decInc s ps, decL l pl, decInc s' ps', ?_⟩
  unfold incArms at h
  split at h <;> simp only [Cond.eval, eval_guard, hmn, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three] at h <;>
    casesm* _ ∧ _ <;> subst_vars <;>
    simp_all [decInc, decL, encInc, lam, Real, WTDig, WTTile] <;> constructor <;> (try simp_all [IsDelim])

theorem incArms_complete {s0 s0' : IncS A} {l0 : Letter A} (hr : Real l0)
    (hs : IncStep s0 l0 s0') (pa : A) :
    (incArms (stT (encInc m s0).1) (ltT (lam m l0).1) (stT (encInc m s0').1)).eval
      ![pa, (encInc m s0).2, (lam m l0).2, (encInc m s0').2] := by
  have hmn : ∀ a : A, (∀ b, a ≤ b) ↔ a = m := fun a => isMin_iff m hm
  cases hs <;> (try cases l0) <;>
    simp_all [encInc, lam, stT, ltT, incArms, Cond.eval, Real, IsDelim, WTDig, WTTile]

theorem kArms_sound' {s : STg} {l : LTg} {s' : STg} {pa ps pl ps' : A}
    (h : (kArms s l s').eval ![pa, ps, pl, ps']) :
    ∃ s0 l0 s0', encK m s0 = (.st s, ps) ∧ lam m l0 = (.lt l, pl) ∧ Real l0 ∧
      encK m s0' = (.st s', ps') ∧ KStep' (tsysOf A) s0 l0 s0' := by
  have hmn : ∀ a : A, (∀ b, a ≤ b) ↔ a = m := fun a => isMin_iff m hm
  refine ⟨decK s ps, decL l pl, decK s' ps', ?_⟩
  unfold kArms at h
  split at h <;> simp only [Cond.eval, eval_guard, Cond.eval_segBitC, hmn, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at h <;>
    casesm* _ ∧ _ <;> subst_vars <;>
    simp_all [decK, decL, encK, lam, Real, WTDig, WTTile, tsysOf, WTHoriz, WTVert, WTFirst, WTEdgeL, WTEdgeR, WTStart, WTAcc, WTBase, WTLe] <;> constructor <;>
    (try simp_all [IsDelim, WTDig, WTTile, tsysOf, WTHoriz, WTVert, WTFirst, WTEdgeL, WTEdgeR, WTStart, WTAcc, WTBase, WTLe])

theorem kArms_complete' {s0 s0' : KS A} {l0 : Letter A} (hr : Real l0)
    (hs : KStep' (tsysOf A) s0 l0 s0') (pa : A) :
    (kArms (stT (encK m s0).1) (ltT (lam m l0).1) (stT (encK m s0').1)).eval
      ![pa, (encK m s0).2, (lam m l0).2, (encK m s0').2] := by
  have hmn : ∀ a : A, (∀ b, a ≤ b) ↔ a = m := fun a => isMin_iff m hm
  cases hs <;> (try cases l0) <;>
    simp_all [encK, lam, stT, ltT, kArms, Cond.eval, Cond.eval_segBitC, Real, IsDelim, WTDig, WTTile, tsysOf, WTHoriz, WTVert, WTFirst, WTEdgeL, WTEdgeR, WTStart, WTAcc, WTBase, WTLe]

theorem horArms_sound' {s : STg} {l : LTg} {s' : STg} {pa ps pl ps' : A}
    (h : (horArms s l s').eval ![pa, ps, pl, ps']) :
    ∃ s0 l0 s0', encHor m s0 = (.st s, ps) ∧ lam m l0 = (.lt l, pl) ∧ Real l0 ∧
      encHor m s0' = (.st s', ps') ∧ HorStep (tsysOf A) s0 l0 s0' := by
  have hmn : ∀ a : A, (∀ b, a ≤ b) ↔ a = m := fun a => isMin_iff m hm
  refine ⟨decHor s ps, decL l pl, decHor s' ps', ?_⟩
  unfold horArms at h
  split at h <;> simp only [Cond.eval, eval_guard, Cond.eval_segBitC, hmn, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at h <;>
    casesm* _ ∧ _ <;> subst_vars <;>
    simp_all [decHor, decL, encHor, lam, Real, WTDig, WTTile, tsysOf, WTHoriz, WTVert, WTFirst, WTEdgeL, WTEdgeR, WTStart, WTAcc, WTBase, WTLe] <;> constructor <;>
    (try simp_all [IsDelim, WTDig, WTTile, tsysOf, WTHoriz, WTVert, WTFirst, WTEdgeL, WTEdgeR, WTStart, WTAcc, WTBase, WTLe])

theorem horArms_complete' {s0 s0' : HorS A} {l0 : Letter A} (hr : Real l0)
    (hs : HorStep (tsysOf A) s0 l0 s0') (pa : A) :
    (horArms (stT (encHor m s0).1) (ltT (lam m l0).1) (stT (encHor m s0').1)).eval
      ![pa, (encHor m s0).2, (lam m l0).2, (encHor m s0').2] := by
  have hmn : ∀ a : A, (∀ b, a ≤ b) ↔ a = m := fun a => isMin_iff m hm
  cases hs <;> (try cases l0) <;>
    simp_all [encHor, lam, stT, ltT, horArms, Cond.eval, Cond.eval_segBitC, Real, IsDelim, WTDig, WTTile, tsysOf, WTHoriz, WTVert, WTFirst, WTEdgeL, WTEdgeR, WTStart, WTAcc, WTBase, WTLe]

theorem fstArms_sound' {s : STg} {l : LTg} {s' : STg} {pa ps pl ps' : A}
    (h : (fstArms s l s').eval ![pa, ps, pl, ps']) :
    ∃ s0 l0 s0', encFst m s0 = (.st s, ps) ∧ lam m l0 = (.lt l, pl) ∧ Real l0 ∧
      encFst m s0' = (.st s', ps') ∧ FstStep (tsysOf A) s0 l0 s0' := by
  have hmn : ∀ a : A, (∀ b, a ≤ b) ↔ a = m := fun a => isMin_iff m hm
  refine ⟨decFst s ps, decL l pl, decFst s' ps', ?_⟩
  unfold fstArms at h
  split at h <;> simp only [Cond.eval, eval_guard, Cond.eval_segBitC, hmn, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at h <;>
    casesm* _ ∧ _ <;> subst_vars <;>
    simp_all [decFst, decL, encFst, lam, Real, WTDig, WTTile, tsysOf, WTHoriz, WTVert, WTFirst, WTEdgeL, WTEdgeR, WTStart, WTAcc, WTBase, WTLe] <;> constructor <;>
    (try simp_all [IsDelim, WTDig, WTTile, tsysOf, WTHoriz, WTVert, WTFirst, WTEdgeL, WTEdgeR, WTStart, WTAcc, WTBase, WTLe])

theorem fstArms_complete' {s0 s0' : FstS} {l0 : Letter A} (hr : Real l0)
    (hs : FstStep (tsysOf A) s0 l0 s0') (pa : A) :
    (fstArms (stT (encFst m s0).1) (ltT (lam m l0).1) (stT (encFst m s0').1)).eval
      ![pa, (encFst m s0).2, (lam m l0).2, (encFst m s0').2] := by
  have hmn : ∀ a : A, (∀ b, a ≤ b) ↔ a = m := fun a => isMin_iff m hm
  cases hs <;> (try cases l0) <;>
    simp_all [encFst, lam, stT, ltT, fstArms, Cond.eval, Cond.eval_segBitC, Real, IsDelim, WTDig, WTTile, tsysOf, WTHoriz, WTVert, WTFirst, WTEdgeL, WTEdgeR, WTStart, WTAcc, WTBase, WTLe]

theorem lstArms_sound' {s : STg} {l : LTg} {s' : STg} {pa ps pl ps' : A}
    (h : (lstArms s l s').eval ![pa, ps, pl, ps']) :
    ∃ s0 l0 s0', encLst m s0 = (.st s, ps) ∧ lam m l0 = (.lt l, pl) ∧ Real l0 ∧
      encLst m s0' = (.st s', ps') ∧ LstStep (tsysOf A) s0 l0 s0' := by
  have hmn : ∀ a : A, (∀ b, a ≤ b) ↔ a = m := fun a => isMin_iff m hm
  refine ⟨decLst s ps, decL l pl, decLst s' ps', ?_⟩
  unfold lstArms at h
  split at h <;> simp only [Cond.eval, eval_guard, Cond.eval_segBitC, hmn, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at h <;>
    casesm* _ ∧ _ <;> subst_vars <;>
    simp_all [decLst, decL, encLst, lam, Real, WTDig, WTTile, tsysOf, WTHoriz, WTVert, WTFirst, WTEdgeL, WTEdgeR, WTStart, WTAcc, WTBase, WTLe] <;> constructor <;>
    (try simp_all [IsDelim, WTDig, WTTile, tsysOf, WTHoriz, WTVert, WTFirst, WTEdgeL, WTEdgeR, WTStart, WTAcc, WTBase, WTLe])

theorem lstArms_complete' {s0 s0' : LstS} {l0 : Letter A} (hr : Real l0)
    (hs : LstStep (tsysOf A) s0 l0 s0') (pa : A) :
    (lstArms (stT (encLst m s0).1) (ltT (lam m l0).1) (stT (encLst m s0').1)).eval
      ![pa, (encLst m s0).2, (lam m l0).2, (encLst m s0').2] := by
  have hmn : ∀ a : A, (∀ b, a ≤ b) ↔ a = m := fun a => isMin_iff m hm
  cases hs <;> (try cases l0) <;>
    simp_all [encLst, lam, stT, ltT, lstArms, Cond.eval, Cond.eval_segBitC, Real, IsDelim, WTDig, WTTile, tsysOf, WTHoriz, WTVert, WTFirst, WTEdgeL, WTEdgeR, WTStart, WTAcc, WTBase, WTLe]

theorem stArms_sound' {s : STg} {l : LTg} {s' : STg} {pa ps pl ps' : A}
    (h : (stArms s l s').eval ![pa, ps, pl, ps']) :
    ∃ s0 l0 s0', encSt m s0 = (.st s, ps) ∧ lam m l0 = (.lt l, pl) ∧ Real l0 ∧
      encSt m s0' = (.st s', ps') ∧ StStep (tsysOf A) s0 l0 s0' := by
  have hmn : ∀ a : A, (∀ b, a ≤ b) ↔ a = m := fun a => isMin_iff m hm
  refine ⟨decSt s ps, decL l pl, decSt s' ps', ?_⟩
  unfold stArms at h
  split at h <;> simp only [Cond.eval, eval_guard, Cond.eval_segBitC, hmn, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at h <;>
    casesm* _ ∧ _ <;> subst_vars <;>
    simp_all [decSt, decL, encSt, lam, Real, WTDig, WTTile, tsysOf, WTHoriz, WTVert, WTFirst, WTEdgeL, WTEdgeR, WTStart, WTAcc, WTBase, WTLe] <;> constructor <;>
    (try simp_all [IsDelim, WTDig, WTTile, tsysOf, WTHoriz, WTVert, WTFirst, WTEdgeL, WTEdgeR, WTStart, WTAcc, WTBase, WTLe])

theorem stArms_complete' {s0 s0' : StS} {l0 : Letter A} (hr : Real l0)
    (hs : StStep (tsysOf A) s0 l0 s0') (pa : A) :
    (stArms (stT (encSt m s0).1) (ltT (lam m l0).1) (stT (encSt m s0').1)).eval
      ![pa, (encSt m s0).2, (lam m l0).2, (encSt m s0').2] := by
  have hmn : ∀ a : A, (∀ b, a ≤ b) ↔ a = m := fun a => isMin_iff m hm
  cases hs <;> (try cases l0) <;>
    simp_all [encSt, lam, stT, ltT, stArms, Cond.eval, Cond.eval_segBitC, Real, IsDelim, WTDig, WTTile, tsysOf, WTHoriz, WTVert, WTFirst, WTEdgeL, WTEdgeR, WTStart, WTAcc, WTBase, WTLe]

theorem accArms_sound' {s : STg} {l : LTg} {s' : STg} {pa ps pl ps' : A}
    (h : (accArms s l s').eval ![pa, ps, pl, ps']) :
    ∃ s0 l0 s0', encAcc m s0 = (.st s, ps) ∧ lam m l0 = (.lt l, pl) ∧ Real l0 ∧
      encAcc m s0' = (.st s', ps') ∧ AccStep (tsysOf A) s0 l0 s0' := by
  have hmn : ∀ a : A, (∀ b, a ≤ b) ↔ a = m := fun a => isMin_iff m hm
  refine ⟨decAcc s ps, decL l pl, decAcc s' ps', ?_⟩
  unfold accArms at h
  split at h <;> simp only [Cond.eval, eval_guard, Cond.eval_segBitC, hmn, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at h <;>
    casesm* _ ∧ _ <;> subst_vars <;>
    simp_all [decAcc, decL, encAcc, lam, Real, WTDig, WTTile, tsysOf, WTHoriz, WTVert, WTFirst, WTEdgeL, WTEdgeR, WTStart, WTAcc, WTBase, WTLe] <;> constructor <;>
    (try simp_all [IsDelim, WTDig, WTTile, tsysOf, WTHoriz, WTVert, WTFirst, WTEdgeL, WTEdgeR, WTStart, WTAcc, WTBase, WTLe])

theorem accArms_complete' {s0 s0' : AccS} {l0 : Letter A} (hr : Real l0)
    (hs : AccStep (tsysOf A) s0 l0 s0') (pa : A) :
    (accArms (stT (encAcc m s0).1) (ltT (lam m l0).1) (stT (encAcc m s0').1)).eval
      ![pa, (encAcc m s0).2, (lam m l0).2, (encAcc m s0').2] := by
  have hmn : ∀ a : A, (∀ b, a ≤ b) ↔ a = m := fun a => isMin_iff m hm
  cases hs <;> (try cases l0) <;>
    simp_all [encAcc, lam, stT, ltT, accArms, Cond.eval, Cond.eval_segBitC, Real, IsDelim, WTDig, WTTile, tsysOf, WTHoriz, WTVert, WTFirst, WTEdgeL, WTEdgeR, WTStart, WTAcc, WTBase, WTLe]

theorem botArms_sound' {s : STg} {l : LTg} {s' : STg} {pa ps pl ps' : A}
    (h : (botArms s l s').eval ![pa, ps, pl, ps']) :
    ∃ s0 l0 s0', encBot m s0 = (.st s, ps) ∧ lam m l0 = (.lt l, pl) ∧ Real l0 ∧
      encBot m s0' = (.st s', ps') ∧ BotStep (tsysOf A) s0 l0 s0' := by
  have hmn : ∀ a : A, (∀ b, a ≤ b) ↔ a = m := fun a => isMin_iff m hm
  refine ⟨decBot s ps, decL l pl, decBot s' ps', ?_⟩
  unfold botArms at h
  split at h <;> simp only [Cond.eval, eval_guard, Cond.eval_segBitC, hmn, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at h <;>
    casesm* _ ∧ _ <;> subst_vars <;>
    simp_all [decBot, decL, encBot, lam, Real, WTDig, WTTile, tsysOf, WTHoriz, WTVert, WTFirst, WTEdgeL, WTEdgeR, WTStart, WTAcc, WTBase, WTLe] <;> constructor <;>
    (try simp_all [IsDelim, WTDig, WTTile, tsysOf, WTHoriz, WTVert, WTFirst, WTEdgeL, WTEdgeR, WTStart, WTAcc, WTBase, WTLe])

theorem botArms_complete' {s0 s0' : BotS A} {l0 : Letter A} (hr : Real l0)
    (hs : BotStep (tsysOf A) s0 l0 s0') (pa : A) :
    (botArms (stT (encBot m s0).1) (ltT (lam m l0).1) (stT (encBot m s0').1)).eval
      ![pa, (encBot m s0).2, (lam m l0).2, (encBot m s0').2] := by
  have hmn : ∀ a : A, (∀ b, a ≤ b) ↔ a = m := fun a => isMin_iff m hm
  cases hs <;> (try cases l0) <;>
    simp_all [encBot, lam, stT, ltT, botArms, Cond.eval, Cond.eval_segBitC, Real, IsDelim, WTDig, WTTile, tsysOf, WTHoriz, WTVert, WTFirst, WTEdgeL, WTEdgeR, WTStart, WTAcc, WTBase, WTLe]

theorem mcArms_sound' {s : STg} {l : LTg} {s' : STg} {pa ps pl ps' : A}
    (h : (mcArms s l s').eval ![pa, ps, pl, ps']) :
    ∃ s0 l0 s0', encMc m s0 = (.st s, ps) ∧ lam m l0 = (.lt l, pl) ∧ Real l0 ∧
      encMc m s0' = (.st s', ps') ∧ McStep (A := A) s0 l0 s0' := by
  have hmn : ∀ a : A, (∀ b, a ≤ b) ↔ a = m := fun a => isMin_iff m hm
  refine ⟨decMc s ps, decL l pl, decMc s' ps', ?_⟩
  unfold mcArms at h
  split at h <;> simp only [Cond.eval, eval_guard, Cond.eval_segBitC, hmn, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at h <;>
    casesm* _ ∧ _ <;> subst_vars <;>
    simp_all [decMc, decL, encMc, lam, Real, WTDig, WTTile, tsysOf, WTHoriz, WTVert, WTFirst, WTEdgeL, WTEdgeR, WTStart, WTAcc, WTBase, WTLe] <;> constructor <;>
    (try simp_all [IsDelim, WTDig, WTTile, tsysOf, WTHoriz, WTVert, WTFirst, WTEdgeL, WTEdgeR, WTStart, WTAcc, WTBase, WTLe])

theorem mcArms_complete' {s0 s0' : McS} {l0 : Letter A} (hr : Real l0)
    (hs : McStep (A := A) s0 l0 s0') (pa : A) :
    (mcArms (stT (encMc m s0).1) (ltT (lam m l0).1) (stT (encMc m s0').1)).eval
      ![pa, (encMc m s0).2, (lam m l0).2, (encMc m s0').2] := by
  have hmn : ∀ a : A, (∀ b, a ≤ b) ↔ a = m := fun a => isMin_iff m hm
  cases hs <;> (try cases l0) <;>
    simp_all [encMc, lam, stT, ltT, mcArms, Cond.eval, Cond.eval_segBitC, Real, IsDelim, WTDig, WTTile, tsysOf, WTHoriz, WTVert, WTFirst, WTEdgeL, WTEdgeR, WTStart, WTAcc, WTBase, WTLe]

theorem vArms_sound' {a : ATg} {j : Option A} {s : STg} {l : LTg} {s' : STg}
    {pa ps pl ps' : A} (hj : (a = .L0 ∧ j = none ∧ pa = m) ∨ (a = .Ld ∧ j = some pa ∧ WTDig pa))
    (h : (vArms a s l s').eval ![pa, ps, pl, ps']) :
    ∃ s0 l0 s0', encV m s0 = (.st s, ps) ∧ lam m l0 = (.lt l, pl) ∧ Real l0 ∧
      encV m s0' = (.st s', ps') ∧ VStep (tsysOf A) j s0 l0 s0' := by
  have hmn : ∀ a : A, (∀ b, a ≤ b) ↔ a = m := fun a => isMin_iff m hm
  refine ⟨decV s ps, decL l pl, decV s' ps', ?_⟩
  rcases hj with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hd⟩ <;>
  · unfold vArms at h
    split at h <;> simp only [Cond.eval, eval_guard, atomL0, atomLd, hmn, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at h <;>
      casesm* _ ∧ _ <;> subst_vars <;>
      simp_all [decV, decL, encV, lam, Real, WTDig, WTTile, tsysOf, WTHoriz, WTVert, WTFirst, WTEdgeL, WTEdgeR, WTStart, WTAcc, WTBase, WTLe] <;> constructor <;>
      (try simp_all [WTDig, WTTile, tsysOf, WTHoriz, WTVert, WTFirst, WTEdgeL, WTEdgeR, WTStart, WTAcc, WTBase, WTLe])

theorem vArms_complete' {a : ATg} {j : Option A} {pa : A}
    (hj : (a = .L0 ∧ j = none ∧ pa = m) ∨ (a = .Ld ∧ j = some pa ∧ WTDig pa))
    {s0 s0' : VS A} {l0 : Letter A} (hr : Real l0) (hs : VStep (tsysOf A) j s0 l0 s0') :
    (vArms a (stT (encV m s0).1) (ltT (lam m l0).1) (stT (encV m s0').1)).eval
      ![pa, (encV m s0).2, (lam m l0).2, (encV m s0').2] := by
  have hmn : ∀ a : A, (∀ b, a ≤ b) ↔ a = m := fun a => isMin_iff m hm
  rcases hj with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hd⟩ <;>
  · cases hs <;> (try cases l0) <;>
      simp_all [encV, lam, stT, ltT, vArms, Cond.eval, atomL0, atomLd, Real, WTDig, WTTile, tsysOf, WTHoriz, WTVert, WTFirst, WTEdgeL, WTEdgeR, WTStart, WTAcc, WTBase, WTLe]

theorem oArms_sound' {a : ATg} {s : STg} {l : LTg} {s' : STg} {pa ps pl ps' : A}
    (h : (oArms a s l s').eval ![pa, ps, pl, ps']) :
    ∃ c : Letter A, ((a = .A ∧ c = .ma) ∨ (a = .B ∧ c = .mb)) ∧ pa = m ∧
      ∃ b0 l0 b0', encO m b0 = (.st s, ps) ∧ lam m l0 = (.lt l, pl) ∧ Real l0 ∧
        encO m b0' = (.st s', ps') ∧ b0' ∈ (oneNFA c).step b0 l0 := by
  have hmn : ∀ a : A, (∀ b, a ≤ b) ↔ a = m := fun a => isMin_iff m hm
  unfold oArms at h
  split at h <;> simp only [Cond.eval, hmn, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at h <;>
      casesm* _ ∧ _ <;> subst_vars
  · refine ⟨.ma, Or.inl ⟨rfl, rfl⟩, ?_, false, .ma, true, ?_, ?_, trivial, ?_, ?_⟩ <;>
      simp_all [encO, lam, oneNFA]
  · refine ⟨.mb, Or.inr ⟨rfl, rfl⟩, ?_, false, .mb, true, ?_, ?_, trivial, ?_, ?_⟩ <;>
      simp_all [encO, lam, oneNFA]

theorem oArms_complete' {a : ATg} {c : Letter A} (hc : (a = .A ∧ c = .ma) ∨ (a = .B ∧ c = .mb))
    {b0 b0' : Bool} {l0 : Letter A} (hs : b0' ∈ (oneNFA c).step b0 l0) :
    (oArms a (stT (encO m b0).1) (ltT (lam m l0).1) (stT (encO m b0').1)).eval
      ![m, (encO m b0).2, (lam m l0).2, (encO m b0').2] := by
  have hmn : ∀ a : A, (∀ b, a ≤ b) ↔ a = m := fun a => isMin_iff m hm
  obtain ⟨rfl, rfl, rfl⟩ := hs
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [encO, lam, stT, ltT, oArms, Cond.eval, hmn]

end Comp

end VM
